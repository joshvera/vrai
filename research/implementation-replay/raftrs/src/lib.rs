//! Experimental implementation replay for tikv/raft-rs (#562).
//!
//! [`RaftRsAdapter`] drives the conformance testbed's raft-rs driver, pinned at `b33e1041`, as a
//! [`spock_trace::drive::Adapter`] for the `wide_removed` model of `spec/raftrs.spock`. The
//! driver, its vendored raft-rs and the generated types come from that export; this crate adds
//! only the adapter, so the core spock crates never depend on the testbed.
//!
//! A raft-rs panic becomes [`DriverError::Broken`], an adapter failure: #35's panic in
//! `become_leader`, after a removed node wins, is outside what a recording reproduces. Its
//! conformance symptom, the campaign itself, is not. The adapter also clears the driver's
//! Storage operations (`ops`), so this oracle checks states only, less than the testbed's.
//!
//! [`FIXED`] says whether this build compiled raft-rs with the repair
//! (`patches/0001-ignore-hup-from-a-non-member.patch`, applied by `just fix`).

pub mod variant;

use std::panic::{AssertUnwindSafe, catch_unwind};

use raftrs_driver::{
    Instance, RaftRs,
    generated::{self, Action, dispatch},
};
use serde::Deserialize;
use spock_trace::drive::{Adapter, Applied, DriverError, Input, Value};

/// The spec, relative to this crate.
pub const SPEC: &str = "spec/raftrs.spock";
/// The model whose `next` lets a node that is no member campaign.
pub const MODEL: &str = "wide_removed";
/// The actions `wide_removed`'s `next` (`State::next_removed`) steps by, and so the only inputs
/// the drive may ask about: the drive rejects an input that names no step of `next`.
pub const STEPS: &[&str] = &[
    "State::beat",
    "State::campaign",
    "State::deliver",
    "State::drop",
    "State::propose",
    "State::propose_cc",
    "State::read",
    "State::tick",
    "State::transfer",
    "State::restart",
    "State::restart_corrupt",
    "State::campaign_removed",
    "State::propose_removed",
];
/// Whether this build's raft-rs carries the repair: `build.rs` reads the exported source.
pub const FIXED: bool = cfg!(raftrs_fixed);
/// The conformance testbed revision the driver and raft-rs are exported from.
pub const TESTBED: &str = "b33e1041c49f869f5f81548f271d5c97cc4f01bb";

/// This build as a recording binds it: the adapter crate, its version and the testbed it
/// drives, and the digest of the raft-rs source it compiled.
pub fn build() -> spock_trace::recording::Build {
    spock_trace::recording::Build {
        adapter: format!(
            "{} {} testbed {TESTBED}",
            env!("CARGO_PKG_NAME"),
            env!("CARGO_PKG_VERSION")
        ),
        source: env!("RAFTRS_SOURCE_DIGEST").to_string(),
    }
}

/// What this binary replays against, for [`spock_trace::recording::replay_command`].
pub fn replaying() -> spock_trace::recording::Replaying<'static> {
    spock_trace::recording::Replaying {
        spec: SPEC,
        model: Some(MODEL),
        build: build(),
        sources: &variant::SOURCES,
    }
}
/// The driver reads this to seed its own faults. Replay refuses to start with it set.
pub const FAULT_ENV: &str = "RAFTRS_FAULT";

/// raft-rs's three nodes running `wide_removed`'s `Config`.
///
/// A drive asks for its input alphabet once, before the first step, and a message input
/// (`deliver`, `drop`) has no finite list of values. So the adapter lists the finite inputs of
/// [`STEPS`] and the message inputs of the schedule it is given: enough to replay a recorded
/// run, not to sample message deliveries.
pub struct RaftRsAdapter {
    driver: RaftRs,
    messages: Vec<Input>,
}

impl RaftRsAdapter {
    /// Three fresh nodes, offering the message inputs of `schedule`. Fails if the driver would
    /// seed a fault of its own, or if an input of `schedule` is not one of [`STEPS`].
    pub fn start(schedule: &[Input]) -> Result<Self, DriverError> {
        if std::env::var_os(FAULT_ENV).is_some() {
            return Err(DriverError::Broken(format!("{FAULT_ENV} seeds a driver fault: unset it")));
        }
        let mut messages: Vec<Input> = Vec::new();
        for given in schedule {
            if !STEPS.contains(&given.action.as_str()) {
                return Err(DriverError::Broken(format!("{given} names no step of {MODEL}")));
            }
            let action =
                Action::from_step(&given.action, &given.args).map_err(DriverError::Broken)?;
            if matches!(action, Action::Deliver { .. } | Action::Drop { .. }) {
                let canonical = input(&action);
                if !messages.contains(&canonical) {
                    messages.push(canonical);
                }
            }
        }
        let instance = Instance::of_model(MODEL)
            .ok_or_else(|| DriverError::Broken(format!("the driver has no instance {MODEL}")))?;
        let driver = RaftRs::start(instance).map_err(driver_error)?;
        Ok(Self { driver, messages })
    }
}

fn driver_error(e: generated::DriverError) -> DriverError {
    match e {
        generated::DriverError::Broken(why) => DriverError::Broken(why),
        generated::DriverError::Unmodelled(what) => DriverError::Unmodelled(what),
    }
}

fn input(action: &Action) -> Input {
    Input { action: action.name().to_string(), args: action.args() }
}

/// `input` as the driver's types write it, so recorded arguments compare equal to the ones
/// [`Adapter::inputs`] lists. Fails on an input the model has no action for.
pub fn canonical(given: &Input) -> Result<Input, String> {
    Action::from_step(&given.action, &given.args).map(|a| input(&a))
}

impl Adapter for RaftRsAdapter {
    /// Every finite input of [`STEPS`], then the schedule's message inputs.
    fn inputs(&self) -> Vec<Input> {
        let finite = Action::all().into_iter().filter(|a| STEPS.contains(&a.name()));
        finite.map(|a| input(&a)).chain(self.messages.iter().cloned()).collect()
    }

    fn apply(&mut self, given: &Input) -> Result<Applied, DriverError> {
        let action = Action::from_step(&given.action, &given.args).map_err(DriverError::Broken)?;
        let driver = &mut self.driver;
        let applied = catch_unwind(AssertUnwindSafe(|| dispatch(driver, &action)))
            .map_err(|panic| {
                let why = panic
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| panic.downcast_ref::<&str>().map(|s| (*s).to_string()))
                    .unwrap_or_default();
                DriverError::Broken(format!("raft-rs panicked on {given}: {why}"))
            })?
            .map_err(driver_error)?;
        // The R2 control's adapter bug: a tick given twice.
        #[cfg(feature = "control-double-tick")]
        if matches!(action, Action::Tick { .. }) {
            dispatch(&mut self.driver, &action).map_err(driver_error)?;
        }
        // The drive checks states, not the Storage operations the testbed's own harness logs.
        self.driver.ops.clear();
        Ok(match applied {
            generated::Applied::Took => Applied::Took,
            generated::Applied::Refused(why) => Applied::Refused(why),
            generated::Applied::Unsupported(why) => Applied::Unsupported(why),
        })
    }

    fn observe(&self) -> Result<Value, DriverError> {
        let observed = generated::Driver::observe(&self.driver).map_err(driver_error)?;
        spock_trace::drive::to_value(&observed)
    }
}

/// Inputs a caller chose for a drive of [`MODEL`], and how.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Schedule {
    /// How the inputs were chosen: the walk or the hand that wrote them.
    pub source: String,
    inputs: Vec<Input>,
}

impl Schedule {
    pub fn from_json(text: &str) -> Result<Schedule, String> {
        serde_json::from_str(text).map_err(|e| format!("not a schedule: {e}"))
    }

    /// The inputs, each as [`canonical`] writes it.
    pub fn inputs(&self) -> Result<Vec<Input>, String> {
        self.inputs.iter().map(canonical).collect()
    }
}
