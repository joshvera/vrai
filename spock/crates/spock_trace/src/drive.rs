//! Drive a system from its spec, in process, a step at a time, with nothing logged inside the
//! system (F0022).
//!
//! An [`Adapter`] is the system under test seen from the spec: one call per input the model
//! gives (`Action::all()`), and an observation of the state the spec names. A [`Drive`] opens
//! the model once, and for each run starts a fresh system, then repeats: ask the model which
//! inputs are enabled in the states the run could be in, pick one, apply it, observe, and push
//! the step to the trace session. The oracle is `spock trace`'s, a behavior of the model that
//! matches every observation, never equality with a predicted state: the system may resolve
//! the model's nondeterminism any way the model allows, and hidden steps may come between
//! observations.
//!
//! ```no_run
//! # use spock_trace::drive::{Adapter, Drive, DriverError};
//! fn conforms<A: Adapter>(store: impl FnMut() -> Result<A, DriverError>) {
//!     let driven = Drive::new("specs/kvs.spock", Some("small"))
//!         .seeds(0..50)
//!         .steps(30)
//!         .run(store)
//!         .unwrap_or_else(|failed| panic!("{failed}"));
//!     assert!(driven.steps > 0);
//! }
//! ```
//!
//! The code `spock types --lang rust` generates for a model (a `Driver` trait, `Action`,
//! `dispatch`) becomes an adapter with [`crate::adapter!`].

use std::{collections::BTreeMap, fmt, ops::Range};

use serde::{Deserialize, Serialize};
pub use serde_json::Value;
use serde_json::json;
use spock_engine::{
    trace::{Holds, Options, Outcome, Report, Session},
    walk::Rng,
};
use spock_ir::Event;

use crate::check::{Coverage, CoverageSuite, Rejected, TRACE, check_program};
use crate::recording::Loaded;

/// One input: an action's name and its arguments after `self`, as a trace line writes them.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub action: String,
    pub args: Value,
}

impl fmt::Display for Input {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", self.action, self.args)
    }
}

/// What the system did with an input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Applied {
    /// It took the step: its effects are in the next observation.
    Took,
    /// It refused the input and changed nothing, as a guard of its own.
    Refused(String),
    /// The adapter can't give this input; the run goes on without it.
    Unsupported(String),
}

/// A failure of the adapter, not of the system: the run stops.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DriverError {
    /// The adapter or its harness broke.
    Broken(String),
    /// The system did something the model's types have no value for.
    Unmodelled(String),
}

impl fmt::Display for DriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriverError::Broken(why) => f.write_str(why),
            DriverError::Unmodelled(what) => write!(f, "outside the model: {what}"),
        }
    }
}

/// The system under test, as the spec sees it. Each run gets a fresh one.
///
/// It logs nothing: `apply` calls the system's own API, and `observe` reads its state through
/// its getters into the shape of the model's `State`, as a trace line's `state` (fields left
/// out are unknown). A step the system takes by itself is either an input here (a `tick`,
/// `flush` or `deliver` hook the adapter calls, so the model picks when it happens) or a
/// hidden action of the model, which may come between any two observations.
pub trait Adapter {
    /// Every input the model may give, as the generated `Action::all()` lists them.
    fn inputs(&self) -> Vec<Input>;
    /// Gives the system `input`.
    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError>;
    /// The system's state now, as a trace line's `state`.
    fn observe(&self) -> Result<Value, DriverError>;
    /// The states the system was seen in during the last `apply`, oldest first, from hooks
    /// inside it (a log or event bridge, as a `spock_trace` collector records them): a state
    /// the call passes through that only an observation during it sees. Each must be the one
    /// before it, the state before the call first, or steps of the model from it; the call's
    /// own line is checked as before. None by default.
    fn saw(&mut self) -> Result<Vec<Value>, DriverError> {
        Ok(Vec::new())
    }
}

/// An [`Adapter`] for a type that implements the `Driver` trait that `spock types --lang
/// rust` generated in module `$generated`: `adapter!(pub Store, kvs::Kvs, kvs::generated)`
/// declares `pub struct Store(pub kvs::Kvs)`.
#[macro_export]
macro_rules! adapter {
    ($vis:vis $name:ident, $driver:ty, $($generated:ident)::+) => {
        $vis struct $name(pub $driver);

        impl $crate::drive::Adapter for $name {
            fn inputs(&self) -> Vec<$crate::drive::Input> {
                $($generated)::+::Action::all()
                    .iter()
                    .map(|a| $crate::drive::Input { action: a.name().to_string(), args: a.args() })
                    .collect()
            }

            fn apply(
                &mut self,
                input: &$crate::drive::Input,
            ) -> Result<$crate::drive::Applied, $crate::drive::DriverError> {
                use $($generated)::+ as generated;
                let action = generated::Action::from_step(&input.action, &input.args)
                    .map_err($crate::drive::DriverError::Broken)?;
                match generated::dispatch(&mut self.0, &action) {
                    Ok(generated::Applied::Took) => Ok($crate::drive::Applied::Took),
                    Ok(generated::Applied::Refused(why)) => Ok($crate::drive::Applied::Refused(why)),
                    Ok(generated::Applied::Unsupported(why)) => {
                        Ok($crate::drive::Applied::Unsupported(why))
                    }
                    Err(generated::DriverError::Broken(why)) => {
                        Err($crate::drive::DriverError::Broken(why))
                    }
                    Err(generated::DriverError::Unmodelled(what)) => {
                        Err($crate::drive::DriverError::Unmodelled(what.to_string()))
                    }
                }
            }

            fn observe(&self) -> Result<$crate::drive::Value, $crate::drive::DriverError> {
                use $($generated)::+::Driver as _;
                let observed = self.0.observe().map_err(|e| match e {
                    $($generated)::+::DriverError::Broken(why) => {
                        $crate::drive::DriverError::Broken(why)
                    }
                    $($generated)::+::DriverError::Unmodelled(what) => {
                        $crate::drive::DriverError::Unmodelled(what.to_string())
                    }
                })?;
                $crate::drive::to_value(&observed)
            }
        }
    };
}

#[doc(hidden)]
pub fn to_value<T: serde::Serialize>(observed: &T) -> Result<Value, DriverError> {
    serde_json::to_value(observed).map_err(|e| DriverError::Broken(e.to_string()))
}

/// How a model is driven: one run per seed, how long each, and how often to try an input the
/// model disables.
#[derive(Debug, Clone)]
pub struct Drive<'a> {
    spec: &'a str,
    model: Option<&'a str>,
    seeds: Range<u64>,
    steps: u32,
    disabled_every: Option<u32>,
    max_states: usize,
    coverage: Option<Coverage>,
}

/// The environment variable that replaces [`Drive::seeds`] with one seed, to replay a failure.
pub const SEED_ENV: &str = "SPOCK_DRIVE_SEED";

/// The environment variable naming a folder where each run's trace is written, as
/// `<seed>.jsonl`, once it ends: input for `spock trace`, and for comparing drivers.
pub const DUMP_ENV: &str = "SPOCK_DRIVE_DUMP";

/// The seeds a drive runs: [`SEED_ENV`]'s alone when it names one, else `seeds`.
pub fn replayed(seeds: Range<u64>) -> Range<u64> {
    match std::env::var(SEED_ENV).ok().and_then(|s| s.parse::<u64>().ok()) {
        Some(seed) => seed..seed + 1,
        None => seeds,
    }
}

impl<'a> Drive<'a> {
    /// Drives `model` of the spec at `spec` (or its only model): seeds `0..20`, 20 steps each,
    /// no disabled inputs.
    pub fn new(spec: &'a str, model: Option<&'a str>) -> Self {
        Drive {
            spec,
            model,
            seeds: 0..20,
            steps: 20,
            disabled_every: None,
            max_states: Options::default().max_states,
            coverage: None,
        }
    }

    /// One run per seed; a run's picks depend on its seed alone. An empty range fails
    /// coverage unless [`SEED_ENV`] selects a seed to replay.
    pub fn seeds(mut self, seeds: Range<u64>) -> Self {
        self.seeds = seeds;
        self
    }

    pub fn steps(mut self, steps: u32) -> Self {
        self.steps = steps;
        self
    }

    /// About once every `n` steps, give an input the model disables in every state the run
    /// could be in: the system must refuse it.
    pub fn disabled_every(mut self, n: u32) -> Self {
        self.disabled_every = (n > 0).then_some(n);
        self
    }

    /// The coverage the runs must reach together, as [`CoverageSuite::check_coverage`] judges
    /// it once every seed ran. A refusal's stutter line doesn't count against `max_stutters`.
    pub fn coverage(mut self, coverage: Coverage) -> Self {
        self.coverage = Some(coverage);
        self
    }

    /// [`Drive::run`], panicking with the failure.
    #[track_caller]
    pub fn assert_conforms<A: Adapter>(
        &self,
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> DriveReport {
        match self.run(start) {
            Ok(report) => report,
            Err(failed) => panic!("spock drive failed:\n{failed}"),
        }
    }

    /// The most states a run may be in at once before the session gives up (`--max-states`).
    pub fn max_states(mut self, n: usize) -> Self {
        self.max_states = n;
        self
    }

    /// Runs the drive, `start` making each run's fresh system. The first failure stops it.
    pub fn run<A: Adapter>(
        &self,
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> Result<DriveReport, Box<Failed>> {
        let seeds = replayed(self.seeds.clone());
        let seed = seeds.start;
        if seeds.is_empty() {
            return Err(self.failed(
                seed,
                Failure::Coverage,
                format!("empty seed range {seeds:?}: drive requires at least one seed"),
            ));
        }
        self.run_seeds(seed, seeds, None, start)
    }

    /// Experimental F0024 execution primitive for a validated, sequential took-only
    /// schedule. The caller supplies the independently checked count via `steps`,
    /// the original seed and a fresh adapter. Neither the seed range nor the
    /// environment chooses calls. This does not verify a package or attest a reset.
    #[doc(hidden)]
    pub fn experimental_run_recorded<A: Adapter>(
        &self,
        seed: u64,
        inputs: &[Input],
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> Result<DriveReport, Box<Failed>> {
        if inputs.is_empty() || inputs.len() != self.steps as usize {
            let message = format!(
                "recorded drive needs a nonempty schedule of {} inputs, got {}",
                self.steps,
                inputs.len()
            );
            return Err(self.failed(
                seed,
                Failure::Runtime(DriverError::Broken(message.clone())),
                message,
            ));
        }
        self.run_seeds(seed, std::iter::once(seed), Some(inputs), start)
    }

    fn run_seeds<A: Adapter>(
        &self,
        seed: u64,
        seeds: impl Iterator<Item = u64>,
        recorded: Option<&[Input]>,
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> Result<DriveReport, Box<Failed>> {
        let loaded = self.load().map_err(|message| self.failed(seed, Failure::Spec, message))?;
        // What the run is checked against, for a recording to bind (#562).
        match self.drive_loaded(&loaded, seed, seeds, recorded, start) {
            Ok(mut report) => {
                report.spec_digest = Some(loaded.digest);
                Ok(report)
            }
            Err(mut failed) => {
                failed.spec_digest = Some(loaded.digest);
                Err(failed)
            }
        }
    }

    fn drive_loaded<A: Adapter>(
        &self,
        loaded: &Loaded,
        seed: u64,
        seeds: impl Iterator<Item = u64>,
        recorded: Option<&[Input]>,
        mut start: impl FnMut() -> Result<A, DriverError>,
    ) -> Result<DriveReport, Box<Failed>> {
        let program = &loaded.program;
        let options = Options { max_states: self.max_states };
        let mut session = Session::open(program, &options).map_err(|outcome| {
            self.failed(seed, Failure::Spec, format!("the model can't be driven: {outcome:?}"))
        })?;
        // A refusal of an input the model enables fails only when every step is observed.
        let strict = program.model.hidden.is_empty();
        let mut driven = DriveReport::default();
        for run_seed in seeds {
            let system = start()
                .map_err(|e| self.failed(run_seed, Failure::Runtime(e.clone()), e.to_string()))?;
            let mut run = Run {
                drive: self,
                loaded,
                session: &mut session,
                rng: Rng::new(run_seed),
                seed: run_seed,
                strict,
                lines: Vec::new(),
                inputs: Vec::new(),
                refusals: 0,
            };
            run.go(system, &mut driven, recorded)?;
            if self.coverage.is_some() {
                run.cover(&mut driven.coverage)?;
            }
            session.reset();
            driven.seeds_run += 1;
        }
        if let Some(required) = &self.coverage {
            driven.coverage.check_coverage(required).map_err(|e| {
                // Coverage is of every run together: the failure names the first seed.
                self.failed(seed, Failure::Coverage, e.to_string())
            })?;
        }
        Ok(driven)
    }

    /// The program the drive checks against, and the digest of the exact files it was
    /// built from ([`crate::recording::spec_digest`]).
    fn load(&self) -> Result<Loaded, String> {
        crate::recording::load(self.spec, self.model)
    }

    fn failed(&self, seed: u64, failure: Failure, message: String) -> Box<Failed> {
        Box::new(Failed {
            seed,
            step: 0,
            failure,
            inputs: Vec::new(),
            trace: String::new(),
            rejected: None,
            message,
            spec_digest: None,
        })
    }
}

/// What a drive did, as `turmoil()`'s `SimulationReport` says it: the seeds run and the
/// coverage they reached together (empty unless [`Drive::coverage`] asked for it).
#[derive(Debug, Clone, Default)]
pub struct DriveReport {
    /// How many seeds ran, a run each.
    pub seeds_run: u32,
    /// Steps the systems took.
    pub steps: u64,
    /// Inputs the systems refused: disabled ones, or enabled in only some of the states a run
    /// could be in.
    pub refused: u64,
    pub unsupported: u64,
    /// How many times each action was taken.
    pub taken: BTreeMap<String, u64>,
    pub coverage: CoverageSuite,
    /// The digest of the spec files the drive loaded ([`crate::recording::spec_digest`]).
    pub spec_digest: Option<String>,
}

/// Why a drive failed, in the turmoil runner's terms, and the refusal check it lacks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Failure {
    /// The spec doesn't load, its model can't be driven, or the check could not finish: a
    /// part of the model failed to evaluate on the run (`spock trace`'s `error` outcome).
    Spec,
    /// The adapter failed, or the system did what the model's types exclude.
    Runtime(DriverError),
    /// No behavior of the model matches what the system was seen to do: [`Failed::rejected`]
    /// is `spock trace`'s report on [`Failed::trace`].
    Conformance,
    /// The system refused an input the model enables in every state the run could be in.
    RefusedEnabled,
    /// No seeds were selected, or the runs missed the coverage [`Drive::coverage`] asked for.
    Coverage,
}

/// A failed run: enough to replay it (`SPOCK_DRIVE_SEED`), and its trace for `spock trace`.
#[derive(Debug, Clone)]
pub struct Failed {
    /// The seed of the failed run; setting [`SEED_ENV`] to it runs that seed alone.
    pub seed: u64,
    /// The step it failed at, from 1; 0 for the initial state.
    pub step: u32,
    pub failure: Failure,
    /// The inputs the run gave, the last the one that failed.
    pub inputs: Vec<Input>,
    /// The run as a JSON-lines trace, the failing line last: `spock trace SPEC -` reads it.
    pub trace: String,
    /// `spock trace`'s verdict on [`Failed::trace`], for a [`Failure::Conformance`].
    pub rejected: Option<Rejected>,
    /// `spock trace`'s report, or why the run stopped.
    pub message: String,
    /// The digest of the spec files the drive loaded and checked the run against
    /// ([`crate::recording::spec_digest`]); `None` if it loaded none.
    pub spec_digest: Option<String>,
}

impl fmt::Display for Failed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "seed {} (replay with {SEED_ENV}={}) failed at step {}: {:?}",
            self.seed, self.seed, self.step, self.failure
        )?;
        let inputs: Vec<String> = self.inputs.iter().map(Input::to_string).collect();
        writeln!(f, "inputs: {}", inputs.join(", "))?;
        f.write_str(&self.message)
    }
}

impl std::error::Error for Failed {}

/// One run: a fresh system, driven until `steps` or until no input is left.
struct Run<'r, 'a> {
    drive: &'r Drive<'a>,
    /// What every check of this run is against: the spec is never read again (#562).
    loaded: &'r Loaded,
    session: &'r mut Session,
    rng: Rng,
    seed: u64,
    strict: bool,
    /// The trace so far, a JSON line each.
    lines: Vec<String>,
    inputs: Vec<Input>,
    /// The stutter lines refusals pushed, which coverage doesn't count as stutters.
    refusals: usize,
}

impl Run<'_, '_> {
    fn go<A: Adapter>(
        &mut self,
        mut system: A,
        driven: &mut DriveReport,
        recorded: Option<&[Input]>,
    ) -> Result<(), Box<Failed>> {
        let observed = system.observe().map_err(|e| self.driver(0, e))?;
        self.push(0, json!({ "state": observed }))?;
        let inputs = system.inputs();
        let mut probes = inputs
            .iter()
            .map(|i| self.event(json!({ "action": i.action, "args": i.args }), 2, None))
            .collect::<Result<Vec<Event>, _>>()?;
        let mut live: Vec<bool> = vec![true; inputs.len()];
        for step in 1..=self.drive.steps {
            let number = self.lines.len() as u32 + 1;
            for probe in &mut probes {
                probe.line = number;
            }
            let enabled = self.session.enabled_many(&probes).map_err(|outcome| {
                self.diverged(
                    step,
                    Report {
                        matched: 0,
                        most: 0,
                        generated: 0,
                        elapsed: Default::default(),
                        outcome,
                    },
                )
            })?;
            let i = if let Some(schedule) = recorded {
                // Resolve by action AND arguments. A disabled or missing call must
                // stop here, even if other inputs are enabled.
                let requested = &schedule[step as usize - 1];
                let Some(i) = inputs.iter().position(|input| input == requested) else {
                    return Err(self.driver(
                        step,
                        DriverError::Broken(format!(
                            "recorded input {requested} is absent from the adapter"
                        )),
                    ));
                };
                if enabled[i].holds == Holds::None {
                    return Err(self.driver(
                        step,
                        DriverError::Broken(format!("recorded input {requested} is disabled")),
                    ));
                }
                i
            } else {
                let pick = |holds: &dyn Fn(Holds) -> bool| -> Vec<usize> {
                    (0..inputs.len()).filter(|&i| live[i] && holds(enabled[i].holds)).collect()
                };
                let on = pick(&|h| h != Holds::None);
                let off = pick(&|h| h == Holds::None);
                let probe_off = !off.is_empty()
                    && self.drive.disabled_every.is_some_and(|n| self.rng.below(n as usize) == 0);
                let from = if probe_off || on.is_empty() { &off } else { &on };
                if from.is_empty() {
                    break;
                }
                from[self.rng.below(from.len())]
            };
            let input = &inputs[i];
            self.inputs.push(input.clone());
            let applied = system.apply(input).map_err(|e| self.driver(step, e))?;
            let seen = system.saw().map_err(|e| self.driver(step, e))?;
            if recorded.is_some() && (applied != Applied::Took || !seen.is_empty()) {
                return Err(self.driver(step, DriverError::Broken(format!(
                    "recorded input {input} requires took without hooks, got {applied:?} with {} hooks",
                    seen.len()
                ))));
            }
            let end = match applied {
                Applied::Unsupported(_) if seen.is_empty() => Value::Null,
                _ => system.observe().map_err(|e| self.driver(step, e))?,
            };
            self.inside(step, input, seen, &end)?;
            match applied {
                Applied::Took => {
                    self.push(
                        step,
                        json!({ "action": input.action, "args": input.args, "state": end }),
                    )?;
                    driven.steps += 1;
                    *driven.taken.entry(input.action.clone()).or_default() += 1;
                }
                Applied::Refused(why) => {
                    if self.strict && enabled[i].holds == Holds::All {
                        let message = format!(
                            "the system refused {input} ({why}), which the model enables in \
                             every state the run could be in"
                        );
                        return Err(self.fail(step, Failure::RefusedEnabled, message));
                    }
                    // A refusal changes nothing: the state after is the state before.
                    self.push(step, json!({ "stutter": true, "state": end }))?;
                    self.refusals += 1;
                    driven.refused += 1;
                }
                Applied::Unsupported(_) => {
                    live[i] = false;
                    driven.unsupported += 1;
                }
            }
        }
        let report = self.session.finish();
        self.dump();
        if !matches!(report.outcome, Outcome::Matches { .. }) {
            return Err(self.diverged(self.drive.steps, report));
        }
        Ok(())
    }

    /// Checks `seen`, the states the system was in during `input`'s call, in order, and then
    /// `end`, the state after it: each one the one before it (the state before the call, first)
    /// or steps of the model from it, so the run goes through every state seen and ends where
    /// the call left it. The session is as it was after, and the call's own line is checked
    /// from the state before it, as without hooks: the model takes `input` to `end`.
    fn inside(
        &mut self,
        step: u32,
        input: &Input,
        seen: Vec<Value>,
        end: &Value,
    ) -> Result<(), Box<Failed>> {
        if seen.is_empty() {
            return Ok(());
        }
        let mark = self.session.mark();
        let mut lines = Vec::new();
        let last = seen.len();
        for (k, state) in seen.into_iter().chain([end.clone()]).enumerate() {
            let line = json!({ "state": state });
            let number = (self.lines.len() + lines.len()) as u32 + 1;
            let event = self.event(line.clone(), number, Some(step))?;
            lines.push(line.to_string());
            if let Err(report) = self.session.push(&event) {
                self.session.rewind(mark);
                // The failing trace ends with those states, unnamed: `spock trace` rejects
                // it too.
                self.lines.extend(lines);
                let mut failed = self.diverged(step, report);
                let what = if k < last {
                    format!("a state seen during {input}")
                } else {
                    format!("the state after {input} doesn't follow from those seen during it")
                };
                failed.message = format!("{what}:\n{}", failed.message);
                return Err(failed);
            }
        }
        self.session.rewind(mark);
        Ok(())
    }

    /// Adds the run's coverage, checked whole, to `suite`, not counting refusals as stutters.
    fn cover(&self, suite: &mut CoverageSuite) -> Result<(), Box<Failed>> {
        match self.recheck(&self.lines.join("\n")) {
            Ok(mut matched) => {
                matched.stutters = matched.stutters.saturating_sub(self.refusals);
                suite.record(&matched);
                Ok(())
            }
            // A recheck that could not decide (the state limit, a part that fails to evaluate)
            // says nothing about the system.
            Err(rejected) if rejected.is_error() => {
                Err(self.fail(self.drive.steps, Failure::Spec, rejected.to_string()))
            }
            Err(rejected) => {
                let message = rejected.to_string();
                Err(self.fail(self.drive.steps, Failure::Conformance, message))
            }
        }
    }

    /// Writes the run's trace to [`DUMP_ENV`]'s folder, if it names one.
    fn dump(&self) {
        let Some(folder) = std::env::var_os(DUMP_ENV).filter(|f| !f.is_empty()) else {
            return;
        };
        let folder = std::path::PathBuf::from(folder);
        let text: String = self.lines.iter().map(|l| format!("{l}\n")).collect();
        let written = std::fs::create_dir_all(&folder)
            .and_then(|()| std::fs::write(folder.join(format!("{}.jsonl", self.seed)), text));
        if let Err(e) = written {
            eprintln!("spock_trace::drive: can't write {}: {e}", folder.display());
        }
    }

    /// Reads `line` as the trace's line `number`, the initial state's when 1.
    /// Only the adapter's input inventory is parsed without an observation step.
    fn event(&self, line: Value, number: u32, step: Option<u32>) -> Result<Event, Box<Failed>> {
        spock_types::trace_line(&self.loaded.program, &line.to_string(), number, number == 1)
            .map_err(|d| {
                let message = format!("line {number}: {}", d.message);
                match step {
                    Some(step) => self.driver(step, DriverError::Unmodelled(message)),
                    None => self.fail(0, Failure::Spec, message),
                }
            })
    }

    /// Pushes `line`, the run's next.
    fn push(&mut self, step: u32, line: Value) -> Result<(), Box<Failed>> {
        let number = self.lines.len() as u32 + 1;
        let event = self.event(line.clone(), number, Some(step))?;
        self.lines.push(line.to_string());
        match self.session.push(&event) {
            Ok(_) => Ok(()),
            Err(report) => Err(self.diverged(step, report)),
        }
    }

    /// The failure at `step` that the session's `report` gives: `spock trace`'s own verdict
    /// on the run's trace. A check that could not finish (a part of the model that fails to
    /// evaluate) is [`Failure::Spec`]: it says nothing about the system.
    fn diverged(&self, step: u32, report: Report) -> Box<Failed> {
        let failure = match report.outcome {
            Outcome::Error { .. } => Failure::Spec,
            _ => Failure::Conformance,
        };
        let text = self.lines.join("\n");
        let (rejected, message) = match self.recheck(&text) {
            Err(rejected) => {
                let message = rejected.to_string();
                (Some(rejected), message)
            }
            Ok(_) => (None, format!("{:?}", report.outcome)),
        };
        let mut failed = self.fail(step, failure, message);
        failed.rejected = rejected;
        failed
    }

    /// Checks the run's trace against the program the drive loaded, not the spec as it is now.
    fn recheck(&self, text: &str) -> Result<crate::check::Matched, Rejected> {
        let loaded = self.loaded;
        check_program(&loaded.path, &loaded.source, &loaded.program, TRACE, text)
    }

    fn driver(&self, step: u32, error: DriverError) -> Box<Failed> {
        let message = error.to_string();
        self.fail(step, Failure::Runtime(error), message)
    }

    fn fail(&self, step: u32, failure: Failure, message: String) -> Box<Failed> {
        Box::new(Failed {
            seed: self.seed,
            step,
            failure,
            inputs: self.inputs.clone(),
            trace: self.lines.join("\n"),
            rejected: None,
            message,
            spec_digest: None,
        })
    }
}
