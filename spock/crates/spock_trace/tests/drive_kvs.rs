//! Drives the snapshot-isolation store in process from its spec (F0022): no log in the store,
//! an adapter of one method per input and an observation, and `spock trace`'s matching as the
//! oracle. Each seeded fault fails the drive.

#[path = "drive/kvs_generated.rs"]
#[rustfmt::skip]
mod generated;
#[path = "drive/kvs_bounded.rs"]
mod bounded;
#[path = "drive/kvs_store.rs"]
mod store;

use generated::{Applied, DriverError, Key, Map, Observation, SpockOption, State, TxId, Val};
use spock_trace::{Spec, drive::Failure};
use store::{Fault, Store};

const SPEC: &str = "tests/drive/kvs.spock";
const KEYS: [Key; 2] = [Key::K1, Key::K2];
const TXS: [TxId; 3] = [TxId::T1, TxId::T2, TxId::T3];

/// The adapter: the store's own API, and its getters read into the model's `State`.
struct Kvs(Store<Key, Val, TxId>);

fn applied<E: std::fmt::Debug>(r: Result<(), E>) -> Applied {
    match r {
        Ok(()) => Applied::Took,
        Err(e) => Applied::Refused(format!("{e:?}")),
    }
}

impl generated::Driver for Kvs {
    fn init(_: &State) -> Result<Self, DriverError> {
        Ok(Kvs(Store::default()))
    }

    fn open_tx(&mut self, t: TxId) -> Result<Applied, DriverError> {
        Ok(applied(self.0.begin(t)))
    }

    fn add(&mut self, t: TxId, k: Key, v: Val) -> Result<Applied, DriverError> {
        Ok(applied(self.0.insert(&t, k, v)))
    }

    fn update(&mut self, t: TxId, k: Key, v: Val) -> Result<Applied, DriverError> {
        Ok(applied(self.0.update(&t, k, v)))
    }

    fn remove(&mut self, t: TxId, k: Key) -> Result<Applied, DriverError> {
        Ok(applied(self.0.delete(&t, k)))
    }

    fn rollback_tx(&mut self, t: TxId) -> Result<Applied, DriverError> {
        Ok(applied(self.0.rollback(&t)))
    }

    fn close_tx(&mut self, t: TxId) -> Result<Applied, DriverError> {
        Ok(applied(self.0.commit(&t)))
    }

    fn observe(&self) -> Result<Observation, DriverError> {
        let s = &self.0;
        let opt = |v: Option<&Val>| -> SpockOption<Val> { v.cloned().into() };
        let view = |t: &TxId| -> Map<Key, SpockOption<Val>> {
            KEYS.iter().map(|k| (k.clone(), opt(s.read(t, k).flatten()))).collect()
        };
        Ok(Observation {
            store: Some(KEYS.iter().map(|k| (k.clone(), opt(s.get(k)))).collect()),
            tx: Some(TXS.iter().filter(|t| s.is_open(t)).cloned().collect()),
            snapshot_store: Some(TXS.iter().map(|t| (t.clone(), view(t))).collect()),
            written: Some(TXS.iter().map(|t| (t.clone(), s.written(t))).collect()),
            missed: Some(TXS.iter().map(|t| (t.clone(), s.missed(t))).collect()),
        })
    }
}

spock_trace::adapter!(Adapted, Kvs, generated);

fn drive(
    fault: Option<Fault>,
) -> Result<spock_trace::drive::DriveReport, Box<spock_trace::drive::Failed>> {
    Spec::new(SPEC, Some("small")).drive().seeds(0..200).steps(30).disabled_every(4).run(|| {
        let mut store = Store::default();
        store.fault = fault;
        Ok(Adapted(Kvs(store)))
    })
}

#[test]
fn the_store_conforms() {
    let driven = drive(None).unwrap_or_else(|f| panic!("{f}"));
    eprintln!("{driven:?}");
    assert_eq!(driven.seeds_run, 200);
    // Every input the model gives was taken somewhere, and some were refused.
    for action in ["open_tx", "add", "update", "remove", "rollback_tx", "close_tx"] {
        assert!(
            driven.taken.get(&format!("State::{action}")).is_some_and(|&n| n > 0),
            "{action} never taken"
        );
    }
    assert!(driven.refused > 0);
}

#[test]
fn a_commit_without_conflict_check_diverges() {
    let failed = drive(Some(Fault::NoConflictCheck)).expect_err("the fault is caught");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
    assert_eq!(failed.inputs.last().map(|i| i.action.as_str()), Some("State::close_tx"));
}

#[test]
fn a_rollback_that_leaves_the_transaction_open_diverges() {
    let failed = drive(Some(Fault::RollbackKeepsOpen)).expect_err("the fault is caught");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
    assert_eq!(failed.inputs.last().map(|i| i.action.as_str()), Some("State::rollback_tx"));
}

#[test]
fn refusing_an_enabled_open_fails() {
    let failed = drive(Some(Fault::TwoOpenAtMost)).expect_err("the fault is caught");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::RefusedEnabled);
    assert_eq!(failed.inputs.last().map(|i| i.action.as_str()), Some("State::open_tx"));
}

#[test]
fn a_failed_run_replays_from_its_seed() {
    let failed = drive(Some(Fault::NoConflictCheck)).expect_err("the fault is caught");
    let again = Spec::new(SPEC, Some("small"))
        .drive()
        .seeds(failed.seed..failed.seed + 1)
        .steps(30)
        .disabled_every(4)
        .run(|| {
            let mut store = Store::default();
            store.fault = Some(Fault::NoConflictCheck);
            Ok(Adapted(Kvs(store)))
        })
        .expect_err("the same run fails again");
    assert_eq!(again.inputs, failed.inputs);
    assert_eq!(again.trace, failed.trace);
}

#[test]
fn recorded_order_stops_before_applying_a_disabled_input() {
    let open = generated::Action::OpenTx { t: TxId::T1 };
    let input = spock_trace::drive::Input { action: open.name().into(), args: open.args() };
    let failed = Spec::new(SPEC, Some("small"))
        .drive()
        .steps(2)
        .experimental_run_recorded(17, &[input.clone(), input.clone()], || {
            Ok(Adapted(Kvs(Store::default())))
        })
        .unwrap_err();
    assert!(matches!(failed.failure, Failure::Runtime(_)));
    assert_eq!(failed.step, 2);
    assert_eq!(failed.inputs, [input], "the second open must never be sent");
}

#[test]
fn a_refusal_cannot_reproduce_a_recorded_took_failure() {
    let inputs = TXS.map(|t| {
        let open = generated::Action::OpenTx { t };
        spock_trace::drive::Input { action: open.name().into(), args: open.args() }
    });
    let failed = Spec::new(SPEC, Some("small"))
        .drive()
        .steps(3)
        .experimental_run_recorded(17, &inputs, || {
            let mut store = Store::default();
            store.fault = Some(Fault::TwoOpenAtMost);
            Ok(Adapted(Kvs(store)))
        })
        .unwrap_err();
    assert!(matches!(failed.failure, Failure::Runtime(_)));
    assert_eq!(failed.step, 3);
    assert_eq!(failed.inputs, inputs);
}
