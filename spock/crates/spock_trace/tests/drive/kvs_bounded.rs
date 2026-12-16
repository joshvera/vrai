//! F0022, small model. One reset path per open set and input, plus one longer history.
//! Evidence covers the adapter's Took/Refused boundary on just these paths.

use std::collections::BTreeSet;

use crate::generated::Action::{self, OpenTx, RollbackTx};
use crate::generated::TxId::{T1, T2, T3};
use crate::{Adapted, Fault, KEYS, Kvs, SPEC, SpockOption, State, Store, TXS, TxId};
use serde_json::{Value, json};
use spock_engine::trace::{Enabled, Holds, Options, Outcome, Session};
use spock_ir::Program;
use spock_trace::drive::{Adapter, Applied, Input};

fn empty() -> State {
    let store = || KEYS.map(|k| (k, SpockOption::None)).into_iter().collect();
    State {
        store: store(),
        tx: Default::default(),
        snapshot_store: TXS.map(|t| (t, store())).into_iter().collect(),
        written: TXS.map(|t| (t, Default::default())).into_iter().collect(),
        missed: TXS.map(|t| (t, Default::default())).into_iter().collect(),
    }
}

#[derive(Clone, Copy, Debug)]
enum Seed {
    Healthy,
    Store(Fault),
    AlwaysRefuse,
    MissingOpen,
    Unsupported,
    DisabledSuccess,
    MutateOnRefusal,
    AfterTwoRollbacks,
}

// The synthetic faults live at the adapter boundary. Count real successful rollbacks
// within this reset, independently of the model and the position in the test path.
struct Subject {
    system: Adapted,
    seed: Seed,
    rollbacks: usize,
}

impl Subject {
    fn reset(seed: Seed) -> Self {
        let mut store = Store::default();
        if let Seed::Store(fault) = seed {
            store.fault = Some(fault);
        }
        Self { system: Adapted(Kvs(store)), seed, rollbacks: 0 }
    }

    fn observe(&self) -> State {
        // Unlike Observation, State requires all five fields.
        serde_json::from_value(self.system.observe().unwrap()).expect("incomplete KVS observation")
    }

    fn inputs(&self) -> Vec<Input> {
        let mut inputs = self.system.inputs();
        if matches!(self.seed, Seed::MissingOpen) {
            inputs.retain(|i| i.action != "State::open_tx");
        }
        inputs
    }

    fn apply(&mut self, action: &Action, input: &Input) -> Applied {
        match (self.seed, action) {
            (Seed::AlwaysRefuse, _) => return Applied::Refused("always".into()),
            (Seed::Unsupported, _) => return Applied::Unsupported("removed".into()),
            (Seed::AfterTwoRollbacks, OpenTx { .. }) if self.rollbacks == 2 => {
                return Applied::Refused("history".into());
            }
            _ => {}
        }
        let applied = self.system.apply(input).unwrap();
        if let RollbackTx { t } = action {
            match (&applied, self.seed) {
                (Applied::Took, _) => self.rollbacks += 1,
                (Applied::Refused(_), Seed::DisabledSuccess) => return Applied::Took,
                (Applied::Refused(_), Seed::MutateOnRefusal) => {
                    let Adapted(Kvs(store)) = &mut self.system;
                    store.begin(t.clone()).unwrap();
                }
                _ => {}
            }
        }
        applied
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Violation {
    Missing,
    Unsupported,
    RefusedEnabled,
    TookDisabled,
    WrongState,
    ChangedOnRefusal,
}

struct Pilot {
    program: Program,
    session: Session,
}

impl Pilot {
    fn new() -> Self {
        let source = std::fs::read_to_string(SPEC).unwrap();
        let program = spock_types::load_all(SPEC, &source, Some("small")).unwrap();
        assert!(program.model.hidden.is_empty());
        let session = Session::open(&program, &Options { max_states: 1 }).unwrap();
        Self { program, session }
    }

    fn push(&mut self, line: Value, number: u32) {
        let event =
            spock_types::trace_line(&self.program, &line.to_string(), number, number == 1).unwrap();
        assert_eq!(self.session.push(&event).unwrap(), 1, "ambiguous line {line}");
    }

    // Return only the last pair, after the whole run has finished. Prefixes are setup.
    fn replay(
        &mut self,
        seed: Seed,
        path: &[Action],
    ) -> Result<(BTreeSet<TxId>, bool), (usize, Violation)> {
        let mut subject = Subject::reset(seed);
        let inputs = subject.inputs();
        self.session.reset();
        let mut expected = empty();
        let initial = subject.observe();
        assert_eq!(initial, expected);
        self.push(json!({"state": initial}), 1);

        let mut last = None;
        for (index, action) in path.iter().enumerate() {
            let step = index + 1;
            let line = u32::try_from(step + 1).unwrap();
            let input = Input { action: action.name().into(), args: action.args() };
            if !inputs.contains(&input) {
                return Err((step, Violation::Missing));
            }

            let before = expected.tx.clone();
            let enabled = match action {
                OpenTx { t } => expected.tx.insert(t.clone()),
                RollbackTx { t } => expected.tx.remove(t),
                _ => panic!("out of scope: {action:?}"),
            };
            // Probe next without constraining the successor. The rollback body alone
            // lacks the outer 't in self.tx' guard.
            let mut event = json!({"action": input.action, "args": input.args});
            let probe =
                spock_types::trace_line(&self.program, &event.to_string(), line, false).unwrap();
            assert_eq!(
                self.session.enabled(&probe).unwrap(),
                Enabled {
                    holds: if enabled { Holds::All } else { Holds::None },
                    enabled: usize::from(enabled),
                    candidates: 1,
                },
                "after {before:?}, input {input}"
            );

            let applied = subject.apply(action, &input);
            let actual = subject.observe();
            let matches_state = actual == expected;
            let took = match applied {
                Applied::Unsupported(_) => return Err((step, Violation::Unsupported)),
                Applied::Refused(_) if enabled => return Err((step, Violation::RefusedEnabled)),
                Applied::Took if !enabled => return Err((step, Violation::TookDisabled)),
                Applied::Took => true,
                Applied::Refused(_) => false,
            };
            if !matches_state {
                eprintln!("{input}: expected {expected:?}, observed {actual:?}");
                let why = if took { Violation::WrongState } else { Violation::ChangedOnRefusal };
                return Err((step, why));
            }
            if !took {
                event = json!({"stutter": true});
            }
            event["state"] = json!(actual);
            self.push(event, line);
            last = Some((before, took));
        }
        let report = self.session.finish();
        assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
        assert_eq!(report.matched, path.len() + 1);
        Ok(last.expect("empty path"))
    }

    fn matrix(&mut self, seed: Seed) {
        let mut pairs = Vec::new();
        let mut successes = 0;
        for mask in 0..8 {
            let mut path = Vec::new();
            for (bit, t) in TXS.into_iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    path.push(OpenTx { t });
                }
            }
            for t in TXS {
                for action in [OpenTx { t: t.clone() }, RollbackTx { t }] {
                    path.push(action.clone());
                    let (before, took) = self
                        .replay(seed, &path)
                        .unwrap_or_else(|err| panic!("{seed:?} {path:?}: {err:?}"));
                    let pair = (before, action);
                    assert!(!pairs.contains(&pair), "duplicate {pair:?}");
                    pairs.push(pair);
                    successes += usize::from(took);
                    path.pop();
                }
            }
        }
        assert_eq!((pairs.len(), successes, pairs.len() - successes), (48, 24, 24));
        eprintln!("{seed:?}: 48 distinct pairs, 24 took, 24 refused");
    }
}

const OPEN: Action = OpenTx { t: T1 };
const ROLLBACK: Action = RollbackTx { t: T1 };
const HISTORY: [Action; 5] = [OPEN, ROLLBACK, OPEN, ROLLBACK, OPEN];

#[test]
fn all_open_sets_and_inputs_from_reset() {
    let mut pilot = Pilot::new();
    pilot.matrix(Seed::Healthy);
    pilot.replay(Seed::Healthy, &HISTORY).unwrap();
    eprintln!("Healthy: finished {HISTORY:?}");
}

#[test]
fn rejects_faults_at_the_first_bad_call() {
    let mut pilot = Pilot::new();
    for (seed, path, violation) in [
        (
            Seed::Store(Fault::TwoOpenAtMost),
            vec![OPEN, OpenTx { t: T2 }, OpenTx { t: T3 }],
            Violation::RefusedEnabled,
        ),
        (Seed::Store(Fault::RollbackKeepsOpen), vec![OPEN, ROLLBACK], Violation::WrongState),
        (Seed::AlwaysRefuse, vec![OPEN], Violation::RefusedEnabled),
        (Seed::MissingOpen, vec![OPEN], Violation::Missing),
        (Seed::Unsupported, vec![OPEN], Violation::Unsupported),
        (Seed::DisabledSuccess, vec![ROLLBACK], Violation::TookDisabled),
        (Seed::MutateOnRefusal, vec![ROLLBACK], Violation::ChangedOnRefusal),
    ] {
        let failure = pilot.replay(seed, &path).unwrap_err();
        eprintln!("{seed:?} {path:?}: {failure:?}");
        assert_eq!(failure, (path.len(), violation), "{seed:?} {path:?}");
    }
}

#[test]
fn pair_coverage_misses_a_fifth_call_fault() {
    let mut pilot = Pilot::new();
    pilot.matrix(Seed::AfterTwoRollbacks);
    let failure = pilot.replay(Seed::AfterTwoRollbacks, &HISTORY).unwrap_err();
    eprintln!("AfterTwoRollbacks {HISTORY:?}: {failure:?}");
    assert_eq!(failure, (5, Violation::RefusedEnabled));
}
