//! A probing walk (`spock_engine::walk::Walks::probe`): what a certificate reads at each
//! state of a walk, for the diff against the Lean evaluator (`ci/walkdiff.py` in the build
//! repository).

mod common;

use std::sync::Mutex;

use spock_engine::walk::{Probe, Walk, Walked, Walks};
use spock_engine::{Options, Outcome, Value};

/// A counter with a bit beside it, refining itself through a mapping that drops the bit.
const ROUND: &str = r#"
type Hour = 0..=2;
struct State { n: Hour, b: Bool }
impl State {
    action init() -> State { State { n: 0, b: false } }
    action tick(self) -> State { State { ..self, n: (self.n + 1) % 3 } }
    action flip(self) -> State { State { ..self, b: !self.b } }
    action to(self, k: Hour) -> State { require (self.n + 1) % 3 == k; State { ..self, n: k } }
    action next(self) -> State { any { self.tick(), self.flip() } }
    fn settled(self) -> State { State { n: self.n, b: false } }
}
spec main {
    init = State::init;
    next = State::next;
    fairness = [
        weakly_fair(State::next, changes: fn(s: State) { s.n }),
        all k: Hour { strongly_fair(fn(s: State) { s.to(k) }) },
    ];
}
model round {
    init = State::init;
    next = State::next;
    deadlock = false;
    fairness = [weakly_fair(State::flip)];
    refines = [main via State::settled];
}
"#;

fn probed(walk: Walk) -> (Walked, Probe) {
    let program = common::load(ROUND, "round");
    let options = Options { workers: 1, progress: false, ..Options::default() };
    let found = Mutex::new(None);
    let each = |_: usize, _: spock_engine::Report, walked: Walked| {
        *found.lock().unwrap() = Some(walked);
    };
    let walks = [walk];
    let report =
        spock_engine::walks(&program, &options, &Walks { walks: &walks, each: &each, probe: true });
    assert_eq!(report.outcome, Outcome::Ok);
    let walked = found.into_inner().unwrap().expect("the walk");
    let probe = walked.probe.clone().expect("a probing walk has a probe");
    (walked, probe)
}

#[test]
fn a_probe_lists_the_instances_of_each_side() {
    let (_, probe) = probed(Walk { seed: 1, steps: 6, ..Walk::default() });
    let spec = probe.spec[0].as_ref().expect("the spec's instances");
    // One instance of the first condition, then one per hour of the second.
    let rows: Vec<_> =
        spec.iter().map(|i| (i.fairness, i.strong, i.binders.clone(), i.args.clone())).collect();
    let hour = |k| vec![Value::Int(k)];
    assert_eq!(
        rows,
        vec![
            (0, false, vec![], Ok(vec![])),
            (1, true, hour(0), Ok(hour(0))),
            (1, true, hour(1), Ok(hour(1))),
            (1, true, hour(2), Ok(hour(2))),
        ]
    );
    let helpers = probe.helpers.as_ref().expect("the model's instances");
    assert_eq!(helpers.len(), 1);
    assert!(!helpers[0].strong);
}

#[test]
fn a_probe_evaluates_each_state_of_the_walk() {
    let (walked, probe) = probed(Walk { seed: 1, steps: 6, ..Walk::default() });
    assert_eq!(probe.at.len(), walked.trace.len());
    for (state, at) in walked.trace.iter().zip(&probe.at) {
        let [Value::Int(n), Value::Bool(b)] = state.fields[..] else { panic!("the state") };
        // The image drops the bit.
        let (image, spec) = &at.refinements[0];
        let Ok(Value::Struct(_, image)) = image else { panic!("the image") };
        assert_eq!(image, &vec![Value::Int(n), Value::Bool(false)]);
        // `next` emits the tick, then the flip.
        let successors = at.successors.as_ref().expect("the successors");
        let fields: Vec<_> = successors.iter().map(|(_, fields)| fields.clone()).collect();
        let ticked = vec![Value::Int((n + 1) % 3), Value::Bool(b)];
        assert_eq!(fields, vec![ticked, vec![Value::Int(n), Value::Bool(!b)]]);
        // The spec's first condition: a step that moves the counter. The flip's images are
        // equal, so it isn't one; the view is the counter.
        assert_eq!(spec[0].enabled, Ok(true));
        assert_eq!(spec[0].taken, vec![Ok(true), Ok(false)]);
        assert_eq!(spec[0].view, Some(Ok(Value::Int(n))));
        // `to(k)` is enabled for the next hour alone, and the tick takes it.
        for k in 0..3 {
            let next = (n + 1) % 3 == k;
            assert_eq!(spec[1 + k as usize].enabled, Ok(next));
            assert_eq!(spec[1 + k as usize].taken, vec![Ok(next), Ok(false)]);
            assert_eq!(spec[1 + k as usize].view, None);
        }
        // The model's own: the flip, at the state itself.
        assert_eq!(at.helpers[0].enabled, Ok(true));
        assert_eq!(at.helpers[0].taken, vec![Ok(false), Ok(true)]);
    }
}

#[test]
fn a_walk_that_does_not_probe_has_no_probe() {
    let program = common::load(ROUND, "round");
    let options = Options { workers: 1, progress: false, ..Options::default() };
    let found = Mutex::new(None);
    let each = |_: usize, _: spock_engine::Report, walked: Walked| {
        *found.lock().unwrap() = Some(walked);
    };
    let walks = [Walk { seed: 1, steps: 6, ..Walk::default() }];
    spock_engine::walks(&program, &options, &Walks { walks: &walks, each: &each, probe: false });
    assert!(found.into_inner().unwrap().expect("the walk").probe.is_none());
}
