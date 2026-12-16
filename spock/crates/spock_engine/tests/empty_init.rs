//! An explicit check needs an initial state inside the search constraints (F0018).
mod common;

use spock_engine::{
    Backend, ErrorKind, Options, Outcome, Report, Seed, check_on, cover_actions, seed,
};

const SPEC: &str = r#"
    struct State { x: Int }
    impl State {
        action init() -> State { any x in 0..=3 { State { x } } }
        action empty() -> State { require false; State { x: 0 } }
        action broken() -> State { State { x: 1 / 0 } }
        action next(self) -> State { require self.x < 4; State { x: self.x + 1 } }
        fn outside(self) -> Bool { self.x > 3 }
        fn done() -> Temporal { eventually(fn(s: State) { s.x == 4 }) }
    }
    fn yes() -> Bool { true }
    fn no() -> Bool { false }
    model base { init = State::init; next = State::next; deadlock = false; }
    model empty { ..base; init = State::empty; assumptions = [yes]; }
    model excluded { ..base; constraints = [State::outside]; }
    model empty_live { ..empty; properties = [State::done]; }
    model excluded_live { ..excluded; properties = [State::done]; }
    model violated { ..excluded; invariants = [State::outside]; }
    model broken { ..base; init = State::broken; }
    model contradiction { ..empty; assumptions = [yes, no]; }
    model only { assumptions = [yes]; }
"#;

fn assert_empty(report: Report, generated: u64, unchecked: &[&str]) {
    assert!(
        matches!(&report.outcome, Outcome::Error { kind: ErrorKind::EmptyInit, message, trace, .. }
            if message.contains("no initial state") && trace.is_empty()),
        "{report:?}"
    );
    assert_eq!((report.distinct, report.generated, report.depth), (0, generated, 0));
    assert_eq!(report.unchecked, unchecked);
}

#[test]
fn safety_and_liveness_need_an_admissible_initial_state() {
    for (model, generated) in
        [("empty", 0), ("excluded", 4), ("empty_live", 0), ("excluded_live", 4)]
    {
        let program = common::load(SPEC, model);
        let unchecked: &[&str] = if model.ends_with("_live") { &["State::done"] } else { &[] };
        for workers in [1, 4] {
            let options = Options { workers, ..Options::default() };
            for backend in [Backend::Vm, Backend::MachineCode] {
                assert_empty(check_on(&program, &options, backend), generated, unchecked);
            }
        }
    }
}

#[test]
fn gpu_seeding_and_coverage_cannot_finish_empty_checks_successfully() {
    let options = Options::default();
    for (model, generated) in [("empty", 0), ("excluded", 4)] {
        let program = common::load(SPEC, model);
        let Seed::Done(report) = seed(&program, &options) else { panic!("seeded empty init") };
        assert_empty(report, generated, &[]);
        let (report, coverage) = cover_actions(&program, &options);
        assert_empty(report, generated, &[]);
        assert!(coverage.is_none());
    }
}

#[test]
fn earlier_failures_and_checks_without_behavior_keep_their_outcomes() {
    let check = |model| spock_engine::check(&common::load(SPEC, model), &Options::default());
    assert!(
        matches!(check("contradiction").outcome, Outcome::AssumptionViolated { name } if name == "no")
    );
    assert!(
        matches!(check("broken").outcome, Outcome::Error { message, .. } if message.contains("division by zero"))
    );
    assert!(
        matches!(check("violated").outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 1)
    );
    for (model, counts) in [("only", (0, 0, 0)), ("base", (5, 8, 2))] {
        let report = check(model);
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!((report.distinct, report.generated, report.depth), counts);
    }
}

#[test]
fn renaming_synthetic_actions_preserves_assumptions_only() {
    let options = Options::default();
    let mut only = common::load(SPEC, "only");
    only.actions[only.model.init.index()].name = "renamed".into();
    assert_eq!(spock_engine::check(&only, &options).outcome, Outcome::Ok);
}

#[test]
fn forging_synthetic_actions_cannot_hide_empty_initialization() {
    let options = Options::default();
    let mut forged = common::load(SPEC, "empty");
    for (id, name) in [(forged.model.init, "init"), (forged.model.next, "next")] {
        forged.actions[id.index()].name = format!("{name} (no states)");
        forged.actions[id.index()].body = spock_ir::Step::Stop;
    }
    assert_empty(spock_engine::check(&forged, &options), 0, &[]);
}

#[test]
fn certification_needs_a_root_but_empty_replay_does_not() {
    let source = format!(
        "{SPEC} {}",
        r#"
        spec target { init = State::init; next = State::next; }
        impl State { fn identity(self) -> State { self } }
        model certify_empty { ..empty; refines = [target via State::identity]; }
    "#
    );
    let options = Options::default();
    let request = spock_engine::cert::Request::new(0);
    let program = common::load(&source, "certify_empty");
    assert_empty(spock_engine::certify(&program, &options, &request), 0, &[]);
    assert!(request.found.lock().unwrap().is_none());

    let replay = spock_engine::walk::Replay {
        expect: &[],
        matches: &|_, _, _| unreachable!(),
        found: Default::default(),
    };
    let report = spock_engine::replay(&common::load(SPEC, "empty"), &options, &replay);
    assert_eq!(report.outcome, Outcome::Ok);
    assert!(replay.found.lock().unwrap().is_none());
}
