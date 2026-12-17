//! NV0 (F0017). Init must have a state inside the constrained model for each
//! admitted valuation, before induction or ranking obligations are considered.

use spock_smt::{ObligationKind, ProveOptions, ProveOutcome, ProveReport, prove};

fn run(source: &str, model: &str) -> ProveReport {
    let program = spock_types::load_abstract("init.spock", source, Some(model)).unwrap();
    prove(&program, &ProveOptions { no_cache: true, ..Default::default() })
}

fn empty(report: &ProveReport) -> &str {
    assert_eq!(report.outcome.exit_code(), 10, "{report:#?}");
    let ProveOutcome::Failed { failures } = &report.outcome else { panic!("{report:#?}") };
    let [failure] = failures.as_slice() else { panic!("{report:#?}") };
    assert_eq!(failure.kind, ObligationKind::InitNonEmpty);
    assert!(failure.cti.pre.is_none() && failure.cti.post.is_none());
    &failure.label
}

const SOME: &str = include_str!("../../spock/tests/fixtures/init_nonempty/nv_some.spock");

#[test]
fn every_admitted_constant_needs_a_witness() {
    let report = run(SOME, "live");
    let label = empty(&report);
    assert!(
        ["0", "1", "2"].iter().any(|n| label == format!("no initial state when N = {n}")),
        "{label}"
    );
}

#[test]
fn contradictory_assumptions_take_precedence() {
    let source = SOME.replace("N <= 4611686018427387904", "N < 0");
    let report = run(&source, "live");
    let ProveOutcome::Failed { failures } = report.outcome else { panic!("{report:#?}") };
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].kind, ObligationKind::Vacuity);
}

const CHOICE: &str = r#"
const FLAG: Bool;
struct State { x: Bool }
impl State {
    action init() -> State { any x: Bool { State { x } } }
    action mixed() -> State { any { State { x: false }, State::init() } }
    action stay(self) -> State { self }
    fn agrees(self) -> Bool { self.x == FLAG }
    fn both(self) -> Bool { self.x && self.x == FLAG }
    fn ok(self) -> Bool { true }
}
model good {
    init = State::init; next = State::stay;
    constraints = [State::agrees]; invariants = [State::ok]; deadlock = false;
}
model bad { ..good; constraints = [State::both]; }
model mixed { ..good; init = State::mixed; }
model bound { ..bad; const FLAG = false; }
"#;

#[test]
fn a_choice_that_only_works_for_true_is_insufficient() {
    assert_eq!(empty(&run(CHOICE, "bad")), "no initial state when FLAG = false");
}

#[test]
fn a_bound_model_still_needs_a_constrained_initial_state() {
    assert_eq!(empty(&run(CHOICE, "bound")), "no initial state");
}

#[test]
fn witnesses_may_depend_on_the_constant_even_with_a_fixed_branch() {
    for model in ["good", "mixed"] {
        assert_eq!(run(CHOICE, model).outcome, ProveOutcome::Proved, "{model}");
    }
}

#[test]
fn projection_cannot_erase_an_invalid_initial_field() {
    let source = r#"
struct State { on: Bool, unused: 0..=2 }
impl State {
    action init() -> State { State { on: true, unused: 3 } }
    action stay(self) -> State { self }
    fn ok(self) -> Bool { self.on }
}
model live { init = State::init; next = State::stay; invariants = [State::ok]; deadlock = false; }
"#;
    let report = run(source, "live");
    assert_eq!(report.outcome.exit_code(), 10);
    let ProveOutcome::Failed { failures } = &report.outcome else { panic!("{report:#?}") };
    assert_eq!(
        failures.iter().map(|f| f.kind).collect::<Vec<_>>(),
        [ObligationKind::InitNonEmpty, ObligationKind::InitType],
        "{report:#?}"
    );
}

#[test]
fn ordinary_models_still_prove() {
    for (file, model) in
        [("tcommit", "three_rms"), ("simple_allocator", "three_clients"), ("hour_clock", "hc")]
    {
        let path = format!("{}/../../specs/{file}.spock", env!("CARGO_MANIFEST_DIR"));
        let source = std::fs::read_to_string(&path).unwrap();
        let program = spock_types::load_abstract(&path, &source, Some(model)).unwrap();
        assert_eq!(
            prove(&program, &ProveOptions::default()).outcome,
            ProveOutcome::Proved,
            "{file}"
        );
    }
}

#[test]
fn nonlinear_init_timeout_is_not_evidence_of_emptiness() {
    // A positive solution to Fermat's equation is beyond a 1 ms query.
    let source = r#"
struct State { ok: Bool }
impl State {
    action init() -> State {
        any x in 1..=1000000 {
            any y in 1..=1000000 {
                any z in 1..=1000000 {
                    require x*x*x + y*y*y == z*z*z;
                    State { ok: true }
                }
            }
        }
    }
    action stay(self) -> State { self }
    fn ok(self) -> Bool { self.ok }
}
model hard { init = State::init; next = State::stay; invariants = [State::ok]; deadlock = false; }
"#;
    let program = spock_types::load_all("hard.spock", source, None).unwrap();
    let options = ProveOptions {
        timeout: std::time::Duration::from_millis(1),
        no_cache: true,
        ..Default::default()
    };
    let report = prove(&program, &options);
    assert_eq!(report.outcome.exit_code(), 15, "{report:#?}");
    let ProveOutcome::Unknown { unknowns } = report.outcome else { panic!("{report:#?}") };
    assert_eq!(unknowns.len(), 1);
    assert_eq!(unknowns[0].label, "nonvacuity");
}

fn proves_lift(source: &str, model: &str) {
    let program = spock_types::load_abstract("lift.spock", source, Some(model)).unwrap();
    let options = ProveOptions {
        timeout: std::time::Duration::from_secs(5),
        no_cache: true,
        ..Default::default()
    };
    let report = prove(&program, &options);
    assert_eq!(report.outcome, ProveOutcome::Proved, "{model}: {report:#?}");
    assert!(report.proved > 0);
}

// PR 151's L0 lifts at c9e0b0d, one unbound integer per model.
#[test]
fn lifted_token_ring_can_choose_a_map_on_a_symbolic_domain() {
    proves_lift(include_str!("fixtures/token_ring__six__N.spock"), "six");
}

#[test]
fn lifted_bakery_can_choose_dependent_maps_satisfying_its_guard() {
    proves_lift(include_str!("fixtures/bakery__two_procs__N.spock"), "two_procs");
}

#[test]
fn lifted_fifo_can_choose_channels_from_a_local_comprehension() {
    proves_lift(include_str!("fixtures/fifo__three_messages__Q_LEN.spock"), "three_messages");
}

#[test]
fn init_can_require_a_nonconstant_map_and_still_exclude_a_valuation() {
    let source = r#"
const FLAG: Bool;
struct State { x: Bool }
impl State {
    action init() -> State {
        any m in maps({false, true}, {false, true}) {
            require m[false] != m[true];
            State { x: true }
        }
    }
    action stay(self) -> State { self }
    fn ok(self) -> Bool { self.x }
    fn enabled(self) -> Bool { FLAG }
}
model good { init = State::init; next = State::stay; invariants = [State::ok]; deadlock = false; }
model bad { ..good; constraints = [State::enabled]; }
"#;
    assert_eq!(run(source, "good").outcome, ProveOutcome::Proved);
    assert_eq!(empty(&run(source, "bad")), "no initial state when FLAG = false");
}
