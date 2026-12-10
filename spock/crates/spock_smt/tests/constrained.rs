//! `prove` proves a model with constraints as the constrained system, under checked 64-bit
//! integers (F0017 M1c): the constraints hold of every pre-state, consecution is over the steps
//! into the model, a state the constraints exclude is still checked, and each `+`, `-`, `*`,
//! unary `-` and partial sum owes a bounds VC.

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;
use spock_smt::{Failure, ObligationKind, ProveOptions, ProveOutcome, ProveReport, prove};

fn load(source: &str, model: &str) -> Program {
    spock_types::load_all("constrained.spock", source, Some(model)).expect("valid spec")
}

fn proved(source: &str, model: &str) -> ProveReport {
    let program = load(source, model);
    prove(&program, &ProveOptions { no_cache: true, ..ProveOptions::default() })
}

fn failures(report: &ProveReport) -> &[Failure] {
    match &report.outcome {
        ProveOutcome::Failed { failures } => failures,
        _ => panic!("expected failures: {report:#?}"),
    }
}

fn labels(report: &ProveReport) -> Vec<&str> {
    failures(report).iter().map(|f| f.label.as_str()).collect()
}

/// What `spock check` answers of the same model.
fn engine(source: &str, model: &str) -> Outcome {
    let options =
        Options { workers: 1, progress: false, max_distinct: None, expected_distinct: None };
    check(&load(source, model), &options).outcome
}

const COUNTER: &str = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action init_far() -> State { any x in {0, 9} { State { x } } }
    action next(self) -> State { Self { x: self.x + 1 } }
    action jump(self) -> State { Self { x: self.x + 2 } }
    fn c(self) -> Bool { self.x <= 3 }
    fn c_err(self) -> Bool { 12 / (5 - self.x) > 0 }
    fn le3(self) -> Bool { self.x <= 3 }
    fn le4(self) -> Bool { self.x <= 4 }
    fn le9(self) -> Bool { self.x <= 9 }
    fn nonneg(self) -> Bool { self.x >= 0 }
    fn up(self, next: State) -> Bool { next.x == self.x + 1 }
    fn within(self, next: State) -> Bool { next.x <= 4 }
    fn lands(self, next: State) -> Bool { next.x <= 3 }
    fn short(self, next: State) -> Bool { next.x <= 2 }
    fn s_err(self, next: State) -> Bool { 12 / (5 - next.x) > 0 }
}
// Holds only under the constraint: x <= 3 in the model, 4 at the successor it excludes.
model cut { init = State::init; next = State::next; constraints = [State::c]; invariants = [State::le4]; deadlock = false; }
// The same without the constraint: the counter overflows, and le4 is not inductive.
model free { ..cut; constraints = []; }
// The excluded successor x = 4 violates le3, which `spock check` reports.
model tight { ..cut; invariants = [State::le3]; }
// An initial state the constraint excludes violates le4.
model far { ..cut; init = State::init_far; }
// Step properties hold of the step into the excluded successor too; `lands` fails of the jump
// from 2 into the excluded 4, which `spock check` takes.
model steps { ..cut; step_properties = [State::up, State::within]; }
model jumps { ..steps; next = State::jump; invariants = [State::nonneg]; step_properties = [State::lands]; }
// The constraint c_err errs on the successor x = 5 of x = 4. After le4, which is false there
// and ends the evaluation, it is not evaluated.
model errs { init = State::init; next = State::next; constraints = [State::c_err, State::le4]; invariants = [State::nonneg]; deadlock = false; }
model errs_not { ..errs; constraints = [State::le4, State::c_err]; }
// A step constraint is evaluated where the state constraints hold of the successor: s_err errs
// on the step to x = 5, which le4 excludes.
model step_errs { init = State::init; next = State::next; step_constraints = [State::s_err]; constraints = [State::le9]; invariants = [State::nonneg]; deadlock = false; }
model step_errs_not { ..step_errs; constraints = [State::le4]; }
// A step constraint prunes the steps consecution is over.
model stepped { init = State::init; next = State::next; step_constraints = [State::short]; invariants = [State::nonneg]; inductive = [State::nonneg, State::le3]; deadlock = false; }
"#;

#[test]
fn an_invariant_that_holds_only_under_the_constraint_is_proved() {
    let report = proved(COUNTER, "cut");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(engine(COUNTER, "cut"), Outcome::Ok);

    // Without the constraint neither the invariant nor the increment's bounds VC holds.
    let report = proved(COUNTER, "free");
    assert_eq!(labels(&report), ["State::next preserves State::le4"]);
}

#[test]
fn a_state_the_constraints_exclude_is_still_checked() {
    let report = proved(COUNTER, "tight");
    let [failure] = failures(&report) else { panic!("{report:#?}") };
    assert_eq!(
        failure.label,
        "State::next establishes State::le3 at a successor the constraints exclude"
    );
    assert_eq!(failure.kind, ObligationKind::StepInductive);
    assert!(matches!(engine(COUNTER, "tight"), Outcome::InvariantViolated { .. }));

    let report = proved(COUNTER, "far");
    let [failure] = failures(&report) else { panic!("{report:#?}") };
    assert_eq!(
        failure.label,
        "State::init_far#1 establishes State::le4 at an initial state the constraints exclude"
    );
    assert_eq!(failure.kind, ObligationKind::InitInductive);
    assert!(matches!(engine(COUNTER, "far"), Outcome::InvariantViolated { .. }));
}

#[test]
fn a_step_property_is_owed_of_the_step_into_an_excluded_state() {
    let report = proved(COUNTER, "steps");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(engine(COUNTER, "steps"), Outcome::Ok);

    let report = proved(COUNTER, "jumps");
    assert_eq!(
        labels(&report),
        ["State::jump satisfies State::lands at a successor the constraints exclude"]
    );
    assert!(matches!(engine(COUNTER, "jumps"), Outcome::PropertyViolated { .. }));
}

#[test]
fn the_constraints_evaluate_in_order_on_every_successor() {
    let report = proved(COUNTER, "errs");
    let [failure] = failures(&report) else { panic!("{report:#?}") };
    assert_eq!(
        failure.label,
        "State::next / State::c_err evaluation well-defined: division by zero"
    );
    assert_eq!(failure.kind, ObligationKind::WellDefined);
    assert!(matches!(engine(COUNTER, "errs"), Outcome::Error { .. }));
    // The first constraint that is false ends the evaluation.
    let report = proved(COUNTER, "errs_not");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(engine(COUNTER, "errs_not"), Outcome::Ok);

    let report = proved(COUNTER, "step_errs");
    assert_eq!(
        labels(&report),
        ["State::next / State::s_err evaluation well-defined: division by zero"]
    );
    assert!(matches!(engine(COUNTER, "step_errs"), Outcome::Error { .. }));
    let report = proved(COUNTER, "step_errs_not");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(engine(COUNTER, "step_errs_not"), Outcome::Ok);
}

#[test]
fn a_step_constraint_prunes_the_steps_of_consecution() {
    let report = proved(COUNTER, "stepped");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(engine(COUNTER, "stepped"), Outcome::Ok);
}

const ARITHMETIC: &str = r#"
type Node = 0..3;
struct State { a: Int, m: Map<Node, Int> }
impl State {
    action init() -> State { State { a: 0, m: { n -> 0 for n: Node } } }
    action stay(self) -> State { self }
    action negate(self) -> State { Self { ..self, a: -self.a } }
    action double(self) -> State { Self { ..self, a: self.a * 2 } }
    action lower(self) -> State { Self { ..self, a: self.a - 1 } }
    action guarded(self) -> State { require self.a < 5; Self { ..self, a: self.a + 1 } }
    fn total(self) -> Bool { (sum n: Node { self.m[n] }) >= 0 || true }
    fn offset(self) -> Bool { self.a + 9223372036854775807 > 0 || true }
    fn bounded(self) -> Bool { -10 <= self.a && self.a <= 10 }
    fn entries(self) -> Bool { all n: Node { 0 <= self.m[n] && self.m[n] <= 10 } }
    fn top(self) -> Bool { true }
}
model negate { init = State::init; next = State::negate; invariants = [State::top]; deadlock = false; }
model double { ..negate; next = State::double; }
model lower { ..negate; next = State::lower; }
model guarded { ..negate; next = State::guarded; }
model negate_c { ..negate; constraints = [State::bounded]; }
model double_c { ..double; constraints = [State::bounded]; }
model lower_c { ..lower; constraints = [State::bounded]; }
// Arithmetic of an invariant: owed at the states of the model, and at the successors.
model sums { init = State::init; next = State::stay; invariants = [State::total]; inductive = [State::top]; deadlock = false; }
model sums_c { ..sums; constraints = [State::entries]; }
model offset { init = State::init; next = State::stay; invariants = [State::offset]; inductive = [State::top]; constraints = [State::bounded]; deadlock = false; }
"#;

#[test]
fn each_arithmetic_operator_of_a_step_owes_a_bounds_vc() {
    for model in ["negate", "double", "lower"] {
        let report = proved(ARITHMETIC, model);
        assert_eq!(
            labels(&report),
            [format!("State::{model} evaluation well-defined: integer overflow")],
            "{model}"
        );
        assert!(failures(&report).iter().all(|f| f.kind == ObligationKind::WellDefined));
        let report = proved(ARITHMETIC, &format!("{model}_c"));
        assert_eq!(report.outcome, ProveOutcome::Proved, "{model}_c: {report:#?}");
    }
}

#[test]
fn a_bounds_vc_assumes_that_its_operands_are_64_bit() {
    // `a + 1` under `a < 5` cannot overflow: no lower bound on `a` is owed, since no state of
    // the engine holds an integer below `i64::MIN`.
    let report = proved(ARITHMETIC, "guarded");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
}

#[test]
fn the_arithmetic_of_an_invariant_owes_bounds_vcs_where_it_is_evaluated() {
    // Two partial sums of three entries.
    let report = proved(ARITHMETIC, "sums");
    assert_eq!(
        labels(&report),
        ["State::total evaluation well-defined: integer overflow"; 2],
        "{report:#?}"
    );
    let report = proved(ARITHMETIC, "sums_c");
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    // In the model `a + i64::MAX` overflows from a = 1, though a is at most 10.
    let report = proved(ARITHMETIC, "offset");
    assert_eq!(labels(&report), ["State::offset evaluation well-defined: integer overflow"]);
}
