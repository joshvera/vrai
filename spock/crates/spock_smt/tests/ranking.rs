//! `prove` proves the obligations of a model's `rankings` (F0017 §7, ML-S): VCs 0 to 3 of a
//! lexicographic ranking for a fairness condition of a refined spec or for a `leads_to`, on
//! the constrained system; the bounds of their arithmetic (VC 4); that each fairness condition
//! of the model is a sub-action of `next` (VC 5), by a syntactic rule or by the solver; and it
//! reports whether enabledness agrees with the engine's (VC 6).

use spock_ir::Program;
use spock_smt::{Agree, ObligationKind, ProveOptions, ProveOutcome, ProveReport, prove};

fn load(source: &str, model: &str) -> Program {
    spock_types::load_all("ranking.spock", source, Some(model)).expect("valid spec")
}

fn proved(source: &str, model: &str) -> ProveReport {
    let program = load(source, model);
    prove(&program, &ProveOptions { no_cache: true, ..ProveOptions::default() })
}

fn labels(report: &ProveReport) -> Vec<&str> {
    match &report.outcome {
        ProveOutcome::Failed { failures } => failures.iter().map(|f| f.label.as_str()).collect(),
        _ => panic!("expected failures: {report:#?}"),
    }
}

/// The failures of `model`, which certifies nothing.
fn failed(source: &str, model: &str) -> Vec<String> {
    let report = proved(source, model);
    let liveness = report.liveness.as_ref().expect("a model with rankings");
    assert!(liveness.certified.is_empty(), "{liveness:#?}");
    labels(&report).into_iter().map(str::to_owned).collect()
}

fn certified(report: &ProveReport) -> Vec<&str> {
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    let liveness = report.liveness.as_ref().expect("a model with rankings");
    liveness.certified.iter().map(String::as_str).collect()
}

fn sub_actions(report: &ProveReport) -> Vec<(&str, &str)> {
    let liveness = report.liveness.as_ref().expect("a model with rankings");
    liveness.sub_actions.iter().map(|s| (s.fairness.as_str(), s.by.as_str())).collect()
}

/// A refinement of a spec with a strong fairness condition. `tick` counts n down, `toggle` (at
/// n = 0) flips b, `finish` needs b, and `halt` (b false) stops for good.
const STRONG: &str = r#"
struct Abs { b: Bool, done: Bool }
impl Abs {
    action init() -> Abs { Abs { b: false, done: false } }
    action toggle(self) -> Abs { require !self.done; Self { ..self, b: !self.b } }
    action fin(self) -> Abs { require self.b && !self.done; Self { ..self, done: true } }
    action next(self) -> Abs { any { self.toggle(), self.fin() } }
}
spec abs { init = Abs::init; next = Abs::next; fairness = [strongly_fair(Abs::fin)]; }

struct State { b: Bool, done: Bool, n: Int, off: Bool }
impl State {
    action init() -> State { State { b: false, done: false, n: 0, off: false } }
    action tick(self) -> State { require !self.done && !self.off && self.n > 0; Self { ..self, n: self.n - 1 } }
    action toggle(self) -> State { require !self.done && !self.off && self.n == 0; Self { ..self, b: !self.b, n: 2 } }
    action finish(self) -> State { require self.b && !self.done && !self.off; Self { ..self, done: true } }
    action halt(self) -> State { require !self.b && !self.done && !self.off; Self { ..self, off: true } }
    action halt_any(self) -> State { require !self.done && !self.off; Self { ..self, off: true } }
    action next(self) -> State { any { self.tick(), self.toggle(), self.finish(), self.halt() } }
    action next_any(self) -> State { any { self.tick(), self.toggle(), self.finish(), self.halt_any() } }
    fn as_abs(self) -> Abs { Abs { b: self.b, done: self.done } }
    fn inv(self) -> Bool { (self.off ==> !self.b) && self.n >= 0 && self.n <= 2 }
    fn range(self) -> Bool { self.n >= 0 && self.n <= 2 }
    fn dead(self) -> Bool { self.done || self.off }
    fn set(self) -> Bool { self.b }
    fn ticking(self) -> Bool { self.n > 0 }
    fn at_zero(self) -> Bool { self.n == 0 }
    fn left(self) -> Int { self.n }
    fn below(self) -> Int { self.n - 2 }
}
model live {
    init = State::init; next = State::next; deadlock = false;
    fairness = [weakly_fair(State::tick), weakly_fair(State::toggle), strongly_fair(State::finish)];
    invariants = [State::inv];
    refines = [abs via State::as_abs];
    rankings = [ranking(abs,
        when(State::dead, [(0, none)]),
        when(State::set, [(1, State::finish)]),
        when(State::ticking, [(1, State::finish), (State::left, State::tick)]),
        [(1, State::finish), (State::left, State::toggle)])];
}
// `halt` also where b holds: a state of the `none` case enables `fin`.
model halt_any { ..live; next = State::next_any; invariants = [State::range]; }
// The inner rank is constant: a `tick` step leaves its level as it was.
model no_rank { ..live;
    rankings = [ranking(abs,
        when(State::dead, [(0, none)]),
        when(State::set, [(1, State::finish)]),
        when(State::ticking, [(1, State::finish), (0, State::tick)]),
        [(1, State::finish), (0, State::toggle)])];
}
// The two-level list also where b holds: `finish`, before the last level, is enabled there.
model outer_enabled { ..live;
    rankings = [ranking(abs,
        when(State::dead, [(0, none)]),
        when(State::ticking, [(1, State::finish), (State::left, State::tick)]),
        [(1, State::finish), (State::left, State::toggle)])];
}
// A rank that is negative at n = 1.
model negative { ..live;
    rankings = [ranking(abs,
        when(State::dead, [(0, none)]),
        when(State::set, [(1, State::finish)]),
        when(State::ticking, [(1, State::finish), (State::below, State::tick)]),
        [(1, State::finish), (0, State::toggle)])];
}
// No case for a live state with b false and n = 0.
model no_case { ..live;
    rankings = [ranking(abs,
        when(State::dead, [(0, none)]),
        when(State::set, [(1, State::finish)]),
        when(State::ticking, [(1, State::finish), (State::left, State::tick)]))];
}
// `finish` weakly fair, before a list's last level.
model weak_finish { ..live;
    fairness = [weakly_fair(State::tick), weakly_fair(State::toggle), weakly_fair(State::finish)];
}
"#;

#[test]
fn a_ranking_certifies_a_strong_fairness_condition_of_the_refined_spec() {
    let report = proved(STRONG, "live");
    assert_eq!(certified(&report), ["refines abs via State::as_abs: fairness"]);
    let liveness = report.liveness.as_ref().unwrap();
    assert_eq!(liveness.agree, Agree::Yes);
    assert!(sub_actions(&report).iter().all(|(_, by)| *by == "rule A"), "{liveness:#?}");
}

#[test]
fn each_obligation_of_a_ranking_fails_on_its_mutant() {
    for (model, vc) in [
        ("halt_any", "(VC 2, node rule), case 1, position 1: the property waits in no state"),
        (
            "no_rank",
            "State::tick satisfies ranking of refines abs via State::as_abs: fairness (VC 3, edge rule), case 3",
        ),
        ("outer_enabled", "(VC 2, node rule), case 3, position 1: State::finish is not enabled"),
        ("negative", "(VC 1, rank is natural), case 3, position 2: State::below >= 0"),
        ("no_case", "(VC 0, shape), some case applies"),
    ] {
        let labels = failed(STRONG, model);
        assert!(labels.iter().any(|label| label.contains(vc)), "{model}: {labels:#?}");
    }
}

#[test]
fn a_level_before_the_last_names_a_strongly_fair_helper() {
    let errors = spock_types::load_all("ranking.spock", STRONG, Some("weak_finish")).unwrap_err();
    let text = format!("{errors:?}");
    assert!(text.contains("State::finish is weakly fair"), "{text}");
}

/// `inc` steps from 0 to 5. Under `x <= 0` its only step from 0 leaves the model.
const COUNTER: &str = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { require self.x < 5; Self { x: self.x + 1 } }
    action inc_copy(self) -> State { require self.x < 5; Self { x: self.x + 1 } }
    action inc_even(self) -> State { require self.x % 2 == 0; self.inc() }
    action dec(self) -> State { require self.x > 0; Self { x: self.x - 1 } }
    action next(self) -> State { self.inc() }
    fn c(self) -> Bool { self.x <= 0 }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 5 }
    fn started(self) -> Bool { self.x >= 1 }
    fn done(self) -> Bool { self.x == 5 }
    fn left(self) -> Int { 5 - self.x }
    fn live() -> Temporal { eventually(State::done) }
    fn finishes() -> Temporal { leads_to(State::started, State::done) }
}
model free {
    init = State::init; next = State::next; deadlock = false;
    fairness = [weakly_fair(State::inc)];
    invariants = [State::bounded];
    properties = [State::live, State::finishes];
    rankings = [
        ranking(State::live, [(State::left, State::inc)]),
        ranking(State::finishes, [(State::left, State::inc)]),
    ];
}
model cut { ..free; constraints = [State::c]; }
// A fairness condition that restricts a call of `next`'s: rule B.
model restricted { ..free; fairness = [weakly_fair(State::inc), weakly_fair(State::inc_even)]; }
// A copy of `inc`, which `next` does not call: no rule applies, and the solver proves it.
model copied { ..free; fairness = [weakly_fair(State::inc), weakly_fair(State::inc_copy)]; }
// A fair action that is no step of `next`: no behavior need be fair.
model phantom { ..free; fairness = [weakly_fair(State::inc), weakly_fair(State::dec)]; }
"#;

#[test]
fn a_ranking_certifies_eventually_and_leads_to() {
    let report = proved(COUNTER, "free");
    assert_eq!(certified(&report), ["State::live", "State::finishes"]);
    assert_eq!(sub_actions(&report), [("weakly_fair(State::inc)", "rule A")]);
}

#[test]
fn enabled_means_a_step_into_the_constrained_model() {
    let report = proved(COUNTER, "cut");
    let labels = labels(&report);
    assert!(!labels.is_empty());
    assert!(labels.iter().all(|l| l.contains("State::inc is enabled")), "{labels:#?}");
    let liveness = report.liveness.as_ref().unwrap();
    assert!(liveness.certified.is_empty());
    assert_eq!(liveness.agree, Agree::No);
}

#[test]
fn the_sub_action_obligation_is_decided_by_rule_or_by_the_solver() {
    let restricted = proved(COUNTER, "restricted");
    assert_eq!(certified(&restricted).len(), 2);
    assert_eq!(sub_actions(&restricted)[1], ("weakly_fair(State::inc_even)", "rule B"));
    let copied = proved(COUNTER, "copied");
    assert_eq!(certified(&copied).len(), 2);
    assert_eq!(sub_actions(&copied)[1], ("weakly_fair(State::inc_copy)", "the solver"));
    let labels = failed(COUNTER, "phantom");
    assert_eq!(labels, ["inductive implies weakly_fair(State::dec) is a sub-action of next"]);
}

/// Fairness of each process's step, and a fair action whose own arithmetic can overflow.
const PROCS: &str = r#"
type Proc = 0..3;
struct State { at: Map<Proc, Int>, big: Int }
impl State {
    action init() -> State { State { at: { p -> 0 for p: Proc }, big: 0 } }
    action step(self, p: Proc) -> State { require self.at[p] < 2; Self { ..self, at: self.at.update(p, self.at[p] + 1) } }
    action other(self, p: Proc) -> State { require self.at[p] < 2; Self { ..self, at: self.at.update(p, self.at[p] + 1) } }
    action far(self) -> State { require self.big + 9223372036854775807 > 0 && self.at[0] < 2; self.step(0) }
    action next(self) -> State { any p: Proc { self.step(p) } }
    fn bounded(self) -> Bool { all p: Proc { self.at[p] >= 0 && self.at[p] <= 2 } }
    fn done(self) -> Bool { self.at[0] == 2 }
    fn left(self) -> Int { 2 - self.at[0] }
    fn live() -> Temporal { eventually(State::done) }
}
model procs {
    init = State::init; next = State::next; deadlock = false;
    fairness = [all p: Proc { weakly_fair(fn(s: State) { s.step(p) }) }, weakly_fair(State::far)];
    invariants = [State::bounded];
    properties = [State::live];
    rankings = [ranking(State::live, [(State::left, State::far)])];
}
model others { ..procs; fairness = [all p: Proc { weakly_fair(fn(s: State) { s.other(p) }) }, weakly_fair(State::far)]; }
"#;

#[test]
fn a_fairness_over_binders_owes_the_sub_action_obligation_for_each() {
    for (model, by) in [("procs", "rule A"), ("others", "the solver")] {
        let report = proved(PROCS, model);
        // `far` reads `big + i64::MAX`, which no invariant bounds: VC 4, inside `enabled`.
        let ProveOutcome::Failed { failures } = &report.outcome else {
            panic!("{model}: {report:#?}");
        };
        assert!(
            failures.iter().any(|f| f.kind == ObligationKind::WellDefined
                && f.label.contains("ranking of State::live")
                && f.label.contains("integer overflow")),
            "{model}: {failures:#?}"
        );
        assert_eq!(sub_actions(&report)[0].1, by, "{model}");
        assert_eq!(sub_actions(&report)[1].1, "rule B", "{model}");
    }
}
