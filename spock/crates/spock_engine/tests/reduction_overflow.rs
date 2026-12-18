//! #319. A write-only field is still observable when evaluating its value fails.
//! Exercise source lowering and search together, with one reduction at a time.

mod common;

use spock_engine::{Backend, ErrorKind, Options, Outcome, check_on};

fn model(value: &str) -> spock_ir::Program {
    model_with("", "self.live", value)
}

fn model_with(items: &str, invariant: &str, value: &str) -> spock_ir::Program {
    let next = format!("any {{ self, State {{ live: self.live, spare: {value} }} }}");
    model_of("live: Bool, spare: Int", "live: true, spare: 0", items, invariant, &next)
}

/// A model whose `State` has `fields`, starts at `start`, and steps by `next`.
fn model_of(
    fields: &str,
    start: &str,
    items: &str,
    invariant: &str,
    next: &str,
) -> spock_ir::Program {
    let source = format!(
        "struct State {{ {fields} }}
         {items}
         impl State {{
             action init() -> State {{ State {{ {start} }} }}
             action next(self) -> State {{ {next} }}
             fn holds(self) -> Bool {{ {invariant} }}
         }}
         model m {{ init = State::init; next = State::next; invariants = [State::holds]; }}"
    );
    common::load(&source, "m")
}

/// A model whose `n` is checked and whose `spare` takes `value` in one arm.
fn ranged(items: &str, value: &str) -> spock_ir::Program {
    let next = format!("any {{ self, State {{ n: self.n, spare: {value} }} }}");
    model_of("n: 0..=1, spare: Int", "n: 0, spare: 0", items, "self.n == 0", &next)
}

fn exact() -> Options {
    Options { workers: 1, ..Options::exact() }
}

fn coi() -> Options {
    Options { coi: true, ..exact() }
}

fn por() -> Options {
    Options { por: true, ..exact() }
}

fn keeps_overflow(value: &str, reduced: Options, backend: Backend) {
    keeps_overflow_in(&model(value), value, reduced, backend);
}

fn keeps_overflow_in(program: &spock_ir::Program, value: &str, reduced: Options, backend: Backend) {
    for options in [exact(), reduced] {
        let outcome = check_on(program, &options, backend).outcome;
        assert!(
            matches!(&outcome, Outcome::Error { kind: ErrorKind::Undefined, message, .. }
                if message.contains("integer overflow")),
            "{value} on {backend:?} with COI={} POR={} gave {outcome:?}",
            options.coi,
            options.por,
        );
    }
}

#[test]
fn coi_projects_a_harmless_write() {
    let program = model("1");
    let full = check_on(&program, &exact(), Backend::Vm);
    let projected = check_on(&program, &coi(), Backend::Vm);
    assert_eq!(full.outcome, Outcome::Ok);
    assert_eq!(projected.outcome, Outcome::Ok);
    assert_eq!((full.distinct, projected.distinct), (2, 1));
}

#[test]
fn coi_keeps_explicit_addition_overflow() {
    keeps_overflow("9223372036854775807 + 1", coi(), Backend::Vm);
}

// F0012. Each summand fits. The checked addition is implicit in the fold.
const SUM: &str = "sum n in [9223372036854775807, 1] { n }";

#[test]
fn coi_keeps_sum_overflow_in_the_vm() {
    keeps_overflow(SUM, coi(), Backend::Vm);
}

#[test]
fn coi_keeps_sum_overflow_in_machine_code() {
    keeps_overflow(SUM, coi(), Backend::MachineCode);
}

#[test]
fn por_keeps_sum_overflow() {
    keeps_overflow(SUM, por(), Backend::Vm);
}

// RFD0001. The negative literal fits. Only the subtraction is undefined.
const SUB: &str = "-9223372036854775808 - 1";

#[test]
fn coi_handles_the_minimum_integer() {
    keeps_overflow(SUB, coi(), Backend::Vm);
}

#[test]
fn por_handles_the_minimum_integer() {
    keeps_overflow(SUB, por(), Backend::Vm);
}

// RFD0001 permits a call with an out-of-range argument, so a declared range proves nothing.
const BUMP: &str = "fn bump(x: 0..=1) -> Int { x + 1 }";

#[test]
fn coi_does_not_trust_a_range_parameter() {
    let value = "bump(9223372036854775807)";
    keeps_overflow_in(&model_with(BUMP, "self.live", value), value, coi(), Backend::Vm);
}

#[test]
fn por_does_not_trust_a_range_parameter() {
    let value = "bump(9223372036854775807)";
    keeps_overflow_in(&model_with(BUMP, "self.live", value), value, por(), Backend::Vm);
}

// A helper without a state parameter still builds a State whose dead field would be projected.
const PROBE: &str = "fn probe() -> Bool {
        let s = State { live: true, spare: sum n in [9223372036854775807, 1] { n } };
        s.live
    }";

#[test]
fn coi_keeps_overflow_in_a_helper_that_builds_state() {
    let program = model_with(PROBE, "self.live && probe()", "0");
    keeps_overflow_in(&program, "probe()", coi(), Backend::Vm);
}

// Only a state the search reached was checked against its types. A temporary was not, so a
// field of it proves nothing about its range.
const TEMPORARY: &str = "(State { n: 9223372036854775807, spare: 0 }).n + 1";

#[test]
fn coi_does_not_trust_a_temporary_state() {
    keeps_overflow_in(&ranged("", TEMPORARY), TEMPORARY, coi(), Backend::Vm);
}

#[test]
fn por_does_not_trust_a_temporary_state() {
    keeps_overflow_in(&ranged("", TEMPORARY), TEMPORARY, por(), Backend::Vm);
}

// An update builds a new value too, so its fields are unchecked.
const UPDATED: &str = "(State { ..self, n: 9223372036854775807 }).n + 1";

#[test]
fn coi_does_not_trust_an_updated_state() {
    keeps_overflow_in(&ranged("", UPDATED), UPDATED, coi(), Backend::Vm);
}

// A helper's state parameter holds whatever its caller passed.
const PEEK: &str = "fn peek(s: State) -> Int { s.n + 1 }";
const PEEKED: &str = "peek(State { n: 9223372036854775807, spare: 0 })";

#[test]
fn coi_does_not_trust_a_state_parameter() {
    keeps_overflow_in(&ranged(PEEK, PEEKED), PEEKED, coi(), Backend::Vm);
}

#[test]
fn por_does_not_trust_a_state_parameter() {
    keeps_overflow_in(&ranged(PEEK, PEEKED), PEEKED, por(), Backend::Vm);
}

// An action can build a state it never yields. Dropping its dead field drops the sum.
#[test]
fn coi_keeps_overflow_in_a_state_an_action_builds() {
    let next = format!("require [State {{ live: true, spare: {SUM} }}].len() == 1; self");
    let program =
        model_of("live: Bool, spare: Int", "live: true, spare: 0", "", "self.live", &next);
    keeps_overflow_in(&program, &next, coi(), Backend::Vm);
}

// A helper's out-of-range value in a dead range field still breaks the field's type.
#[test]
fn coi_keeps_a_type_violation_from_a_helper() {
    let next = "any { self, State { live: self.live, spare: seven() } }";
    let items = "fn seven() -> Int { 7 }";
    let program =
        model_of("live: Bool, spare: 0..=1", "live: true, spare: 0", items, "self.live", next);
    let full = check_on(&program, &exact(), Backend::Vm).outcome;
    let projected = check_on(&program, &coi(), Backend::Vm).outcome;
    assert!(
        matches!(&full, Outcome::InvariantViolated { name, .. } if name.contains("spare")),
        "exact search gave {full:?}"
    );
    assert!(
        matches!((&full, &projected), (
            Outcome::InvariantViolated { name: a, .. },
            Outcome::InvariantViolated { name: b, .. },
        ) if a == b),
        "COI gave {projected:?}, exact search {full:?}"
    );
}

// `enabled` runs an action on whatever state it is given, so the action's own `self` is not
// always a state the search reached.
#[test]
fn coi_does_not_trust_self_under_enabled() {
    let items =
        "fn probe() -> Bool { enabled((State { n: 9223372036854775807, spare: 0 }).next()) }";
    let next = "let x = self.n + 1; State { n: self.n, spare: 1 }";
    let program =
        model_of("n: 0..=1, spare: Int", "n: 0, spare: 0", items, "self.n == 0 && probe()", next);
    keeps_overflow_in(&program, "enabled", coi(), Backend::Vm);
}

// A field of the state the search reached was checked, so its arithmetic is still projected.
#[test]
fn coi_trusts_a_field_of_a_reached_state() {
    let program = ranged("", "self.n + 1");
    let full = check_on(&program, &exact(), Backend::Vm);
    let projected = check_on(&program, &coi(), Backend::Vm);
    assert_eq!(full.outcome, Outcome::Ok);
    assert_eq!(projected.outcome, Outcome::Ok);
    assert_eq!((full.distinct, projected.distinct), (2, 1));
}

// The same, when the helper builds the whole state.
#[test]
fn coi_keeps_a_type_violation_from_a_helper_that_builds_state() {
    let next = "any { self, make(self) }";
    let items = "fn make(s: State) -> State { State { live: s.live, spare: 7 } }";
    let fields = "live: Bool, spare: 0..=1";
    let program = model_of(fields, "live: true, spare: 0", items, "self.live", next);
    let full = check_on(&program, &exact(), Backend::Vm).outcome;
    let projected = check_on(&program, &coi(), Backend::Vm).outcome;
    assert!(
        matches!(&full, Outcome::InvariantViolated { name, .. } if name.contains("spare")),
        "exact search gave {full:?}"
    );
    assert!(
        matches!((&full, &projected), (
            Outcome::InvariantViolated { name: a, .. },
            Outcome::InvariantViolated { name: b, .. },
        ) if a == b),
        "COI gave {projected:?}, exact search {full:?}"
    );
}

// Projection maps every `State` value to its live fields. Anything that observes a whole value
// (set and map identity, equality) sees two temporaries that differ only in a dead field as one.
const PAIR: [&str; 2] =
    ["State { live: self.live, spare: 0 }", "State { live: self.live, spare: 1 }"];

/// Exact search gives `expected` on the two-field model with invariant `invariant`, and COI
/// gives the same outcome.
fn coi_agrees(invariant: &str, expected: fn(&Outcome) -> bool) {
    let program = model_of("live: Bool, spare: Int", "live: true, spare: 0", "", invariant, "self");
    let full = check_on(&program, &exact(), Backend::Vm).outcome;
    let projected = check_on(&program, &coi(), Backend::Vm).outcome;
    assert!(expected(&full), "exact search gave {full:?} for {invariant}");
    assert_eq!(projected, full, "COI disagrees with exact search on {invariant}");
}

#[test]
fn coi_keeps_set_elements_that_differ_in_a_dead_field() {
    let [a, b] = PAIR;
    let invariant = format!("self.live && (sum s in {{ {a}, {b} }} {{ 9223372036854775807 }}) > 0");
    keeps_overflow_in(
        &model_of("live: Bool, spare: Int", "live: true, spare: 0", "", &invariant, "self"),
        &invariant,
        coi(),
        Backend::Vm,
    );
}

#[test]
fn por_keeps_set_elements_that_differ_in_a_dead_field() {
    // Control: POR evaluates the unprojected program, so it never merged the two.
    let [a, b] = PAIR;
    let invariant = format!("self.live && (sum s in {{ {a}, {b} }} {{ 9223372036854775807 }}) > 0");
    keeps_overflow_in(
        &model_of("live: Bool, spare: Int", "live: true, spare: 0", "", &invariant, "self"),
        &invariant,
        por(),
        Backend::Vm,
    );
}

#[test]
fn coi_keeps_states_that_differ_in_a_dead_field_unequal() {
    let [a, b] = PAIR;
    coi_agrees(&format!("self.live && {a} == {b}"), |o| {
        matches!(o, Outcome::InvariantViolated { .. })
    });
}

#[test]
fn coi_keeps_map_keys_that_differ_in_a_dead_field() {
    let [a, b] = PAIR;
    coi_agrees(&format!("self.live && {{ {a} -> 1, {b} -> 2 }}.len() == 2"), |o| *o == Outcome::Ok);
}

#[test]
fn coi_keeps_the_size_of_a_state_type_domain() {
    let program = model_of(
        "live: Bool, spare: 0..=1",
        "live: true, spare: 0",
        "",
        "self.live && (sum s: State { 1 }) == 4",
        "self",
    );
    let full = check_on(&program, &exact(), Backend::Vm).outcome;
    let projected = check_on(&program, &coi(), Backend::Vm).outcome;
    assert_eq!(full, Outcome::Ok);
    assert_eq!(projected, full);
}

// Ghost fields load only with the experimental feature; liveness models project only those.
#[cfg(feature = "experimental-history-goals")]
mod ghost_fairness {
    use super::*;

    /// A liveness model whose `#spare` ghost field nothing observes, with `items` beside `State`
    /// and `domain` as the domain of a fairness binder.
    fn fair_model(items: &str, domain: &str) -> spock_ir::Program {
        let source = format!(
            "struct State {{ #spare: Int, n: Int, m: Int }}
         {items}
         impl State {{
             action init() -> State {{ State {{ #spare: 0, n: 1, m: 0 }} }}
             action next(self) -> State {{ self }}
             fn ok(self) -> Bool {{ self.n == 1 }}
             fn goal() -> Temporal {{ eventually(State::ok) }}
         }}
         model m {{
             init = State::init;
             next = State::next;
             fairness = [all i in {domain} {{ weakly_fair(State::next) }}];
             properties = [State::goal];
         }}"
        );
        common::load(&source, "m")
    }

    fn keeps_fairness_domain_overflow(program: &spock_ir::Program) {
        for options in [exact(), coi()] {
            let outcome = check_on(program, &options, Backend::Vm).outcome;
            assert!(
                matches!(&outcome, Outcome::Error { kind: ErrorKind::Undefined, message, .. }
                if message.contains("integer overflow")),
                "COI={} gave {outcome:?}",
                options.coi,
            );
        }
    }

    #[test]
    fn coi_keeps_a_fairness_domain_that_reads_a_built_state() {
        // The domain reads field `n` of a temporary `State`, which projection would renumber.
        keeps_fairness_domain_overflow(&fair_model(
            "fn probe() -> State { State { #spare: 0, n: 1, m: 0 } }",
            "{ 9223372036854775807 + probe().n }",
        ));
    }

    #[test]
    fn coi_keeps_a_helper_only_a_fairness_domain_calls() {
        // `dom` builds a `State` whose dead field overflows. Only the fairness domain calls it, and
        // stubbing it as unreached would hide the overflow.
        keeps_fairness_domain_overflow(&fair_model(
            "fn dom() -> Set<Int> {
             let s = State { #spare: 9223372036854775807 + 1, n: 1, m: 0 };
             { s.n }
         }",
            "dom()",
        ));
    }
}
