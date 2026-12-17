//! #319. A write-only field is still observable when evaluating its value fails.
//! Exercise source lowering and search together, with one reduction at a time.

mod common;

use spock_engine::{Backend, ErrorKind, Options, Outcome, check_on};

fn model(value: &str) -> spock_ir::Program {
    model_with("", "self.live", value)
}

fn model_with(items: &str, invariant: &str, value: &str) -> spock_ir::Program {
    let source = format!(
        "struct State {{ live: Bool, spare: Int }}
         {items}
         impl State {{
             action init() -> State {{ State {{ live: true, spare: 0 }} }}
             action next(self) -> State {{
                 any {{ self, State {{ live: self.live, spare: {value} }} }}
             }}
             fn holds(self) -> Bool {{ {invariant} }}
         }}
         model m {{ init = State::init; next = State::next; invariants = [State::holds]; }}"
    );
    common::load(&source, "m")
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
