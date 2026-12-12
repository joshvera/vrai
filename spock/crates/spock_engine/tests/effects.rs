//! Interface operations (F0014): the token ring over each network handler checks the same,
//! and an action that does an operation and then takes no step is an error, on both
//! backends ([`check_both`]).

mod common;

use spock_engine::Outcome;

use common::check_both;
use spock_ir::Program;

/// Loads `source` as if it were the example's file, so that its `use ring_spec` resolves.
fn load(source: &str, model: &str) -> Program {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/effects/token_ring.spock");
    spock_types::load(path, source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render(path, source)))
}

const RING: &str = include_str!("../../../examples/effects/token_ring.spock");

/// The ring with `Gap`, an empty type: an `any` over a declared type after an operation is
/// left to the run-time check (F0014 §1, Commit), so `deliver_two` reaches it.
fn with_gap(source: &str) -> String {
    source.replace("type Msg = | Token;", "type Msg = | Token;\n\ntype Gap = 0..0;")
}

#[test]
fn the_ring_checks_the_same_over_every_handler() {
    for model in ["bag", "fifo", "lossy"] {
        let program = load(RING, model);
        assert!(program.has_ops());
        let report = check_both(&program);
        assert_eq!(report.outcome, Outcome::Ok, "{model}");
    }
}

#[test]
fn an_operation_then_no_step_is_an_error() {
    // A receive, then a choice from an empty type: no step after the operation.
    let source =
        with_gap(RING).replace("            self.deliver()\n", "            self.deliver_two()\n").replace(
            "    action next(self) -> State {",
            "    action deliver_two(self) -> State {
        let (a, (to, m)) = self.net.recv();
        any k: Gap { State { ..self, has: self.has.update(to, true), net: a } }
    }

    action next(self) -> State {",
        );
    assert_ne!(source, RING);
    for model in ["bag", "fifo"] {
        let report = check_both(&load(&source, model));
        let Outcome::Error { message, trace, .. } = &report.outcome else {
            panic!("{model}: {:?}", report.outcome);
        };
        assert!(
            message.contains("State::deliver_two did Net.recv and then took no step"),
            "{message}"
        );
        // After the token's first pass, one message is in flight.
        assert_eq!(trace.len(), 2, "{model}");
    }
}

/// A model whose `look` reads a flag through an operation and doesn't move `n`, while `flip`
/// moves `n` forever: with `look` weakly fair, every behavior takes it.
const FAIR_LOOK: &str = "
trait Flag {
    action new() -> Self;
    action load(self) -> (Self, Bool);
}

struct Sc { v: Bool }

impl Flag for Sc {
    action new() -> Sc { Sc { v: false } }
    action load(self) -> (Sc, Bool) { (self, self.v) }
}

struct State { flag: any Flag, n: Int, seen: Int }

impl State {
    action init() -> State {
        let f = Flag::new();
        State { flag: f, n: 0, seen: 0 }
    }

    action flip(self) -> State {
        State { ..self, n: 1 - self.n }
    }

    action look(self) -> State {
        require self.seen < 1;
        let (f, b) = self.flag.load();
        State { ..self, flag: f, seen: self.seen + 1 }
    }

    // Spins: a load that leaves the state as it was.
    action spin(self) -> State {
        let (f, b) = self.flag.load();
        State { ..self, flag: f }
    }

    action next(self) -> State {
        any { self.flip(), self.look() }
    }

    action next_spin(self) -> State {
        any { self.flip(), self.look(), self.spin() }
    }

    fn sees() -> Temporal { eventually(fn(s: State) { s.seen == 1 }) }
    fn never() -> Temporal { eventually(fn(s: State) { s.seen == 7 }) }
}

model fair { type Flag = Sc; init = State::init; next = State::next; properties = [State::sees]; fairness = [weakly_fair(State::look)]; }
model strong { ..fair; fairness = [strongly_fair(State::look)]; }
model unfair { ..fair; fairness = []; }
model fails { ..fair; properties = [State::never]; }
model spinning { ..fair; next = State::next_spin; fairness = [weakly_fair(State::look), weakly_fair(State::spin)]; }
";

#[test]
fn a_fair_action_that_does_an_operation_is_judged_by_its_steps() {
    // The fairness asks whether `look` is enabled as a step that changes the state, and
    // whether a step is one of its: a step it drops there is not one `look` failed to finish.
    let load_fair = |model: &str| {
        spock_types::load("fair_look.spock", FAIR_LOOK, Some(model))
            .unwrap_or_else(|d| panic!("{}", d.render("fair_look.spock", FAIR_LOOK)))
    };
    for model in ["fair", "strong", "spinning"] {
        assert_eq!(check_both(&load_fair(model)).outcome, Outcome::Ok, "{model}");
    }
    for model in ["unfair", "fails"] {
        let outcome = check_both(&load_fair(model)).outcome;
        assert!(matches!(outcome, Outcome::TemporalViolated { .. }), "{model}: {outcome:?}");
    }
}

#[test]
fn a_fair_action_that_takes_no_step_after_its_operation_is_still_an_error() {
    let source = with_gap(RING)
        .replace("            self.deliver()\n", "            self.deliver_two()\n")
        .replace(
            "    action next(self) -> State {",
            "    action deliver_two(self) -> State {
        let (a, (to, m)) = self.net.recv();
        any k: Gap { State { ..self, has: self.has.update(to, true), net: a } }
    }

    action next(self) -> State {",
        )
        .replace("fairness = [weakly_fair(State::deliver)];", "fairness = [weakly_fair(State::deliver_two)];");
    let report = check_both(&load(&source, "live"));
    let Outcome::Error { message, .. } = &report.outcome else { panic!("{:?}", report.outcome) };
    assert!(message.contains("State::deliver_two did Net.recv and then took no step"), "{message}");
}

#[test]
fn a_second_operation_that_may_fail_is_refused_before_checking() {
    // Two receives in one step: with one token in flight, the second has nothing to receive.
    // The front end refuses it, as the second `recv` can stop (F0014 §1, commit across
    // actions).
    let source = RING.replace("            self.deliver()\n", "            self.deliver_two()\n").replace(
        "    action next(self) -> State {",
        "    action deliver_two(self) -> State {
        let (a, (to, m)) = self.net.recv();
        let (b, (to2, m2)) = a.recv();
        State { ..self, has: self.has.update(to, true).update(to2, true), net: b }
    }

    action next(self) -> State {",
    );
    for model in ["bag", "fifo"] {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/effects/token_ring.spock");
        let e = spock_types::load(path, &source, Some(model)).expect_err(model);
        assert!(e.message.contains("cannot call `") && e.message.contains("::recv` after"), "{}", e.message);
    }
}

#[test]
fn a_receive_with_nothing_in_flight_is_only_disabled() {
    // The first operation may block: that is the action not being enabled, not an error.
    let source = RING.replace("n -> n == 0 for n: Node", "n -> false for n: Node");
    assert_ne!(source, RING);
    let report = check_both(&load(&source, "bag"));
    assert!(matches!(report.outcome, Outcome::Deadlock { .. }), "{:?}", report.outcome);
}

mod traces {
    //! Lines that say which operations their step did (F0014 §3).

    use spock_engine::{
        trace::{Options, Outcome, Why},
        validate,
    };

    use super::{RING, load};

    const OK: &str = r#"{"action": "State::init"}
{"action": "State::pass", "args": [0], "ops": [{"op": "Net.send", "args": [1, "Token"], "res": "Delivered"}]}
{"action": "State::deliver", "ops": [{"op": "recv", "res": [1, "Token"]}], "state": {"has": {"0": false, "1": true, "2": false}}}
"#;

    fn check(model: &str, text: &str) -> Outcome {
        let program = load(RING, model);
        let trace =
            spock_types::trace(&program, "run.jsonl", text).unwrap_or_else(|d| panic!("{d:?}"));
        validate(&program, &trace, &Options::default()).outcome
    }

    #[test]
    fn a_line_matches_the_operations_its_step_did() {
        for model in ["bag", "fifo", "lossy"] {
            assert!(matches!(check(model, OK), Outcome::Matches { .. }), "{model}");
        }
    }

    #[test]
    fn a_result_the_handler_never_gives_diverges() {
        let lost = OK.replace(r#""res": "Delivered""#, r#""res": "Lost""#);
        let Outcome::Diverges { at: 1, misses, .. } = check("bag", &lost) else { panic!() };
        let Why::Ops(did) = &misses[0].why else { panic!("{:?}", misses[0].why) };
        assert_eq!(did.len(), 1);
        // The lossy network can lose it; then the token stays, and nothing is in flight.
        let Outcome::Diverges { at: 2, misses, .. } = check("lossy", &lost) else { panic!() };
        assert!(matches!(misses[0].why, Why::NotEnabled), "{:?}", misses[0].why);
    }

    #[test]
    fn other_arguments_or_other_operations_diverge() {
        let to = OK.replace(r#""args": [1, "Token"]"#, r#""args": [2, "Token"]"#);
        assert!(matches!(check("bag", &to), Outcome::Diverges { at: 1, .. }));
        let none = OK.replace(r#""ops": [{"op": "recv", "res": [1, "Token"]}]"#, r#""ops": []"#);
        assert!(matches!(check("bag", &none), Outcome::Diverges { at: 2, .. }));
        // Without `ops` a line says nothing of them.
        let unsaid = OK.replace(r#", "ops": [{"op": "recv", "res": [1, "Token"]}]"#, "");
        assert!(matches!(check("bag", &unsaid), Outcome::Matches { .. }));
    }

    #[test]
    fn an_unknown_operation_is_an_error_in_the_trace() {
        let program = load(RING, "bag");
        let bad = OK.replace("Net.send", "Net.shout");
        let d = spock_types::trace(&program, "run.jsonl", &bad).unwrap_err();
        assert!(
            d[0].message.contains("no interface of the model has an operation Net.shout"),
            "{d:?}"
        );
        let bad = OK.replace(r#""res": "Delivered""#, r#""res": "Maybe""#);
        assert!(spock_types::trace(&program, "run.jsonl", &bad).is_err());
    }

    #[test]
    fn the_first_line_is_matched_on_its_operations_too() {
        // `init` makes the network with `Net::new`, a constructor, which no line lists.
        let none =
            OK.replace(r#"{"action": "State::init"}"#, r#"{"action": "State::init", "ops": []}"#);
        assert_ne!(none, OK);
        assert!(matches!(check("bag", &none), Outcome::Matches { .. }));
        let claimed = OK.replace(
            r#"{"action": "State::init"}"#,
            r#"{"action": "State::init", "ops": [{"op": "recv", "res": [1, "Token"]}]}"#,
        );
        assert!(matches!(check("bag", &claimed), Outcome::Diverges { at: 0, .. }));
    }

    #[test]
    fn a_hidden_action_does_no_operation() {
        let source = RING.replace(
            "    init = State::init;",
            "    init = State::init;\n    hidden = [State::deliver];",
        );
        assert_ne!(source, RING);
        let program = load(&source, "bag");
        let trace = spock_types::trace(&program, "run.jsonl", OK).unwrap();
        let error = match validate(&program, &trace, &Options::default()).outcome {
            Outcome::Error { message, .. } => message,
            other => panic!("{other:?}"),
        };
        assert!(error.contains("does an interface operation"), "{error}");
    }

    #[test]
    fn a_line_names_an_action_that_binds_one_that_does_an_operation() {
        // `two` binds `pass`, which sends, then changes the state it gets: the line names
        // `two`, whose continuation's states are compiled in another gate (rev 2.5 review).
        let source = RING.replace(
            "    action deliver(self) -> State {",
            "    action two(self) -> State {\n        let s2 = self.pass(0);\n        State { ..s2, has: s2.has.update(2, true) }\n    }\n\n    action deliver(self) -> State {",
        )
        .replace("            self.deliver()\n        }", "            self.deliver(),\n            self.two()\n        }");
        assert_eq!(source.matches("self.two()").count(), 1);
        let program = load(&source, "bag");
        let log = r#"{"action": "State::init"}
{"action": "State::two", "ops": [{"op": "send", "args": [1, "Token"], "res": "Delivered"}]}
"#;
        let trace = spock_types::trace(&program, "run.jsonl", log).unwrap();
        let outcome = validate(&program, &trace, &Options::default()).outcome;
        assert!(matches!(outcome, Outcome::Matches { .. }), "{outcome:?}");
    }
}

mod keyed {
    //! One instance per key (F0014 rev 2.9): `logs: Map<Node, Log>`.

    use spock_engine::{
        Outcome,
        trace::{Options, Outcome as TraceOutcome, Why},
        validate,
    };

    use super::{check_both, load};

    const LOGS: &str = include_str!("../../../examples/effects/keyed_log.spock");

    #[test]
    fn each_handler_checks_on_both_backends() {
        for model in ["mem", "tail"] {
            let program = load(LOGS, model);
            assert!(program.has_ops());
            assert_eq!(check_both(&program).outcome, Outcome::Ok, "{model}");
        }
    }

    const RUN: &str = r#"{"action": "State::init"}
{"action": "State::write", "args": [1], "ops": [{"op": "append", "on": 1, "args": [1]}]}
{"action": "State::read", "args": [1], "ops": [{"op": "last", "on": 1, "res": 1}], "state": {"seen": {"0": 0, "1": 1}}}
{"action": "State::read", "args": [0], "ops": [{"op": "last", "on": 0, "res": 0}]}
"#;

    fn check(text: &str) -> TraceOutcome {
        let program = load(LOGS, "mem");
        let trace =
            spock_types::trace(&program, "run.jsonl", text).unwrap_or_else(|d| panic!("{d:?}"));
        validate(&program, &trace, &Options::default()).outcome
    }

    #[test]
    fn a_line_names_the_key_its_operation_ran_on() {
        assert!(matches!(check(RUN), TraceOutcome::Matches { .. }), "{:?}", check(RUN));
        // Without `on` a line says nothing of the key.
        let unsaid = RUN.replace(r#""on": 1, "#, "");
        assert!(matches!(check(&unsaid), TraceOutcome::Matches { .. }));
    }

    #[test]
    fn another_key_diverges() {
        let other = RUN.replacen(r#""on": 1"#, r#""on": 0"#, 1);
        let TraceOutcome::Diverges { at: 1, misses, .. } = check(&other) else { panic!() };
        assert!(matches!(misses[0].why, Why::Ops(_)), "{:?}", misses[0].why);
        // The entry went to node 1, so node 0's log is still empty.
        let read = RUN.replace(r#""on": 0, "res": 0"#, r#""on": 0, "res": 1"#);
        assert!(matches!(check(&read), TraceOutcome::Diverges { at: 3, .. }));
    }

    /// `bump`'s `append` runs on the handler `last` returned: it keeps `last`'s key.
    #[test]
    fn a_chained_operation_keeps_its_key() {
        let chain = r#"{"action": "State::init"}
{"action": "State::bump", "args": [1], "ops": [{"op": "last", "on": 1, "res": 0}, {"op": "append", "on": 1, "args": [1]}]}
{"action": "State::read", "args": [1], "ops": [{"op": "last", "on": 1, "res": 1}]}
"#;
        assert!(matches!(check(chain), TraceOutcome::Matches { .. }), "{:?}", check(chain));
        let other = chain.replacen(r#""op": "append", "on": 1"#, r#""op": "append", "on": 0"#, 1);
        let TraceOutcome::Diverges { at: 1, misses, .. } = check(&other) else { panic!() };
        assert!(matches!(misses[0].why, Why::Ops(_)), "{:?}", misses[0].why);
    }
}

mod fields {
    //! Several fields of one interface (F0014 rev 2.15): `left`, `right` and `cells`, all
    //! `any Counter`. A line names the field as `left.add`; `Counter.add` or `add` says nothing
    //! of it.

    use spock_engine::{
        Outcome,
        trace::{Options, Outcome as TraceOutcome, Why},
        validate,
    };

    use super::{check_both, load};

    const TWO: &str = include_str!("../../../examples/effects/two_counters.spock");

    #[test]
    fn checks_on_both_backends() {
        let program = load(TWO, "m");
        assert_eq!(check_both(&program).outcome, Outcome::Ok);
    }

    /// `two_counters` with its init out of field order: constructors in reverse, the literal's
    /// fields in another order, and `right` filled from an operation on the last instance made.
    const ORDER: &str = include_str!("../../../examples/effects/init_order.spock");

    #[test]
    fn an_init_in_any_field_order_checks_as_the_ordered_one() {
        let two = check_both(&load(TWO, "m"));
        let order = check_both(&load(ORDER, "m"));
        assert_eq!(order.outcome, Outcome::Ok);
        assert_eq!(
            (order.distinct, order.generated, order.depth),
            (two.distinct, two.generated, two.depth)
        );
    }

    const RUN: &str = r#"{"action": "State::init"}
{"action": "State::bump_left", "args": [1], "ops": [{"op": "left.add", "args": [1], "res": 1}]}
{"action": "State::bump_right", "args": [1], "ops": [{"op": "right.add", "args": [1], "res": 1}, {"op": "right.add", "args": [1], "res": 2}]}
{"action": "State::bump_cell", "args": [1], "ops": [{"op": "cells.add", "on": 1, "args": [1], "res": 1}]}
"#;

    fn check(text: &str) -> TraceOutcome {
        let program = load(TWO, "m");
        let trace =
            spock_types::trace(&program, "run.jsonl", text).unwrap_or_else(|d| panic!("{d:?}"));
        validate(&program, &trace, &Options::default()).outcome
    }

    #[test]
    fn a_line_names_the_field_its_operation_ran_on() {
        assert!(matches!(check(RUN), TraceOutcome::Matches { .. }), "{:?}", check(RUN));
        for unsaid in ["Counter.add", "add"] {
            let run = RUN.replace(r#""left.add""#, &format!("\"{unsaid}\""));
            assert!(matches!(check(&run), TraceOutcome::Matches { .. }), "{unsaid}");
        }
    }

    #[test]
    fn another_field_diverges_and_is_named() {
        let other = RUN.replace(r#""left.add""#, r#""right.add""#);
        let TraceOutcome::Diverges { at: 1, misses, .. } = check(&other) else { panic!() };
        let Why::Ops(did) = &misses[0].why else { panic!("{:?}", misses[0].why) };
        assert_eq!(did[0][0].field.as_deref(), Some("left"));
        // The second operation, on the handler the first returned, is still on `right`.
        let other = RUN.replacen(
            r#"{"op": "right.add", "args": [1], "res": 2}"#,
            r#"{"op": "left.add", "args": [1], "res": 2}"#,
            1,
        );
        assert!(matches!(check(&other), TraceOutcome::Diverges { at: 2, .. }));
        let other = RUN.replace(r#""cells.add""#, r#""left.add""#).replace(r#""on": 1, "#, "");
        assert!(matches!(check(&other), TraceOutcome::Diverges { at: 3, .. }));
    }

    #[test]
    fn on_needs_a_field_with_keys() {
        let program = load(TWO, "m");
        let mixed = RUN.replace(r#""cells.add""#, r#""add""#);
        let d = spock_types::trace(&program, "run.jsonl", &mixed).unwrap_err();
        assert!(d[0].message.contains("name the field"), "{d:?}");
        let plain = RUN.replace(r#""op": "left.add", "#, r#""op": "left.add", "on": 1, "#);
        let d = spock_types::trace(&program, "run.jsonl", &plain).unwrap_err();
        assert!(d[0].message.contains("left.add runs on no per-key field"), "{d:?}");
    }
}
