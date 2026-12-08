//! Interface operations (F0014): the token ring over each network handler checks the same,
//! and an action that does an operation and then takes no step is an error, on both
//! backends ([`check_both`]).

mod common;

use spock_engine::Outcome;

use common::{check_both, load};

const RING: &str = include_str!("../../../examples/effects/token_ring.spock");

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
    // Two receives in one step: with one token in flight, the second has nothing to receive.
    let source = RING
        .replace(
            "any { any n: Node { self.pass(n) }, self.deliver() }",
            "any { any n: Node { self.pass(n) }, self.deliver_two() }",
        )
        .replace(
            "    action next(self) -> State {",
            "    action deliver_two(self) -> State {
        let (a, (to, m)) = self.net.recv();
        let (b, (to2, m2)) = a.recv();
        State { ..self, has: self.has.update(to, true).update(to2, true), net: b }
    }

    action next(self) -> State {",
        );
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

#[test]
fn a_receive_with_nothing_in_flight_is_only_disabled() {
    // The first operation may block: that is the action not being enabled, not an error.
    let source =
        RING.replace("has: { n -> n == 0 for n: Node }", "has: { n -> false for n: Node }");
    let report = check_both(&load(&source, "bag"));
    assert!(matches!(report.outcome, Outcome::Deadlock { .. }), "{:?}", report.outcome);
}
