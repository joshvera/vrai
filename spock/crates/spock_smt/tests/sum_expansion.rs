//! `sum` over finite types expands to a finite sum in the SMT encoder (F0012, F0017 M1); a
//! `sum` over a set and a sequence comprehension are still declined.

use spock_smt::{ProveOptions, ProveOutcome, prove};

fn outcome(src: &str) -> ProveOutcome {
    let p = spock_types::load("sum.spock", src, None).unwrap();
    prove(&p, &ProveOptions::default()).outcome
}

fn spec(sum_body: &str, inv: &str) -> String {
    format!(
        r#"
        type Node = 0..3;
        struct State {{ c: Map<Node, Int>, total: Int }}
        impl State {{
            action init() -> State {{
                State {{ c: {{ n -> 0 for n: Node }}, total: 0 }}
            }}
            action next(self) -> State {{
                any n: Node {{
                    State {{ c: self.c.update(n, self.c[n] + 1), total: self.total + 1 }}
                }}
            }}
            fn s(self) -> Int {{ {sum_body} }}
            fn inv(self) -> Bool {{ {inv} }}
            // Bounds the counts, and so each partial sum: integers are checked 64-bit.
            fn small(self) -> Bool {{ all n: Node {{ 0 <= self.c[n] && self.c[n] <= 100 }} }}
        }}
        model m {{
            init = State::init;
            next = State::next;
            deadlock = false;
            inductive = [State::inv];
            constraints = [State::small];
        }}
        "#
    )
}

#[test]
fn a_sum_over_a_range_proves_an_inductive_invariant() {
    let src = spec(
        "sum n: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == self.total",
    );
    assert!(matches!(outcome(&src), ProveOutcome::Proved), "{:?}", outcome(&src));
}

#[test]
fn two_binders_expand_to_every_pair() {
    // Each count appears once per value of `m`: three times, since `0..3` is 0, 1 and 2.
    let src = spec(
        "sum n: Node, m: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == 3 * self.total",
    );
    assert!(matches!(outcome(&src), ProveOutcome::Proved), "{:?}", outcome(&src));
}

#[test]
fn an_unbounded_sum_owes_a_bounds_vc_per_partial_sum() {
    let src = spec(
        "sum n: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == self.total",
    )
    .replace("constraints = [State::small];", "");
    let ProveOutcome::Failed { failures } = outcome(&src) else { panic!("{:?}", outcome(&src)) };
    assert!(
        failures
            .iter()
            .any(|f| f.label.ends_with("State::inv#2 evaluation well-defined: integer overflow")),
        "{failures:?}"
    );
}

#[test]
fn a_wrong_invariant_over_a_sum_is_not_proved() {
    let src = spec(
        "sum n: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == 2 * self.total",
    );
    assert!(!matches!(outcome(&src), ProveOutcome::Proved));
}

#[test]
fn a_sum_over_a_set_is_declined() {
    let src = spec("sum n in self.c.keys() { self.c[n] }", "self.s() == self.total");
    assert!(
        matches!(outcome(&src), ProveOutcome::Error { message, .. } if message.contains("sum"))
    );
}
