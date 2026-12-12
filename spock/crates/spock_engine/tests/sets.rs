//! A set with one element more or less, `s | {x}`, `{x} | s` and `s - {x}`, is built without
//! building `{x}`. These check what each gives, that `{x} - s` stays a difference, and that the
//! operands are still evaluated in order: each spec errs in both, and the first one's error is
//! the one reported. Every value is by hand.

mod common;

use spock_engine::{Outcome, Report, Value};

use common::{check_both, load};

/// One step from `s = {1, 3}`, `z = 0` and `n = 99999999`, setting `out` to `value`; the
/// invariant fails on the step, so the trace shows `out`.
fn check(value: &str) -> Report {
    let source = format!(
        "struct State {{ done: Bool, s: Set<Int>, out: Set<Int>, z: Int, n: Int }}
        impl State {{
            action init() -> State {{
                State {{ done: false, s: {{1, 3}}, out: {{}}, z: 0, n: 99999999 }}
            }}
            action next(self) -> State {{
                require !self.done;
                Self {{ ..self, done: true, out: {value} }}
            }}
            fn waiting(self) -> Bool {{ !self.done }}
        }}
        model m {{ init = State::init; next = State::next; invariants = [State::waiting]; }}"
    );
    check_both(&load(&source, "m"))
}

fn out(value: &str) -> Vec<i64> {
    let report = check(value);
    let Outcome::InvariantViolated { trace, .. } = &report.outcome else {
        panic!("{value}: not a violation: {:?}", report.outcome);
    };
    let Value::Set(elements) = &trace[1].fields[2] else {
        panic!("{value}: not a set: {:?}", trace[1].fields[2]);
    };
    elements
        .iter()
        .map(|e| match e {
            Value::Int(n) => *n,
            other => panic!("{value}: not an integer: {other:?}"),
        })
        .collect()
}

fn error(value: &str) -> String {
    match check(value).outcome {
        Outcome::Error { message, .. } => message,
        outcome => panic!("{value}: not an error: {outcome:?}"),
    }
}

#[test]
fn a_set_with_one_element_more_or_less() {
    assert_eq!(out("self.s | {2}"), [1, 2, 3]);
    assert_eq!(out("{2} | self.s"), [1, 2, 3]);
    assert_eq!(out("self.s | {3}"), [1, 3]);
    assert_eq!(out("{0} | {5}"), [0, 5]);
    assert_eq!(out("self.s - {3}"), [1]);
    assert_eq!(out("self.s - {2}"), [1, 3]);
}

#[test]
fn one_element_without_a_set_is_still_a_difference() {
    assert_eq!(out("{3} - self.s"), Vec::<i64>::new());
    assert_eq!(out("{2} - self.s"), [2]);
}

#[test]
fn the_operands_are_still_evaluated_in_order() {
    let zero = "computing the successors of a state: division by zero";
    let many = "computing the successors of a state: the set 0..=99999999 has more elements than spock builds";
    assert_eq!(error("{10 / self.z} | (0..=self.n)"), zero);
    assert_eq!(error("(0..=self.n) | {10 / self.z}"), many);
    assert_eq!(error("(0..=self.n) - {10 / self.z}"), many);
}

/// `range_len` (the theater review's divergence, also `ci/range/range_len.spock`): a range is
/// checked only on the state's fields (RFD0001, Ranges), so in a `let` a `Set<Small>` is a
/// set of `Int` and may hold 5, and `len` counts it. Stored in a field, the same set puts the
/// state outside its types.
#[test]
fn a_range_typed_set_outside_the_state_holds_and_counts_values_outside_the_range() {
    let model = |field: &str| {
        let source = format!(
            "type Small = 0..2;
            struct State {{ s: Set<Small>, n: Int }}
            impl State {{
                action init() -> State {{ State {{ s: {{0, 1}}, n: 0 }} }}
                action next(self) -> State {{
                    require self.n == 0;
                    let t: Set<Small> = self.s | {{ 5 }};
                    State {{ s: {field}, n: t.len() }}
                }}
                fn n_ok(self) -> Bool {{ self.n <= 2 }}
            }}
            model m {{
                init = State::init; next = State::next; invariants = [State::n_ok];
                deadlock = false;
            }}"
        );
        check_both(&load(&source, "m")).outcome
    };
    let Outcome::InvariantViolated { name, trace } = model("self.s") else { panic!() };
    assert_eq!(name, "State::n_ok");
    assert_eq!(trace[1].fields[1], Value::Int(3));
    let Outcome::InvariantViolated { name, .. } = model("t") else { panic!() };
    assert_eq!(name, "State.s: Set<0..=1>");
}

#[test]
fn streamed_maps_and_subsets_match_on_both_backends_and_preserve_order() {
    // Exercises:
    // - streamed `maps(K, V)` in split `init` with `StoreMapAt` (exact domain AND subset domain)
    // - streamed `S.subsets()` in `next`, `choose` (canonical shorter-first order), `all`, `exists`
    // - fused `m in maps(K, V)`, `maps(K, V).len()`, `S.subsets().len()`
    let source = "
        type K = 0..3;
        struct State {
            full: Map<K, 0..3>,
            partial: Map<K, 0..2>,
            picked: Set<Int>,
        }
        impl State {
            action init() -> State {
                any full in maps(0..3, 0..3),
                    partial in maps(0..2, 0..2) {
                    State { full, partial, picked: {} }
                }
            }
            action next(self) -> State {
                require self.picked == {};
                let first_two = choose s in {0, 1, 2, 3}.subsets() {
                    s.len() >= 2 && 2 in s
                };
                any sub in {0, 1, 2}.subsets() {
                    require sub.len() == 2;
                    Self { ..self, picked: first_two | sub }
                }
            }
            fn inv(self) -> Bool {
                self.full in maps(0..3, 0..3)
                    && !(self.partial in maps(0..3, 0..2))
                    && self.partial in maps(0..2, 0..2)
                    && maps(0..3, 0..3).len() == 27
                    && {0, 1, 2, 3}.subsets().len() == 16
                    && (self.picked == {} || (0 in self.picked && 2 in self.picked))
                    && all m in maps(0..2, 0..2) { m[0] < 2 && m[1] < 2 }
                    && exists s in {0, 1, 2}.subsets() { s == {0, 2} }
            }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::inv];
            deadlock = false;
        }
    ";
    let program = load(source, "m");
    let report = check_both(&program);
    assert_eq!(report.outcome, Outcome::Ok);
    // 27 * 4 = 108 initial states; from each, 3 subsets of size 2 of {0,1,2} union {0,2}
    // produce {0,1,2}, {0,2}, {0,1,2} -> 2 distinct picked sets ({0,2} and {0,1,2}) -> 108 * 3 = 324.
    assert_eq!(report.distinct, 324);

    // Multi-worker batched Splitter matches single-worker exact counts.
    let multi = spock_engine::check(
        &program,
        &spock_engine::Options { workers: 4, progress: false, ..spock_engine::Options::default() },
    );
    assert_eq!(multi.outcome, Outcome::Ok);
    assert_eq!(multi.distinct, report.distinct);
}
