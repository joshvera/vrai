//! Calls to functions. A function's body has registers, loops and builders of its own, which
//! a call to the function while it runs, a recursive call, keeps for the call it interrupts.
//! Each check here holds by its definition, so a model whose invariant states them all
//! checks as Ok, and one wrong answer is a violation of it.

mod common;

use spock_engine::{Options, Outcome};

use common::{check_both, check_worker_parity, load};

/// The state counts `n` up to 6, and the invariant checks each function on `n`.
const CALLS: &str = "
// `n` is read after the recursive call returns.
fn sum(n: Int) -> Int { if n == 0 { 0 } else { n + sum(n - 1) } }

// A loop and a builder are open across the recursive calls, whose sets aren't the start of
// the caller's: {n, .., 2n - 1}.
fn above(n: Int) -> Set<Int> { { above(k).len() + n for k in 0..n } }

// Each calls the other, and reads `n` after it returns.
fn ev(n: Int) -> Int { if n == 0 { 0 } else { n + od(n - 1) } }
fn od(n: Int) -> Int { if n == 0 { 0 } else { 2 * n + ev(n - 1) } }

// A function called in another's loop, with a loop of its own: {0, .., n - 1}.
fn upto(n: Int) -> Set<Int> { { k for k in 0..n } }
fn sizes(n: Int) -> Set<Int> { { upto(k).len() for k in 0..n } }

struct State { n: Int }

impl State {
    action init() -> State { State { n: 0 } }

    action next(self) -> State {
        require self.n < 6;
        Self { ..self, n: self.n + 1 }
    }

    fn holds(self) -> Bool {
        let n = self.n;
        2 * sum(n) == n * (n + 1)
            && above(n) == { n + k for k in 0..n }
            && ev(n) == [0, 1, 4, 8, 14, 21, 30][n]
            && sizes(n) == upto(n)
    }
}

model m { init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }
";

#[test]
fn a_recursive_call_keeps_the_values_of_the_call_it_interrupts() {
    let report = check_both(&load(CALLS, "m"));
    assert_eq!(report.outcome, Outcome::Ok);
    // n is 0 to 6, a state each, in a chain.
    assert_eq!((report.distinct, report.depth), (7, 7));
}

#[test]
fn a_deep_chain_of_non_recursive_calls_falls_back_to_subroutine_calls() {
    // P2-BB: a chain of 300 distinct non-recursive functions exceeds MAX_INLINED (256 natively,
    // 16 in wasm). Past the cap, calls emit CallFn instead of erroring or overflowing the
    // compiler's stack — covering plain values, State arguments, constants, and `enabled`.
    let n = 300usize;
    let mut src = String::new();
    for i in 0..n - 1 {
        src.push_str(&format!(
            "fn f{i}(v: Int) -> Int {{ f{}(v + 1) }}
",
            i + 1
        ));
    }
    src.push_str(&format!(
        "fn f{}(v: Int) -> Int {{ v + 1 }}
",
        n - 1
    ));
    for i in 0..n - 1 {
        src.push_str(&format!(
            "fn s{i}(st: State) -> Int {{ s{}(st) }}
",
            i + 1
        ));
    }
    src.push_str(&format!(
        "fn s{}(st: State) -> Int {{ if enabled(State::next(st)) {{ st.n + 1 }} else {{ st.n }} }}
",
        n - 1
    ));
    src.push_str(
        "const K: Int;
        struct State { n: 0..=2 }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State { require self.n < 2; Self { n: self.n + 1 } }
            fn holds(self) -> Bool {
                K == 300
                    && f0(self.n) == self.n + 300
                    && s0(self) == (if self.n < 2 { self.n + 1 } else { self.n })
            }
        }
        model m { const K = f0(0); init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }
        ",
    );
    let report = check_both(&load(&src, "m"));
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!((report.distinct, report.depth), (3, 3));
}

#[test]
fn composable_actions_returning_primitives_and_tuples() {
    let src = "
        type Sent = | Delivered | Lost;
        struct Net { delivered: 0..=2 }
        impl Net {
            action send(self) -> (Net, Sent) {
                require self.delivered < 2;
                any {
                    (Self { delivered: self.delivered + 1 }, Sent::Delivered),
                    (self, Sent::Lost),
                }
            }
        }
        action coin_flip() -> Bool { any { true, false } }
        struct State { heads: Bool, net: Net, acks: 0..=2 }
        impl State {
            action init() -> State {
                State { heads: false, net: Net { delivered: 0 }, acks: 0 }
            }
            action next(self) -> State {
                let h = coin_flip();
                let (net2, res) = self.net.send();
                match res {
                    Delivered => Self { heads: h, net: net2, acks: self.acks + 1 },
                    Lost => Self { ..self, heads: h, net: net2 },
                }
            }
            fn synced(self) -> Bool { self.net.delivered == self.acks }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::synced];
            deadlock = false;
        }
    ";
    let prog = load(src, "m");
    let report = check_both(&prog);
    assert_eq!(report.outcome, Outcome::Ok);
    // The default keeps both values of heads, with one worker and with four.
    assert_eq!(report.distinct, 6);
    // Opting into COI projects out heads, leaving delivered == acks in 0..=2.
    let coi = Options { coi: true, ..Options::exact() };
    let combined = Options { por: true, ..coi };
    // Upstream's check_both caps the search at 100,000 states. The cap disables
    // POR, so also compare the workers with both reductions enabled and no cap.
    let upstream = Options { max_distinct: Some(100_000), ..combined };
    for options in [coi, upstream, combined] {
        let reduced = check_worker_parity(&prog, options);
        assert_eq!(reduced.outcome, Outcome::Ok);
        assert_eq!(reduced.distinct, 3);
    }
    // Exact unreduced BFS explores (heads in {false, true}) x (0..=2) = 6 states.
    let exact = spock_engine::check(&prog, &Options { workers: 1, ..Options::exact() });
    assert_eq!(exact.outcome, Outcome::Ok);
    assert_eq!(exact.distinct, 6);
}
