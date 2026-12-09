//! Ambient effect fields (`effect net: Net`, docs/ambient-effects.md) are a front-end desugar
//! into the explicit form: every corpus effect model written both ways lowers to the same IR.
//! Each pair pins how close the two are, and that nothing closer holds, so a desugar change
//! that moves a pair either way shows here.

use serde_json::{Map, Value};
use spock_types::{load, models};

/// How the IR of an ambient model compares with its hand-threaded twin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Same {
    /// Equal but for source positions.
    Exact,
    /// Equal but for the names of locals (the desugar names a handler local after its field).
    Names,
    /// Equal but for local names and the order of a struct update's disjoint fields (the
    /// desugar puts the handler back last; a hand-threaded model may write it anywhere).
    Order,
}

const PAIRS: &[(&str, Same)] = &[
    ("examples/effects/token_ring", Same::Exact),
    ("examples/effects/keyed_log", Same::Names),
    ("bench/effects/token_ring", Same::Exact),
    ("bench/effects/two_phase", Same::Exact),
    ("bench/effects/chang_roberts", Same::Order),
    ("bench/effects/echo", Same::Order),
    ("bench/effects/huang", Same::Order),
    ("bench/effects/lamport_mutex", Same::Order),
    ("bench/effects/voucher_transaction", Same::Order),
];

const LEVELS: [Same; 3] = [Same::Exact, Same::Names, Same::Order];

fn ir(path: &str, model: &str) -> Value {
    let source = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let program = load(path, &source, Some(model))
        .unwrap_or_else(|d| panic!("{path} model {model}: {}", d.message));
    serde_json::to_value(&program).expect("IR serializes")
}

/// `v` without what `level` lets differ.
fn normal(v: &Value, level: Same) -> Value {
    match v {
        Value::Object(m) => {
            let local = m.len() == 3 && ["name", "ty", "span"].iter().all(|k| m.contains_key(*k));
            let mut out = Map::new();
            for (k, x) in m {
                let skip =
                    k == "span" || k == "files" || (level >= Same::Names && local && k == "name");
                if !skip {
                    out.insert(k.clone(), normal(x, level));
                }
            }
            if level >= Same::Order
                && let Some(Value::Array(ups)) = out.get_mut("updates")
            {
                sort_disjoint(ups);
            }
            Value::Object(out)
        }
        Value::Array(xs) => Value::Array(xs.iter().map(|x| normal(x, level)).collect()),
        x => x.clone(),
    }
}

/// Sorts an update's `(path, value)` pairs by path when no path is a prefix of another, so
/// that they commute.
fn sort_disjoint(ups: &mut [Value]) {
    let path = |u: &Value| u[0].as_array().cloned().unwrap_or_default();
    let prefix = |a: &[Value], b: &[Value]| a.len() <= b.len() && b[..a.len()] == *a;
    for (i, a) in ups.iter().enumerate() {
        for (j, b) in ups.iter().enumerate() {
            if i != j && prefix(&path(a), &path(b)) {
                return;
            }
        }
    }
    ups.sort_by_key(|u| u[0].to_string());
}

#[test]
fn ambient_models_lower_to_the_hand_threaded_ir() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let mut report = Vec::new();
    for (stem, want) in PAIRS {
        let explicit = format!("{root}/{stem}.spock");
        let ambient = format!("{root}/{stem}_ambient.spock");
        let file = spock_syntax::parse(&std::fs::read_to_string(&explicit).unwrap()).unwrap();
        let names = models(&file);
        assert!(!names.is_empty(), "{stem}");
        let twin = spock_syntax::parse(&std::fs::read_to_string(&ambient).unwrap()).unwrap();
        assert_eq!(models(&twin), names, "{stem}: the twins have the same models");
        for model in names {
            let (a, b) = (ir(&explicit, &model), ir(&ambient, &model));
            let got = LEVELS.into_iter().find(|&l| normal(&a, l) == normal(&b, l));
            report.push(format!("{stem} {model}: {got:?}"));
            assert_eq!(got, Some(*want), "{stem} model {model}");
        }
    }
    println!("{}", report.join("\n"));
}

const SPEC: &str = "
type Node = 0..3;
type Sent = | Delivered | Lost;

interface Net {
    action new() -> Net;
    action send(self, to: Node) -> (Net, Sent);
    action ping(self, to: Node) -> Net;
}

struct Bag { flight: Set<Node> }

impl Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
    action ping(self, to: Node) -> Bag { Bag { flight: self.flight | {to} } }
}

struct State { n: Int, effect net: Net }

impl State {
    action init() -> State { State { n: 0 } }
    action other(self) -> State { self }
    action step(self) -> State {
        STEP
    }
    fn small(self) -> Bool { self.net.flight.len() <= 3 }
}

model m {
    type Net = Bag;
    init = State::init;
    next = State::step;
    invariants = [State::small];
}
";

/// The error for `step` as the body of an ambient action, with the text its span covers.
fn step_error(step: &str) -> (String, String) {
    let source = SPEC.replace("STEP", step);
    match load("ambient.spock", &source, None) {
        Ok(_) => panic!("loaded:\n{step}"),
        Err(d) => {
            let (lo, hi) = (d.span.lo as usize, d.span.hi as usize);
            (d.message, source.get(lo..hi).unwrap_or("<outside the source>").to_string())
        }
    }
}

#[test]
fn ambient_actions_load() {
    for step in [
        "let s = net.send(1); self",
        "net.send(1); self",
        "net.ping(1); State { ..self, n: 1 }",
        "net.ping(1); let s = net.send(2); match s { Sent::Delivered => self, Sent::Lost => Self { ..self, n: 2 } }",
        "any n: Node { net.ping(n); self }",
        "if self.n == 0 { net.ping(1); self } else { self.other() }",
    ] {
        let source = SPEC.replace("STEP", step);
        if let Err(d) = load("ambient.spock", &source, None) {
            panic!("{step}: {}", d.message);
        }
    }
}

fn check(cases: &[(&str, &str, &str)]) {
    let mut shown = Vec::new();
    for (step, text, says) in cases {
        let (message, covered) = step_error(step);
        shown.push(format!("{step}\n  -> {message}\n  at `{covered}`"));
        assert!(message.contains(says), "{step}: {message}");
        assert_eq!(covered, *text, "{step}: {message}");
    }
    println!("{}", shown.join("\n"));
}

/// The desugar's own errors.
#[test]
fn ambient_errors_point_at_what_was_written() {
    let cases: &[(&str, &str, &str)] = &[
        ("let p = net.ping(1); self", "net.ping(1)", "returns no result"),
        ("let s = net.send(1); State { ..self, net: self.net }", "net", "is an effect field"),
        ("let s = net.send(1); self.other()", "self.other()", "would drop it"),
        ("let net = 1; self", "net", "names State's effect field"),
        ("require self.net.flight.len() < 2; self", "self.net", "only functions and properties"),
        ("let s = net; self", "net", "only the receiver of an operation"),
        ("let k = 1 + net.send(1).0; self", "net", "whole `let` value"),
        ("let s = net.recv(); self", "recv", "Net has no operation recv"),
        ("1; self", "1;", "only an operation on an effect field"),
        (
            "let t = self.other(); let s = net.send(1); State { ..t }",
            "net.send(1)",
            "binds the state of `self.other(..)` and runs `net.send`",
        ),
        (
            "let s = net.send(1); let t = self.other(); State { ..t }",
            "self.other()",
            "binds the state of `self.other(..)` and runs `net.send`",
        ),
    ];
    check(cases);
}

/// The explicit form's checks on the desugared code point at what was written, in the explicit
/// form's words. These messages are the syntactic checks'. With those off (the RQ2 split), the
/// typed check refuses all but `require` after an operation, in its own words, so that split
/// skips this test.
#[test]
fn explicit_checks_point_at_what_was_written() {
    let cases: &[(&str, &str, &str)] = &[
        ("let s = net.send(1); require self.n < 3; self", "require self.n < 3;", "after"),
        ("let t = self.other(); self", "self", "a state whose handler moved to t"),
        ("net.send(true); self", "true", "expected `0..=2`, found `Bool`"),
        // Opacity keeps an action from reading the handler, through a function too, so `self`
        // after an operation (the current state) can't be told from `self` before it.
        (
            "let s = net.send(1); let b = self.small(); State { ..self, n: if b { 1 } else { 0 } }",
            "self.net",
            "it can only receive one of Net's operations",
        ),
        (
            "let s = net.send(1); let e = self == self; self",
            "self",
            "use it only to read a field, call a method, or as `..base`",
        ),
    ];
    check(cases);
}
