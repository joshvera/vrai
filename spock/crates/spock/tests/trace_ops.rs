//! Ordered operation observations across trace steps (F0014 §3).
use serde_json::{Value, json};
use std::{fs, process::Command};

// Each flush sends the acknowledgements for three entries. The observable
// state alone cannot establish the recipient or the intermediate replies.
const SPEC: &str = r#"
struct Ack { to: Int, index: Int }
effect Net {
    action new() -> Self;
    action send(self, msg: Ack) -> Self;
}
struct Sink { latest: Int }
impl Net for Sink {
    action new() -> Sink { Sink { latest: 0 } }
    action send(self, msg: Ack) -> Sink { Sink { latest: msg.index } }
}
struct State { net: any Net, other: any Net, high: Int }
impl State {
    action init() -> State {
        let net = Net::new();
        let other = Net::new();
        State { net, other, high: 0 }
    }
    action flush(self) -> State {
        let a = self.net.send(Ack { to: 7, index: self.high + 1 });
        let b = a.send(Ack { to: 7, index: self.high + 2 });
        let c = b.send(Ack { to: 7, index: self.high + 3 });
        Self { ..self, net: c, high: self.high + 3 }
    }
    action next(self) -> State { self.flush() }
}
model acks { type Net = Sink; init = State::init; next = State::next; deadlock = false; }
"#;

fn check(text: &str, expected: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("acks.spock"), SPEC).unwrap();
    fs::write(dir.path().join("acks.jsonl"), text).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir.path())
        .env("SPOCK_CACHE_DIR", dir.path().join("cache"))
        .args(["trace", "acks.spock", "acks.jsonl", "--json"])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(expected), "{text}\n{result:?}");
    serde_json::from_slice(&result.stdout).unwrap()
}

fn flush(op: &str, count: usize, designated: usize, to: i64, index: i64) -> Value {
    let mut ops = vec![json!({"op":op}); count];
    ops[designated]["args"] = json!([{"to":to, "index":index}]);
    json!({"action":"State::flush", "ops":ops})
}

const INIT: &str = r#"{"action":"State::init"}"#;
const EXPLICIT_FLUSH: &str =
    r#"{"action":"State::flush","ops":[{"op":"net.send"},{"op":"net.send"},{"op":"net.send"}]}"#;

#[test]
fn ordinary_traces_need_an_explicit_operation_per_send() {
    let run = |count, code| {
        let step = flush("net.send", count, count - 1, 7, 3);
        check(&format!("{INIT}\n{step}"), code)
    };
    assert_eq!(run(3, 0)["outcome"]["kind"], "matches");
    assert_eq!(run(1, 14)["outcome"]["kind"], "diverges");
}

#[test]
fn every_designation_agrees_with_the_send_sequence() {
    use spock_engine::{
        Backend,
        trace::{Options, Outcome},
        validate_on,
    };
    let program = spock_types::load("acks.spock", SPEC, Some("acks")).unwrap();
    // Independent wire-level oracle. Compare the real recipient and index at
    // exactly one slot of this step's send sequence, never a membership test.
    let sends = [(7, 1), (7, 2), (7, 3)];
    let (mut matches, mut divergences) = (0, 0);
    for count in 1..=4 {
        for designated in 0..count {
            for op in ["net.send", "other.send"] {
                for to in [7, 8] {
                    for index in 0..=4 {
                        let expected = op == "net.send"
                            && count == sends.len()
                            && sends[designated] == (to, index);
                        let step = flush(op, count, designated, to, index);
                        let text = format!("{INIT}\n{step}");
                        let trace = spock_types::trace(&program, "acks.jsonl", &text).unwrap();
                        for backend in [Backend::Vm, Backend::MachineCode] {
                            let actual =
                                validate_on(&program, &trace, &Options::default(), backend);
                            match (expected, actual.outcome) {
                                (true, Outcome::Matches { .. }) => assert_eq!(actual.matched, 2),
                                (false, Outcome::Diverges { at: 1, .. }) => {
                                    assert_eq!(actual.matched, 1)
                                }
                                (_, other) => panic!(
                                    "{backend:?} {step} expected match={expected}, got {other:?}"
                                ),
                            }
                        }
                        if expected {
                            matches += 1;
                        } else {
                            divergences += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!((matches, divergences), (3, 197));
    println!("ack oracle per backend: {matches} matches, {divergences} divergences");
}

#[test]
fn a_reply_belongs_to_its_own_step_and_keeps_the_state_observation() {
    let first = flush("net.send", 3, 2, 7, 3);
    let second = flush("net.send", 3, 2, 7, 6);
    let run = |step: &Value, code| check(&format!("{INIT}\n{first}\n{step}"), code);
    assert_eq!(run(&second, 0)["matched"], 3);
    let stale = run(&first, 14);
    assert_eq!(stale["matched"], 2);
    assert_eq!(stale["outcome"]["line"], 3);
    let mut wrong_state = second;
    wrong_state["state"] = json!({"high":5});
    assert_eq!(run(&wrong_state, 14)["matched"], 2);
}

#[test]
fn a_spec_only_send_on_another_carrier_does_not_count() {
    let split = SPEC
        .replace("let b = a.send", "let b = self.other.send")
        .replace("let c = b.send", "let c = a.send")
        .replace("net: c, high:", "net: c, other: b, high:");
    let p = spock_types::load("acks.spock", &split, Some("acks")).unwrap();
    let text = format!("{INIT}\n{}", flush("net.send", 3, 2, 7, 3));
    let trace = spock_types::trace(&p, "acks.jsonl", &text).unwrap();
    let result = spock_engine::validate(&p, &trace, &Default::default());
    assert!(matches!(result.outcome, spock_engine::trace::Outcome::Diverges { at: 1, .. }));
    let explicit = r#"{"action":"State::flush","ops":[{"op":"net.send"},{"op":"other.send"},{"op":"net.send","args":[{"to":7,"index":3}]}]}"#;
    let ordinary = spock_types::trace(&p, "acks.jsonl", &format!("{INIT}\n{explicit}")).unwrap();
    let control = spock_engine::validate(&p, &ordinary, &Default::default());
    assert!(matches!(control.outcome, spock_engine::trace::Outcome::Matches { .. }));
}

#[test]
fn an_unnamed_step_cannot_match_nonempty_ops_by_stuttering() {
    let run = |tail: &str, code| check(&format!("{INIT}\n{EXPLICIT_FLUSH}\n{tail}"), code);
    // An unnamed step may still match an actual flush, or stutter with no operations.
    let unnamed =
        r#"{"ops":[{"op":"net.send"},{"op":"net.send"},{"op":"net.send"}],"state":{"high":6}}"#;
    assert_eq!(run(unnamed, 0)["matched"], 3);
    assert_eq!(run(r#"{"ops":[],"state":{"high":3}}"#, 0)["matched"], 3);
    let wrong = run(r#"{"ops":[{"op":"other.send"}]}"#, 14);
    assert_eq!(wrong["matched"], 2);
    assert_eq!(wrong["outcome"]["line"], 3);
    assert_eq!(wrong["outcome"]["misses"][0]["why"]["kind"], "ops");
}

#[test]
fn a_named_log_action_cannot_discard_ops() {
    use spock_engine::trace::Outcome;
    let spec = SPEC
        .replace("impl State {", "impl State { action from_log(self, line: Int) -> State { self }")
        .replace("deadlock = false;", "log = State::from_log; deadlock = false;");
    let p = spock_types::load("acks.spock", &spec, Some("acks")).unwrap();
    let run = |tail: &str| {
        let text = format!("{INIT}\n{EXPLICIT_FLUSH}\n{tail}");
        let trace = spock_types::trace(&p, "acks.jsonl", &text).unwrap();
        spock_engine::validate(&p, &trace, &Default::default()).outcome
    };
    let plain = r#"{"action":"State::from_log","args":[3]}"#;
    assert!(matches!(run(plain), Outcome::Matches { .. }));
    let mixed = r#"{"action":"State::from_log","args":[3],"ops":[{"op":"other.send"}]}"#;
    let outcome = run(mixed);
    assert!(
        matches!(&outcome, Outcome::Error { at: Some(2), message, .. } if message.contains("ops")),
        "{outcome:?}"
    );
}

#[test]
fn mixed_traces_check_explicit_ops_on_named_steps() {
    let first = flush("net.send", 3, 2, 7, 3);
    let text = format!("{INIT}\n{first}\n{EXPLICIT_FLUSH}");
    assert_eq!(check(&text, 0)["matched"], 3);
    let wrong = EXPLICIT_FLUSH.replacen("net.send", "other.send", 1);
    assert_eq!(check(&format!("{INIT}\n{first}\n{wrong}"), 14)["matched"], 2);
}
