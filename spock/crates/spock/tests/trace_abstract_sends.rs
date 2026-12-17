//! One observed reply for several sends by one model step (#385).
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

fn check(text: &str, flags: &[&str], expected: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("acks.spock"), SPEC).unwrap();
    fs::write(dir.path().join("acks.jsonl"), text).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir.path())
        .env("SPOCK_CACHE_DIR", dir.path().join("cache"))
        .args(["trace", "acks.spock", "acks.jsonl", "--json"])
        .args(flags)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(expected), "{text}\n{result:?}");
    serde_json::from_slice(&result.stdout).unwrap()
}

fn batch(op: &str, count: usize, designated: usize, to: i64, index: i64) -> Value {
    json!({"action":"State::flush", "abstract_send":{
        "op":op, "count":count, "designated":designated, "args":[{"to":to,"index":index}]
    }})
}

const INIT: &str = r#"{"action":"State::init"}"#;
const EXPLICIT_FLUSH: &str =
    r#"{"action":"State::flush","ops":[{"op":"net.send"},{"op":"net.send"},{"op":"net.send"}]}"#;

#[test]
fn ordinary_traces_need_an_explicit_operation_per_send() {
    let explicit = |index| {
        let step = json!({"action":"State::flush","ops":[
            {"op":"net.send"}, {"op":"net.send"},
            {"op":"net.send","args":[{"to":7,"index":index}]}
        ]});
        format!("{INIT}\n{step}")
    };
    assert_eq!(check(&explicit(3), &[], 0)["outcome"]["kind"], "matches");
    assert_eq!(check(&explicit(2), &[], 14)["outcome"]["kind"], "diverges");

    let compact = batch("net.send", 3, 2, 7, 3);
    let error = check(&format!("{INIT}\n{compact}"), &[], 150);
    assert_eq!(error["outcome"]["kind"], "error");
    assert!(error["outcome"]["message"].as_str().unwrap().contains("abstract_send"));
}

const FLAG: &str = "--experimental-abstract-sends";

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
                        let step = batch(op, count, designated, to, index);
                        let text = format!("{INIT}\n{step}");
                        let trace =
                            spock_types::experimental_abstract_sends(&program, "acks.jsonl", &text)
                                .unwrap();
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
    let first = batch("net.send", 3, 2, 7, 3);
    let second = batch("net.send", 3, 2, 7, 6);
    let run = |step: &Value, code| check(&format!("{INIT}\n{first}\n{step}"), &[FLAG], code);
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
    let text = format!("{INIT}\n{}", batch("net.send", 3, 2, 7, 3));
    let trace = spock_types::experimental_abstract_sends(&p, "acks.jsonl", &text).unwrap();
    let result = spock_engine::validate(&p, &trace, &Default::default());
    assert!(matches!(result.outcome, spock_engine::trace::Outcome::Diverges { at: 1, .. }));
    let explicit = r#"{"action":"State::flush","ops":[{"op":"net.send"},{"op":"other.send"},{"op":"net.send","args":[{"to":7,"index":3}]}]}"#;
    let ordinary = spock_types::trace(&p, "acks.jsonl", &format!("{INIT}\n{explicit}")).unwrap();
    let control = spock_engine::validate(&p, &ordinary, &Default::default());
    assert!(matches!(control.outcome, spock_engine::trace::Outcome::Matches { .. }));
}

#[test]
fn mixed_traces_refuse_ops_that_an_unnamed_step_could_skip_by_stuttering() {
    let tail = r#"{"ops":[{"op":"other.send"}]}"#;
    check_mixed_refusal(SPEC, tail, "named action");
}

#[test]
fn mixed_traces_refuse_ops_that_a_named_log_action_would_discard() {
    let spec = SPEC
        .replace("impl State {", "impl State { action from_log(self, line: Int) -> State { self }")
        .replace("deadlock = false;", "log = State::from_log; deadlock = false;");
    let tail = r#"{"action":"State::from_log","args":[3],"ops":[{"op":"other.send"}]}"#;
    check_mixed_refusal(&spec, tail, "log action");
}

fn check_mixed_refusal(spec: &str, tail: &str, reason: &str) {
    let p = spock_types::load("acks.spock", spec, Some("acks")).unwrap();
    let ordinary = format!("{INIT}\n{EXPLICIT_FLUSH}\n{tail}");
    let trace = spock_types::trace(&p, "acks.jsonl", &ordinary).unwrap();
    assert_eq!(trace.events[2].ops.as_ref().unwrap().len(), 1);

    let first = batch("net.send", 3, 2, 7, 3);
    let mixed = format!("{INIT}\n{first}\n{tail}");
    let errors = spock_types::experimental_abstract_sends(&p, "acks.jsonl", &mixed).unwrap_err();
    assert!(errors[0].message.contains(reason), "{errors:?}");
}

#[test]
fn mixed_traces_check_explicit_ops_on_named_steps() {
    let first = batch("net.send", 3, 2, 7, 3);
    let text = format!("{INIT}\n{first}\n{EXPLICIT_FLUSH}");
    assert_eq!(check(&text, &[FLAG], 0)["matched"], 3);
    let wrong = EXPLICIT_FLUSH.replacen("net.send", "other.send", 1);
    assert_eq!(check(&format!("{INIT}\n{first}\n{wrong}"), &[FLAG], 14)["matched"], 2);
}

#[test]
fn incomplete_or_ambiguous_batches_are_errors_before_search() {
    let p = spock_types::load("acks.spock", SPEC, Some("acks")).unwrap();
    let valid = batch("net.send", 3, 2, 7, 3);
    let refuse = |text: &str| {
        let errors = spock_types::experimental_abstract_sends(&p, "acks.jsonl", text).unwrap_err();
        assert!(!errors.is_empty(), "{text}");
    };
    refuse(INIT);
    refuse(&valid.to_string());
    for (field, value) in [
        ("count", json!(0)),
        ("count", json!(1u64 << 40)),
        ("count", json!(2.5)),
        ("designated", json!(3)),
        ("designated", json!(-1)),
        ("op", json!("Net.send")),
        ("op", json!("send")),
        ("op", json!("net.unknown")),
        ("args", json!([])),
        ("args", json!([null])),
        ("args", json!([{"index":3}])),
        ("args", json!([{"to":7,"index":null}])),
        ("args", json!([{"to":7,"index":3,"extra":0}])),
        ("res", json!(true)),
        ("on", json!(null)),
        ("extra", json!(1)),
    ] {
        let mut bad = valid.clone();
        bad["abstract_send"][field] = value;
        refuse(&format!("{INIT}\n{bad}"));
    }
    for key in ["op", "args", "count", "designated"] {
        let mut bad = valid.clone();
        bad["abstract_send"].as_object_mut().unwrap().remove(key);
        refuse(&format!("{INIT}\n{bad}"));
    }
    for (key, value) in [
        ("ops", json!([])),
        ("ops", json!(null)),
        ("action", json!(null)),
        ("stutter", json!(true)),
        ("line", json!({})),
        ("refused", json!(true)),
        ("abstract_send", json!(null)),
    ] {
        let mut bad = valid.clone();
        bad[key] = value;
        refuse(&format!("{INIT}\n{bad}"));
    }
    let duplicate = valid.to_string().replace("\"index\":3", "\"index\":2,\"index\":3");
    refuse(&format!("{INIT}\n{duplicate}"));
    let missing_action = json!({"abstract_send":valid["abstract_send"]});
    refuse(&format!("{INIT}\n{missing_action}"));
    let large = batch("net.send", 65_536, 0, 7, 1);
    refuse(&format!("{INIT}\n{valid}\n{large}"));
    let bad = batch("net.send", 3, 3, 7, 3);
    let error = check(&format!("{INIT}\n{valid}\n{bad}"), &[FLAG], 150);
    assert!(error["outcome"]["message"].as_str().unwrap().contains("designated"));
}

#[test]
fn unsupported_modes_cannot_bypass_the_batch_reader() {
    for args in [
        &["trace.jsonl", "--strict"][..],
        &["trace.jsonl", "--depth-first"],
        &["--session"],
        &["--stream"],
        &["--log", "a=trace.jsonl"],
    ] {
        let result = Command::new(env!("CARGO_BIN_EXE_spock"))
            .args(["trace", "acks.spock", FLAG])
            .args(args)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2), "{args:?} {result:?}");
        assert!(String::from_utf8_lossy(&result.stderr).contains(FLAG));
    }
}
