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
