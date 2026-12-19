//! #562 R3: a recording binds the spec's files, the adapter build and its inputs in order. A
//! replay that does not match any of them is refused (exit 3), never given a verdict.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};

const RECORDING: &str = "recordings/removed_campaign.json";

fn recording() -> Value {
    serde_json::from_str(&std::fs::read_to_string(RECORDING).unwrap()).unwrap()
}

/// A folder of this test's own.
fn scratch(test: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("raftrs-bindings-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(test: &str, value: &Value) -> PathBuf {
    let file = scratch(test).join("recording.json");
    std::fs::write(&file, value.to_string()).unwrap();
    file
}

/// Replays `file` with the binary, from `cwd`: its exit code, stdout and stderr.
fn replay(file: &Path, cwd: &Path) -> (Option<i32>, String, String) {
    let Output { status, stdout, stderr } = Command::new(env!("CARGO_BIN_EXE_raftrs-replay"))
        .arg("replay")
        .arg(file)
        .current_dir(cwd)
        .env_remove("SPOCK_DRIVE_SEED")
        .env_remove("CARGO_MANIFEST_DIR")
        .env_remove(raftrs_replay::FAULT_ENV)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8_lossy(&b).into_owned();
    (status.code(), text(stdout), text(stderr))
}

fn manifest() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn assert_refused(test: &str, (code, stdout, stderr): (Option<i32>, String, String), why: &str) {
    assert_eq!(
        code,
        Some(3),
        "{test}: stdout {}, stderr {stderr}",
        &stdout[..stdout.len().min(300)]
    );
    assert!(stderr.contains(why), "{test}: {stderr}");
}

/// The trace's line for input `k` (line `k + 2`), as JSON.
fn trace_lines(value: &Value) -> Vec<Value> {
    let trace = value["failed"]["trace"].as_str().unwrap();
    trace.lines().map(|line| serde_json::from_str(line).unwrap()).collect()
}

fn set_trace(value: &mut Value, lines: &[Value]) {
    let text: Vec<String> = lines.iter().map(Value::to_string).collect();
    value["failed"]["trace"] = json!(text.join("\n"));
}

/// The failing input swapped for an enabled drop, the trace's line rewritten to name it too:
/// every check of R1 passes, and the faulty build conforms to the drop.
#[test]
fn a_recording_forged_consistently_is_refused() {
    let mut value = recording();
    let mut lines = trace_lines(&value);
    let message = lines[56]["state"]["net"][0].clone();
    assert!(message.is_object(), "{message}");
    let drop = json!({ "action": "State::drop", "args": [message] });
    value["inputs"][56] = drop.clone();
    lines[57]["action"] = drop["action"].clone();
    lines[57]["args"] = drop["args"].clone();
    set_trace(&mut value, &lines);
    let file = write("forged", &value);
    assert_refused("forged", replay(&file, manifest()), "inputs digest");
}

/// Two inputs, and their trace lines, swapped.
#[test]
fn reordered_inputs_are_refused() {
    let mut value = recording();
    let mut lines = trace_lines(&value);
    let inputs = value["inputs"].as_array_mut().unwrap();
    assert_ne!(inputs[0], inputs[1]);
    inputs.swap(0, 1);
    lines.swap(1, 2);
    set_trace(&mut value, &lines);
    let file = write("reordered", &value);
    assert_refused("reordered", replay(&file, manifest()), "inputs digest");
}

/// A spec folder like the crate's, with one byte of `changed` different.
fn spec_with_a_changed_byte(test: &str, changed: &str) -> PathBuf {
    let dir = scratch(test);
    std::fs::create_dir_all(dir.join("spec")).unwrap();
    for name in ["raftrs.spock", "raftrs_commit.spock"] {
        let mut bytes = std::fs::read(manifest().join("spec").join(name)).unwrap();
        if name == changed {
            let at = bytes.iter().position(|&b| b == b'/').unwrap() + 3;
            bytes[at] = if bytes[at] == b'x' { b'y' } else { b'x' };
        }
        std::fs::write(dir.join("spec").join(name), bytes).unwrap();
    }
    dir
}

#[test]
fn a_changed_spec_byte_is_refused() {
    let recording = manifest().join(RECORDING);
    for changed in ["raftrs.spock", "raftrs_commit.spock"] {
        let dir = spec_with_a_changed_byte(&format!("spec-{changed}"), changed);
        assert_refused(changed, replay(&recording, &dir), "spec digest");
    }
}

/// A recording made by another adapter build, or of a raft-rs source this adapter does not
/// support.
#[test]
fn a_recording_of_another_build_is_refused() {
    let mut value = recording();
    let adapter = value["build"]["adapter"].as_str().unwrap().to_string();
    value["build"]["adapter"] = json!(adapter.replace(env!("CARGO_PKG_VERSION"), "0.0.9"));
    let file = write("adapter", &value);
    assert_refused("adapter", replay(&file, manifest()), "adapter");

    let mut value = recording();
    value["build"]["source"] = json!("0".repeat(64));
    let file = write("source", &value);
    assert_refused("source", replay(&file, manifest()), "source");
}

/// Format 1 bound none of these: it is not read.
#[test]
fn a_format_1_recording_is_refused() {
    let mut value = recording();
    value["format"] = json!("spock-recording/1");
    let file = write("v1", &value);
    assert_refused("v1", replay(&file, manifest()), "spock-recording/1");
}
