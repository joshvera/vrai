//! #562 R1 review: recordings changed after they were made, and ways around the adapter's own
//! checks, must never replay as `reproduced` or `passed`.

use std::process::{Command, Output};

use serde_json::{Value, json};

const RECORDING: &str = "recordings/removed_campaign.json";

fn recording() -> Value {
    serde_json::from_str(&std::fs::read_to_string(RECORDING).unwrap()).unwrap()
}

/// Writes `value` as `name` in a folder of this test process's own.
fn write(name: &str, value: &Value) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("raftrs-forged-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, value.to_string()).unwrap();
    file
}

/// Replays `file` with the binary in a fresh process: its exit code, stdout and stderr.
fn replay(file: &std::path::Path) -> (Option<i32>, String, String) {
    let Output { status, stdout, stderr } = Command::new(env!("CARGO_BIN_EXE_raftrs-replay"))
        .arg("replay")
        .arg(file)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env_remove("SPOCK_DRIVE_SEED")
        .env_remove(raftrs_replay::FAULT_ENV)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8_lossy(&b).into_owned();
    (status.code(), text(stdout), text(stderr))
}

/// The reviewer's reproducer: the failing input swapped for a drop of a message in flight. The
/// drop is enabled and the faulty build conforms to it, while the trace still records
/// `campaign_removed`.
#[test]
fn a_failing_input_swapped_for_another_is_unreadable() {
    let mut value = recording();
    let trace = value["failed"]["trace"].as_str().unwrap().to_string();
    let lines: Vec<&str> = trace.lines().collect();
    let before: Value = serde_json::from_str(lines[lines.len() - 2]).unwrap();
    let message = before["state"]["net"][0].clone();
    assert!(message.is_object(), "{message}");
    assert_eq!(value["inputs"][56]["action"], "State::campaign_removed");
    value["inputs"][56] = json!({ "action": "State::drop", "args": [message] });
    // Recomputed, so only the check this test is about can refuse it.
    value["inputs_digest"] = serde_json::json!(spock_trace::recording::inputs_digest(
        &serde_json::from_value::<Vec<spock_trace::drive::Input>>(value["inputs"].clone()).unwrap()
    ));
    let (code, stdout, stderr) = replay(&write("swapped.json", &value));
    assert_eq!(code, Some(3), "stdout {stdout}, stderr {stderr}");
    assert!(stderr.contains("invalid recording"), "{stderr}");
}

/// The adapter drives `wide_removed` only: a recording of another model of the same spec, whose
/// steps include every one of the recording's, is not one it can replay.
#[test]
fn a_recording_of_another_model_is_not_replayed() {
    let mut value = recording();
    assert_eq!(value["model"], raftrs_replay::MODEL);
    value["model"] = json!("wide_all");
    let (code, stdout, stderr) = replay(&write("wide_all.json", &value));
    assert_eq!(code, Some(3), "stdout {stdout}, stderr {stderr}");
    assert!(stderr.contains("wide_all") && stderr.contains(raftrs_replay::MODEL), "{stderr}");
}

/// `just replay` keeps RAFTRS_FAULT, so the binary itself refuses a seeded driver fault.
#[test]
fn the_replay_recipe_passes_a_driver_fault_to_the_binary() {
    let Output { status, stdout, stderr } = Command::new("just")
        .args(["replay", "differs", RECORDING])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("RAFTRS_VERDICT_BIN", env!("CARGO_BIN_EXE_raftrs-verdict"))
        .env("RAFTRS_REPLAY_BIN", env!("CARGO_BIN_EXE_raftrs-replay"))
        .env(raftrs_replay::FAULT_ENV, "restart_fresh")
        .env_remove("SPOCK_DRIVE_SEED")
        .output()
        .expect("`just` runs the recipe");
    let stdout = String::from_utf8_lossy(&stdout);
    assert_eq!(
        status.code(),
        Some(0),
        "stdout {stdout}, stderr {}",
        String::from_utf8_lossy(&stderr)
    );
    assert!(stdout.contains(raftrs_replay::FAULT_ENV), "{stdout}");
}
