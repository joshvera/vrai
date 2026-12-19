//! #562 R1(d): the committed recording of raft-rs #35 replays in fresh processes of the
//! adapter binary, and the binary never calls another outcome a reproduction.

use std::process::{Command, Output};

use spock_trace::recording::{Recording, Verdict};

const RECORDING: &str = "recordings/removed_campaign.json";

fn replay(file: &str, fault: Option<&str>) -> (Option<i32>, Verdict) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_raftrs-replay"));
    command
        .args(["replay", file])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env_remove("SPOCK_DRIVE_SEED")
        .env_remove(raftrs_replay::FAULT_ENV);
    if let Some(fault) = fault {
        command.env(raftrs_replay::FAULT_ENV, fault);
    }
    let Output { status, stdout, stderr } = command.output().unwrap();
    let verdict = serde_json::from_slice(&stdout)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&stderr)));
    (status.code(), verdict)
}

#[test]
fn the_recorded_failure_reproduces_in_two_fresh_processes() {
    let text = std::fs::read_to_string(RECORDING).unwrap();
    let recording = Recording::from_json(&text).unwrap();
    assert_eq!(recording.failed().step, 57);
    assert_eq!(recording.inputs().last().unwrap().action, "State::campaign_removed");
    for _ in 0..2 {
        assert_eq!(replay(RECORDING, None), (Some(0), Verdict::Reproduced));
    }
}

#[test]
fn a_driver_fault_in_the_environment_is_not_a_reproduction() {
    let (code, verdict) = replay(RECORDING, Some("restart_fresh"));
    assert_eq!(code, Some(2));
    let Verdict::Differs { got, .. } = verdict else { panic!("{verdict:?}") };
    assert_eq!(got.step, 0);
}

/// A delivery of a message no node sent stops at that step: the drive offers the recorded
/// message, and the model disables it.
#[test]
fn a_recorded_message_never_sent_stops_the_replay_at_its_step() {
    let mut value: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(RECORDING).unwrap()).unwrap();
    assert_eq!(value["inputs"][2]["action"], "State::deliver");
    value["inputs"][2]["args"][0]["term"] = serde_json::json!(3);
    // The trace names the same input, as a recording of such a run would.
    let trace = value["failed"]["trace"].as_str().unwrap().to_string();
    let mut lines: Vec<String> = trace.lines().map(str::to_string).collect();
    let mut line: serde_json::Value = serde_json::from_str(&lines[3]).unwrap();
    line["args"] = value["inputs"][2]["args"].clone();
    lines[3] = line.to_string();
    value["failed"]["trace"] = serde_json::json!(lines.join("\n"));
    let dir = tempfile_dir();
    let file = dir.join("never_sent.json");
    std::fs::write(&file, value.to_string()).unwrap();
    let (code, verdict) = replay(file.to_str().unwrap(), None);
    std::fs::remove_file(&file).unwrap();
    assert_eq!(code, Some(2));
    let Verdict::Differs { got, .. } = verdict else { panic!("{verdict:?}") };
    assert_eq!(got.step, 3);
    assert!(format!("{:?}", got.failure).contains("is disabled"), "{got:?}");
}

fn tempfile_dir() -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("raftrs-replay-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}
