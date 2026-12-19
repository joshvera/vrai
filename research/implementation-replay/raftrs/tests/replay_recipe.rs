//! #562 R2 review: `just replay EXPECTED` reports success only for a JSON verdict of that kind,
//! with its exit code, and for `passed` with every recorded input taken.

use std::process::{Command, Output};

const RECORDING: &str = "recordings/removed_campaign.json";

fn just_replay(binary: &str, expected: &str) -> Output {
    Command::new("just")
        .args(["replay", expected, RECORDING])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("RAFTRS_VERDICT_BIN", env!("CARGO_BIN_EXE_raftrs-verdict"))
        .env("RAFTRS_REPLAY_BIN", binary)
        .env_remove(raftrs_replay::FAULT_ENV)
        .env_remove("SPOCK_DRIVE_SEED")
        .output()
        .expect("`just` runs the recipe")
}

/// Writes an executable that prints `stdout` and exits with `code`, whatever its arguments.
fn fake(name: &str, stdout: &str, code: i32) -> String {
    let dir = std::env::temp_dir().join(format!("raftrs-recipe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, format!("#!/bin/sh\nprintf '%s\\n' '{stdout}'\nexit {code}\n")).unwrap();
    assert!(Command::new("chmod").arg("+x").arg(&path).status().unwrap().success());
    path.to_str().unwrap().to_string()
}

#[test]
fn an_exit_code_without_a_verdict_is_no_success() {
    for (binary, expected) in [("/usr/bin/false", "passed"), ("/usr/bin/true", "reproduced")] {
        let output = just_replay(binary, expected);
        assert!(!output.status.success(), "{binary} as {expected}: {output:?}");
    }
}

#[test]
fn a_verdict_of_another_kind_or_exit_code_is_no_success() {
    let cases = [
        (
            "differs_as_passed",
            r#"{"differs":{"got":{"failure":"conformance","step":1,"trace":""},"why":""}}"#,
            1,
            "passed",
        ),
        ("reproduced_exit_1", r#""reproduced""#, 1, "passed"),
        ("passed_exit_0", r#"{"passed":{"steps":57}}"#, 0, "reproduced"),
    ];
    for (name, stdout, code, expected) in cases {
        let output = just_replay(&fake(name, stdout, code), expected);
        assert!(!output.status.success(), "{name}: {output:?}");
    }
}

#[test]
fn a_pass_short_of_the_recorded_inputs_is_no_success() {
    let short = fake("short", r#"{"passed":{"steps":56}}"#, 1);
    assert!(!just_replay(&short, "passed").status.success());
    let whole = fake("whole", r#"{"passed":{"steps":57}}"#, 1);
    let output = just_replay(&whole, "passed");
    assert!(output.status.success(), "{output:?}");
}

/// A verdict is read as spock_trace's own type: a duplicate field or a missing payload is no
/// verdict at all.
#[test]
fn a_malformed_verdict_is_no_success() {
    let cases = [
        ("duplicate_steps", r#"{"passed":{"steps":56,"steps":57}}"#, 1, "passed"),
        ("null_differs", r#"{"differs":null}"#, 2, "differs"),
    ];
    for (name, stdout, code, expected) in cases {
        let output = just_replay(&fake(name, stdout, code), expected);
        assert!(!output.status.success(), "{name}: {output:?}");
    }
}
