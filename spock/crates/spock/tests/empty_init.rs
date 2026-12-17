//! A cached report must be as conclusive about missing initial states as a fresh check.
use std::{fs, process::Command};

use serde_json::Value;

const SPEC: &str = r#"
    struct State { x: Int }
    impl State {
        action empty() -> State { require false; State { x: 0 } }
        action init() -> State { State { x: 0 } }
        action next(self) -> State { self }
        action draw(self) -> State { random x in {0, 1} { State { x } } }
        fn positive(self) -> Bool { self.x > 0 }
        fn live() -> Temporal { eventually(State::positive) }
        fn sure() -> Temporal { almost_surely(eventually(State::positive)) }
    }
    model empty { init = State::empty; next = State::next; }
    model excluded { init = State::init; next = State::next; constraints = [State::positive]; }
    model live { ..excluded; properties = [State::live]; }
    model probability { ..empty; next = State::draw; properties = [State::sure]; }
"#;

#[test]
fn empty_initialization_is_a_hard_error_even_on_a_cache_hit() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("empty.spock");
    fs::write(&spec, SPEC).unwrap();
    for model in ["empty", "excluded", "live", "probability"] {
        let check = |args: &[&str]| {
            let output = Command::new(env!("CARGO_BIN_EXE_spock"))
                .env("SPOCK_CACHE_DIR", dir.path().join("cache"))
                .arg("check")
                .arg(&spec)
                .args(["--model", model])
                .args(args)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(150), "{model}: {output:?}");
            output
        };
        let cold = check(&["--workers", "1"]);
        let text = String::from_utf8(cold.stdout).unwrap();
        assert!(text.contains("error: no initial state"), "{text}");

        let warm = check(&["--workers", "4", "--json", "--ignore-expect"]);
        let stderr = String::from_utf8(warm.stderr).unwrap();
        assert!(stderr.contains("answered from the cache"), "{stderr}");
        let report: Value = serde_json::from_slice(&warm.stdout).unwrap();
        assert_eq!(report["outcome"]["kind"], "error", "{report}");
        assert_eq!(report["passed"], false, "{report}");
        assert_eq!(report["expectation_matched"], false, "{report}");
    }
}

#[test]
fn expected_empty_init_keeps_the_raw_error_on_a_cache_hit() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("expected.spock");
    fs::write(&spec, format!("{SPEC}\nmodel expected {{ ..excluded; expect = empty_init; }}"))
        .unwrap();
    for raw in [false, true] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
        cmd.env("SPOCK_CACHE_DIR", dir.path().join("cache"))
            .args(["check", "--model", "expected", "--json"])
            .arg(&spec);
        if raw {
            cmd.arg("--ignore-expect");
        }
        let output = cmd.output().unwrap();
        assert_eq!(output.status.code(), Some(if raw { 150 } else { 0 }), "{output:?}");
        if raw {
            assert!(String::from_utf8(output.stderr).unwrap().contains("answered from the cache"));
        }
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["expected"], "empty_init");
        assert_eq!(report["outcome"]["kind"], "error");
        assert_eq!(report["outcome"]["cause"], "empty_init");
        assert_eq!(report["expectation_matched"], true);
        assert_eq!(report["passed"], !raw);
    }
}
