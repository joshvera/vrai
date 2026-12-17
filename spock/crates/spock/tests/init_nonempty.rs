use std::process::Command;

use serde_json::Value;

fn spock(command: &str, model: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    cmd.args([command, "--no-cache", "--model", "live"])
        .arg(format!("tests/fixtures/init_nonempty/{model}.spock"));
    cmd
}

fn json(cmd: &mut Command, code: i32) -> Value {
    let output = cmd.arg("--json").output().unwrap();
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    serde_json::from_slice(&output.stdout).unwrap()
}

fn check_failure(command: &str, model: &str, graded: i32) -> Value {
    let raw = json(spock(command, model).arg("--ignore-expect"), 10);
    assert_eq!(raw["outcome"]["kind"], "failed");
    assert_eq!(raw["failures"].as_array().unwrap().len(), 1);
    assert_eq!(raw["failures"][0]["kind"], "init_nonempty");
    let assessed = json(&mut spock(command, model), graded);
    assert_eq!(assessed["expectation_matched"], false);
    assessed
}

#[test]
fn epr_cannot_prove_an_empty_init() {
    check_failure("prove", "epr_empty", 1);
}

#[test]
fn epr_cannot_discard_the_guard() {
    check_failure("prove", "epr_guard", 1);
}

#[test]
fn abstract_check_also_reports_the_constant() {
    check_failure("prove", "nv_some", 1);
    let report = check_failure("check", "nv_some", 1);
    assert!(report["failures"][0]["label"].as_str().unwrap().contains("N = "));
}

#[test]
fn abstract_check_includes_singleton_types_even_without_constants() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("distinct.spock");
    let source = r#"
type Node;
struct State { b: Bool }
impl State {
    action init() -> State {
        any x: Node { any y: Node { require y != x; State { b: true } } }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.b }
}
model live { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
"#;
    std::fs::write(&path, source).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    let report = json(cmd.args(["check", "--no-cache", "--ignore-expect"]).arg(path), 10);
    assert_eq!(report["failures"][0]["kind"], "init_nonempty");
    assert_eq!(report["failures"][0]["label"], "no initial state");
}

#[test]
fn empty_init_precedes_rankings_and_leaves_liveness_unchecked() {
    let report = check_failure("prove", "c2", 15);
    assert_eq!(report["unchecked"], serde_json::json!(["State::drains"]));
    assert!(report["failures"][0]["label"].as_str().unwrap().contains("N = "));
}

#[test]
fn no_vacuity_discloses_the_omission_in_text_and_json() {
    let mut cmd = spock("prove", "nv_some");
    let output = cmd.arg("--no-vacuity").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8(output.stdout).unwrap().contains("nonvacuity not checked"));
    let report = json(&mut cmd, 0);
    assert_eq!(report["outcome"]["kind"], "proved");
    assert_eq!(report["nonvacuity_checked"], false);
}

#[cfg(unix)]
#[test]
fn solver_timeout_stops_the_proof_as_unknown() {
    use std::os::unix::fs::PermissionsExt;
    // A deterministic external solver boundary. No assumptions precede NV0 here.
    let dir = tempfile::tempdir().unwrap();
    let solver = dir.path().join("z3");
    std::fs::write(&solver, "#!/bin/sh\nwhile read -r line; do\n  if [ \"$line\" = '(check-sat)' ]; then echo timeout; exit 0; fi\ndone\n").unwrap();
    std::fs::set_permissions(&solver, std::fs::Permissions::from_mode(0o755)).unwrap();
    let mut cmd = spock("prove", "epr_empty");
    cmd.env("PATH", dir.path());
    let output = cmd.output().unwrap();
    assert_eq!(output.status.code(), Some(15), "{output:?}");
    assert!(String::from_utf8(output.stdout).unwrap().contains("unknown: nonvacuity"));
    let report = json(cmd.arg("--ignore-expect"), 15);
    assert_eq!(report["outcome"]["kind"], "unknown");
    assert_eq!(report["unknowns"][0]["kind"], "init_nonempty");
    assert_eq!(report["unknowns"][0]["reason"], "timeout");
}

#[test]
fn assumption_expectation_does_not_match_an_empty_init() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("empty.spock");
    let source = include_str!("fixtures/init_nonempty/nv_some.spock")
        .replace("model live {", "model live { expect = assumption;");
    std::fs::write(&path, source).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    let report = json(cmd.args(["prove", "--no-cache"]).arg(path), 1);
    assert_eq!(report["failures"][0]["kind"], "init_nonempty");
    assert_eq!(report["expectation_matched"], false);
}

#[test]
fn empty_init_grades_the_failed_obligation_without_changing_the_proof() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("empty.spock");
    let source = include_str!("fixtures/init_nonempty/nv_some.spock")
        .replace("model live {", "model live { expect = empty_init;");
    std::fs::write(&path, source).unwrap();
    for command in ["prove", "check"] {
        for raw in [false, true] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
            cmd.args([command, "--no-cache"]).arg(&path);
            if raw {
                cmd.arg("--ignore-expect");
            }
            let report = json(&mut cmd, if raw { 10 } else { 0 });
            assert_eq!(report["expected"], "empty_init");
            assert_eq!(report["outcome"]["kind"], "failed");
            assert_eq!(report["failures"][0]["kind"], "init_nonempty");
            assert_eq!(report["expectation_matched"], true);
            assert_eq!(report["passed"], !raw);
        }
    }
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    let skipped = json(cmd.args(["prove", "--no-cache", "--no-vacuity"]).arg(path), 15);
    assert_eq!(skipped["nonvacuity_checked"], false);
    assert_eq!(skipped["expectation_matched"], false);
}

#[test]
fn exclusion_cannot_hide_an_initializer_error() {
    let path = "tests/fixtures/init_nonempty/mixed.spock";
    for model in ["mixed", "bad_constraint", "short_circuit"] {
        let clean = model == "short_circuit";
        for command in ["check", "prove"] {
            for raw in [false, true] {
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
                cmd.args([command, "--no-cache", "--model", model]).arg(path);
                if raw {
                    cmd.arg("--ignore-expect");
                }
                let exit = match (command, raw, clean) {
                    ("prove", true, _) => 10,
                    (_, false, true) => 0,
                    _ => 150,
                };
                let report = json(&mut cmd, exit);
                assert_eq!(report["expected"], "empty_init", "{model}: {report}");
                assert_eq!(report["expectation_matched"], clean, "{model}: {report}");
                assert_eq!(report["passed"], clean && !raw, "{model}: {report}");
                if command == "check" {
                    let cause = if clean { "empty_init" } else { "undefined" };
                    assert_eq!(report["outcome"]["cause"], cause, "{model}: {report}");
                } else {
                    let failures = report["failures"].as_array().unwrap();
                    assert!(failures.iter().any(|f| f["kind"] == "init_nonempty"), "{report}");
                    assert_eq!(
                        failures.iter().any(|f| f["kind"] == "well_defined"),
                        !clean,
                        "{report}"
                    );
                }
            }
        }
    }
}
