//! Single-model checks bypass the suite runner. Exercise their memory routing and view refusals.

use std::fs;
use std::process::{Command, Output};

use serde_json::Value;
use spock_ir::Program;
use tempfile::TempDir;

const SPEC: &str = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State {
        require self.x < 2;
        if self.x == 0 { State { x: 1 } } else { State { x: 2 } }
    }
    action next(self) -> State { self.step() }
    fn identity(self) -> State { self }
}
spec target { init = State::init; next = State::next; }
model base { init = State::init; next = State::next; deadlock = false; }
model refined { ..base; refines = [target via State::identity]; }
"#;

const ARMS: &[&str] = &["--arms", "--json"];
const GUARDS: &[&str] = &["--cover", "guards", "--json"];
const WALK: &[&str] = &["--cover", "guards", "--walk-seed", "7", "--walk-steps", "4", "--json"];
const CERT: &[&str] = &["--certificate", "cert.json"];

fn fixture() -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("model.spock"), SPEC).unwrap();
    dir
}

fn check(dir: &TempDir, model: &str, args: &[&str], limit: Option<&str>, exit: i32) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    cmd.current_dir(dir.path())
        .env_remove("SPOCK_MAX_MEMORY")
        .env("SPOCK_VM", "1")
        .env("NO_COLOR", "1")
        .args(["check", "--local", "--no-cache", "--no-config", "--workers", "1"])
        .args(["model.spock", "--model", model])
        .args(args);
    if let Some(size) = limit {
        cmd.args(["--max-memory", size]);
    }
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(exit), "{cmd:?} returned {out:?}");
    out
}

fn report(dir: &TempDir, args: &[&str], limit: Option<&str>, exit: i32) -> Value {
    let out = check(dir, "base", args, limit, exit);
    let value: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(value["model"], "base");
    value
}

#[test]
fn uncapped_checks_reach_the_requested_search() {
    let dir = fixture();
    let arms = report(&dir, ARMS, None, 0);
    assert_eq!(arms["outcome"]["kind"], "ok");
    assert_eq!(arms["distinct"], 3);
    assert_eq!(arms["arms"].as_array().unwrap().len(), 2);

    let guards = report(&dir, GUARDS, None, 0);
    assert_eq!(guards["outcome"]["kind"], "ok");
    assert_eq!(guards["distinct"], 3);
    assert_eq!(guards["coverage"]["guards"][0]["status"], "reached");

    let walk = report(&dir, WALK, None, 0);
    assert_eq!(walk["outcome"]["kind"], "ok");
    assert_eq!(walk["walk"]["seed"], 7);

    check(&dir, "refined", CERT, None, 0);
    let cert: Value =
        serde_json::from_slice(&fs::read(dir.path().join("cert.json")).unwrap()).unwrap();
    assert_eq!(cert["model"], "refined");
    assert_eq!(cert["certificate"]["nodes"].as_array().unwrap().len(), 3);
}

// On hosts with process memory probes even this tiny model exceeds a one-byte budget.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn one_byte_stops_searches_without_publishing_a_certificate() {
    let dir = fixture();
    for args in [ARMS, GUARDS, WALK] {
        let value = report(&dir, args, Some("1"), 150);
        let outcome = &value["outcome"];
        assert_eq!(outcome["kind"], "error", "{args:?}");
        assert_eq!(outcome["cause"], "limit", "{args:?}");
        assert_eq!(outcome["message"], "Out of available memory", "{args:?}");
    }

    let out = check(&dir, "refined", CERT, Some("1"), 150);
    assert!(String::from_utf8_lossy(&out.stdout).contains("Out of available memory"), "{out:?}");
    assert!(!dir.path().join("cert.json").try_exists().unwrap());
}

#[test]
fn invalid_limits_are_option_errors_before_search() {
    let dir = fixture();
    for args in [ARMS, GUARDS, WALK] {
        let out = check(&dir, "base", args, Some("0"), 150);
        assert!(out.stdout.is_empty(), "{out:?}");
        let error: Value = serde_json::from_slice(&out.stderr).unwrap();
        assert_eq!(error["kind"], "error");
        assert_eq!(error["message"], "memory size `0` must be positive");
    }

    let out = check(&dir, "refined", CERT, Some("1bogus"), 150);
    assert!(out.stdout.is_empty(), "{out:?}");
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(error.contains("invalid --max-memory: unknown memory unit `bogus`"), "{error}");
    assert!(!dir.path().join("cert.json").try_exists().unwrap());
}

#[test]
fn ir_export_checks_nothing_even_with_a_one_byte_budget() {
    let dir = fixture();
    let export = |path: &str, limit| {
        check(&dir, "refined", &["--ir-json", path], limit, 0);
        serde_json::from_slice::<Program>(&fs::read(dir.path().join(path)).unwrap()).unwrap()
    };
    let program = export("capped.json", Some("1"));
    assert_eq!(program.model.name, "refined");
    assert_eq!(program.model.refinements.len(), 1);
    assert_eq!(export("uncapped.json", None), program);
}

#[test]
fn full_search_reports_refuse_views_before_publishing_a_verdict() {
    let dir = fixture();
    fs::write(dir.path().join("model.spock"), include_str!("fixtures/unchecked_refusals.spock"))
        .unwrap();
    for args in [ARMS, GUARDS] {
        for (model, reason) in [
            ("live_view", "doesn't check views"),
            ("past_live_view", "symmetry and views can merge"),
        ] {
            let out = check(&dir, model, args, None, 150);
            let v: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(v["model"], model);
            assert_eq!(v["outcome"]["kind"], "error");
            assert!(v["outcome"]["message"].as_str().unwrap().contains(reason), "{v}");
            assert_eq!(v["distinct"], 0);
            assert!(v.get("coverage").is_none(), "{v}");
            if model == "past_live_view" && args == ARMS {
                assert_eq!(v["arms"], serde_json::json!([]));
            } else {
                assert!(v.get("arms").is_none(), "{v}");
            }
        }
    }
    // A seeded walk reports only the sampled path.
    let out = check(&dir, "live_view", WALK, None, 0);
    let walk: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(walk["walk"]["seed"], 7);
}

#[test]
fn certificate_refuses_views_before_printing_the_check() {
    let dir = fixture();
    fs::write(
        dir.path().join("model.spock"),
        SPEC.replace("..base;", "..base; view = State::identity;"),
    )
    .unwrap();
    let out = check(&dir, "refined", CERT, None, 150);
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("doesn't check views"), "{out:?}");
    assert!(!dir.path().join("cert.json").exists());
}
