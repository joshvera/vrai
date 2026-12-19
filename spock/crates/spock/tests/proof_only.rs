//! CLI decisions that must precede search and verifier launch.
#![cfg(feature = "experimental-certified-run")]

use serde_json::Value;
use std::process::Command;

fn check(options: &[&str], expected: i32) -> Value {
    let source = std::fs::canonicalize("../../specs/lost_update.spock").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let cli = dir.path().join("spock");
    std::fs::copy(env!("CARGO_BIN_EXE_spock"), &cli).unwrap();
    let out = Command::new(cli)
        .arg("check")
        .arg(source)
        .args(["--model", "two_procs"])
        .args(options)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(expected), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

#[test]
fn pinned_replay_without_a_witness_cannot_fall_back_to_search() {
    let out = check(&["--experimental-certify=replay"], 15);
    assert_eq!(out["evidence"]["policy"], "proof_only");
    assert_eq!(out["evidence"]["engine"], "not_run");
    assert_eq!(out["evidence"]["conclusion"]["status"], "unsupported");
    assert_eq!(out["evidence"]["conclusion"]["reason"], "replay requires --witness");
    assert_eq!(out["evidence"]["claims"].as_array().unwrap().len(), 1);
    assert_eq!(out["evidence"]["identity"]["model"]["binding"]["model"], "two_procs");
}

#[test]
fn default_strategy_needs_a_real_verifier_and_a_fresh_request() {
    let first = check(&["--experimental-certify"], 150);
    let second = check(&["--experimental-certify"], 150);
    assert_eq!(first["verdict"], "evidence_failure");
    assert_eq!(first["strategy"], "finite");
    assert!(first["evidence"].is_null());
    assert_ne!(first["invocation"], second["invocation"]);
}

#[test]
fn a_search_setting_cannot_be_silently_discarded() {
    let out = check(&["--experimental-certify", "--coi"], 15);
    assert_eq!(out["evidence"]["conclusion"]["status"], "unsupported");
    assert!(out["evidence"]["conclusion"]["reason"].as_str().unwrap().contains("coi"));
}

#[test]
fn incompatible_family_never_shrinks_to_one_instance() {
    let out = check(&["--experimental-certify=finite", "--family", "Proc"], 15);
    assert_eq!(out["evidence"]["domain"]["positive_atoms"]["carrier"], "Proc");
    assert_eq!(out["evidence"]["conclusion"]["reason"], "fixed strategy cannot certify a family");
    let out = check(&["--experimental-certify=parametric"], 15);
    assert_eq!(out["evidence"]["conclusion"]["reason"], "parametric requires --family");
}

#[test]
fn pinned_search_cannot_ignore_a_witness_or_replace_the_limit() {
    let out = check(&["--experimental-certify=finite", "--witness", "missing"], 15);
    assert_eq!(out["evidence"]["conclusion"]["reason"], "only replay accepts --witness");
    let out = check(&["--experimental-certify", "--max-distinct", "1025"], 15);
    assert_eq!(out["limits"]["states"], 1025);
    assert_eq!(out["evidence"]["conclusion"]["status"], "unsupported");
}

#[test]
fn strict_and_proof_only_are_exclusive() {
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .args([
            "check",
            "--experimental-certify",
            "--experimental-certified-run",
            "--experimental-require-certification",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot be used with"));
}
