//! The upstream-compatible profile marks every command that loads a model as unverified.
#![cfg(feature = "experimental-compat-profile")]

use std::{path::Path, process::Command};

const WARNING: &str = "experimental upstream-compatible profile";

fn stderr_of(args: &[&str]) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cache = tempfile::tempdir().expect("a temporary directory");
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .env("SPOCK_CACHE_DIR", cache.path())
        .args(args)
        .output()
        .expect("spock runs");
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn check_warns_that_execution_is_unverified() {
    let stderr = stderr_of(&[
        "check",
        "--no-cache",
        "--ignore-expect",
        "--json",
        "--model",
        "unchecked_discount",
        "examples/order_pipeline.spock",
    ]);
    assert!(stderr.contains(WARNING) && stderr.contains("unverified"), "{stderr}");
}

#[test]
fn walk_warns_that_execution_is_unverified() {
    let stderr = stderr_of(&[
        "walk",
        "examples/order_pipeline.spock",
        "--model",
        "unchecked_discount",
        "--seed",
        "1",
        "--steps",
        "1",
        "--uniform",
        "--json",
    ]);
    assert!(stderr.contains(WARNING) && stderr.contains("unverified"), "{stderr}");
}

#[test]
fn the_warning_prints_once() {
    let stderr = stderr_of(&[
        "check",
        "--no-cache",
        "--ignore-expect",
        "--model",
        "validated_orders",
        "examples/order_pipeline.spock",
    ]);
    assert_eq!(stderr.matches(WARNING).count(), 1, "{stderr}");
}
