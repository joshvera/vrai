//! F0026 step 1. The differential feeds the parser graph, including Rust-rejected
//! models, to Surface. A parser error cannot satisfy a rejection control.
use std::process::{Command, Output};

const COUNTER: &str = include_str!("fixtures/contracts/counter.spock");
const FLAG: &str = "--experimental-contract-feasibility";
const TRIPLE: &str = "(bump, room, raised)";

fn check(source: &str, args: &[&str], code: i32, expected: &str) -> String {
    spock_syntax::parse(source).expect("control must parse");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("counter.spock");
    std::fs::write(&path, source).unwrap();
    let verify = |who: &str, out: Output| {
        let stdout = String::from_utf8(out.stdout).unwrap();
        let text = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code(), Some(code), "{who}: {text}\n{source}");
        assert!(text.contains(expected), "{who}: expected {expected:?} in {text}");
        stdout
    };
    let rust = verify(
        "Rust",
        Command::new(env!("CARGO_BIN_EXE_spock"))
            .args(["check", "--model", "counter"])
            .args(args)
            .arg(&path)
            .output()
            .unwrap(),
    );
    if let Some(surface) = std::env::var_os("CONTRACT_SURFACE") {
        let dump =
            Command::new(std::env::var_os("CONTRACT_DUMP").unwrap()).arg(path).output().unwrap();
        assert!(dump.status.success());
        let graph = dir.path().join("graph.jsonl");
        std::fs::write(&graph, dump.stdout).unwrap();
        let lean = verify(
            "Lean",
            Command::new(surface)
                .arg("contracts")
                .arg(graph)
                .arg("counter")
                .args(args)
                .output()
                .unwrap(),
        );
        if code != 150 || expected.starts_with("evaluation error") {
            assert_eq!(rust, lean, "different feasibility evidence");
        }
    }
    rust
}

#[test]
fn counts_and_witnesses_agree_for_inferred_and_explicit_bytes() {
    for (predicate, evidence) in
        [("x < 255", "admitted=255 witness=0"), ("x == 254", "admitted=1 witness=254")]
    {
        let source = COUNTER.replace("x < 255", predicate);
        let expected = format!("counter (bump, room, raised) feasible checked=256 {evidence}\n");
        let explicit =
            source.replace(predicate, &format!("{predicate}u8")).replace("x + 1", "x + 1u8");
        for model in [&source, &explicit] {
            assert_eq!(check(model, &[FLAG], 0, &expected), expected);
        }
    }
}

#[test]
fn breaking_contradiction_requires_exhaustion() {
    let source = COUNTER.replace("x < 255", "x < 3 && x >= 3");
    check(&source, &[FLAG], 1, "empty checked=256 admitted=0 witness=none");
}

#[test]
fn breaking_truncation_and_undefined_inputs_never_prove_empty() {
    let singleton = COUNTER.replace("x < 255", "x == 254");
    check(
        &singleton,
        &[FLAG, "--contract-limit", "100"],
        20,
        "unknown checked=100 admitted=0 witness=none",
    );
    for predicate in ["x + 1 == 0", "x + 1 > 0"] {
        check(&COUNTER.replace("x < 255", predicate), &[FLAG], 150, "evaluation error input=255");
    }
    check(
        &COUNTER.replace("x < 255", "x < 255 && x + 1 > x"),
        &[FLAG],
        0,
        "admitted=255 witness=0",
    );
}

#[test]
fn breaking_partial_search_with_a_witness_still_owes_definedness() {
    check(
        &COUNTER.replace("x < 255", "x == 0"),
        &[FLAG, "--contract-limit", "100"],
        20,
        "unknown checked=100 admitted=1 witness=0",
    );
}

#[test]
fn breaking_malformed_requests_are_rejected_during_typing() {
    for (from, to, message) in [
        (TRIPLE, "", "nonempty"),
        (TRIPLE, "(bump, room)", "triple"),
        (TRIPLE, "(bump, room, raised), (bump, room, raised)", "duplicate"),
        (TRIPLE, "(bump, raised, room)", "admission"),
        (TRIPLE, "(bump, room, room)", "promise"),
        (TRIPLE, "(bump, State::next, raised)", "pure function"),
        (TRIPLE, "(bump, missing, raised)", "no function missing"),
        ("x < 255", "x < 256", "does not fit in u8"),
        ("x < 255", "x < 256u8", "does not fit in u8"),
        ("x < 255", "true || x < 256u8", "does not fit in u8"),
        ("y == x + 1", "y == x + 256u8", "does not fit in u8"),
        ("y: u8) -> Bool { y == x + 1", "y: Bool) -> Bool { y", "promise"),
    ] {
        check(&COUNTER.replace(from, to), &[FLAG], 150, message);
    }
}

#[test]
fn breaking_unflagged_setting_is_rejected() {
    check(COUNTER, &[], 150, FLAG);
}

#[test]
fn inherited_requests_check_each_subject_without_checking_promises() {
    let source = COUNTER
        .replace("model counter {", "model base {")
        .replace(TRIPLE, "(bump, room, raised), (other, never, raised)")
        .replace("y == x + 1", "false");
    let source = format!(
        "{source}
fn other(x: u8) -> u8 {{ x }}
fn never(x: u8) -> Bool {{ false }}
model counter {{ ..base; }}"
    );
    let out = check(&source, &[FLAG], 1, "counter (other, never, raised) empty checked=256");
    assert!(out.contains("counter (bump, room, raised) feasible checked=256"));
}

#[test]
fn ordinary_counter_keeps_its_search() {
    let source = COUNTER.replace("contracts = [(bump, room, raised)];", "");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("counter.spock");
    std::fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .args(["check", "--no-cache"])
        .arg(path)
        .output()
        .unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{out:?}", out = out.stderr);
    assert!(text.contains("128 distinct states") && !text.contains("feasible"), "{text}");
}

#[test]
fn checked_and_explicit_arithmetic_and_short_circuiting() {
    for (predicate, evidence) in [
        ("x.wrapping_add(1) == 0", "admitted=1 witness=255"),
        ("x.saturating_add(1) == 255", "admitted=2 witness=254"),
        ("x == 0 || x / x == 1", "admitted=256 witness=0"),
        ("if x == 0 { false } else { x - 1 == 0 }", "admitted=1 witness=1"),
    ] {
        check(&COUNTER.replace("x < 255", predicate), &[FLAG], 0, evidence);
    }
}

#[test]
fn breaking_false_model_assumption_blocks_admission() {
    let source = COUNTER
        .replace("x < 255", "x == TARGET")
        .replace("contracts =", "const TARGET = 254; assumptions = [allowed]; contracts =");
    let source = format!("const TARGET: u8; fn allowed() -> Bool {{ TARGET == 254 }}\n{source}");
    check(&source, &[FLAG], 0, "admitted=1 witness=254");
    check(
        &source.replace("TARGET = 254", "TARGET = 253"),
        &[FLAG],
        150,
        "cannot establish model assumption allowed",
    );
}
