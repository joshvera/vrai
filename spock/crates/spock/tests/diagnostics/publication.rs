use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::{LIB, MODEL};

#[derive(Debug, Deserialize)]
struct Receipt {
    schema: String,
    invocation: String,
    path: String,
    suite_exit: u8,
    #[serde(flatten)]
    outcome: Outcome,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
enum Outcome {
    Published { sha256: String, findings: usize, reports: Vec<Report> },
    Failed { error: String },
}

#[derive(Debug, Deserialize)]
struct Report {
    graph: Option<String>,
    files: Option<std::collections::BTreeMap<String, String>>,
    status: String,
    sha256: String,
    raw_exit: u8,
}

pub(super) fn assert_empty(out: &Output, path: &str, status: &str) {
    let r = receipt(out, path, out.status.code().unwrap() as u8);
    let Outcome::Published { sha256, findings, reports } = r.outcome else { panic!("{r:?}") };
    assert_eq!(findings, 0);
    assert_eq!(sha256, format!("{:x}", Sha256::digest([])));
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].status, status);
    assert_eq!(reports[0].graph.is_some(), status != "execution_failed");
}

fn fixture() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let expected = MODEL.replace(" }", " expect = invariant(State::ok); }");
    fs::write(dir.path().join("main.spock"), format!("{LIB}\n{expected}")).unwrap();
    dir
}

fn check(dir: &Path, path: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    cmd.current_dir(dir).args([
        "check",
        "--json",
        "--no-cache",
        "main.spock",
        "--diagnostics-json",
        path,
    ]);
    cmd
}

fn receipt(out: &Output, path: &str, suite_exit: u8) -> Receipt {
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    let r: Receipt = serde_json::from_str(stderr.lines().last().unwrap_or_default())
        .unwrap_or_else(|e| panic!("missing publication outcome: {e}: {stderr}"));
    assert_eq!(r.schema, "vrai.diagnostics-publication/1");
    assert_eq!(r.path, path);
    assert_eq!(r.invocation.len(), 64);
    assert_eq!(r.suite_exit, suite_exit);
    r
}

fn assert_failed(out: &Output, path: &str, suite_exit: u8) {
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["passed"], suite_exit == 0);
    assert!(!report["trace"].as_array().unwrap().is_empty());
    assert_eq!(out.status.code(), Some(150), "publication failure went unnoticed");
    let r = receipt(out, path, suite_exit);
    assert!(matches!(r.outcome, Outcome::Failed { error } if !error.is_empty()));
}

#[test]
fn stale_output_is_never_reused_or_overwritten() {
    let dir = fixture();
    let path = dir.path().join("out.jsonl");
    let first = check(dir.path(), "out.jsonl").output().unwrap();
    assert!(first.status.success());
    let stale = fs::read(&path).unwrap();
    assert!(!stale.is_empty());
    let out = check(dir.path(), "out.jsonl").output().unwrap();
    assert_eq!(fs::read(path).unwrap(), stale);
    assert_failed(&out, "out.jsonl", 0);
    assert_ne!(
        receipt(&first, "out.jsonl", 0).invocation,
        receipt(&out, "out.jsonl", 0).invocation
    );
}

#[test]
fn truncated_output_is_never_reused_or_overwritten() {
    let dir = fixture();
    let path = dir.path().join("out.jsonl");
    fs::write(&path, br#"{"version":1,"code":"check.inva"#).unwrap();
    let before = fs::read(&path).unwrap();
    let out = check(dir.path(), "out.jsonl").output().unwrap();
    assert_eq!(fs::read(path).unwrap(), before);
    assert_failed(&out, "out.jsonl", 0);
}

#[test]
fn unwritable_destination_retains_raw_verdict_and_trace() {
    let dir = fixture();
    // A regular file as parent fails even for a privileged test runner.
    let path = "main.spock/out.jsonl";
    let out = check(dir.path(), path).arg("--ignore-expect").output().unwrap();
    assert_failed(&out, path, 12);
}

#[cfg(unix)]
#[test]
fn interrupted_write_never_exposes_a_partial_artifact() {
    use std::os::unix::process::CommandExt;

    let dir = fixture();
    let mut cmd = check(dir.path(), "out.jsonl");
    // Force an actual short write followed by EFBIG. The pipes carrying verdict
    // and receipt are unaffected. Only async-signal-safe calls run after fork.
    unsafe {
        cmd.pre_exec(|| {
            let limit = libc::rlimit { rlim_cur: 64, rlim_max: 64 };
            if libc::signal(libc::SIGXFSZ, libc::SIG_IGN) == libc::SIG_ERR
                || libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0
            {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let out = cmd.output().unwrap();
    assert!(!dir.path().join("out.jsonl").exists(), "partial diagnostics became visible");
    assert_failed(&out, "out.jsonl", 0);
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn published_outcome_binds_the_complete_file_to_this_invocation() {
    let dir = fixture();
    let out = check(dir.path(), "out.jsonl").output().unwrap();
    assert!(out.status.success());
    let bytes = fs::read(dir.path().join("out.jsonl")).unwrap();
    let r = receipt(&out, "out.jsonl", 0);
    let Outcome::Published { sha256, findings, reports } = r.outcome else { panic!("{r:?}") };
    assert_eq!(findings, 1);
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].status, "findings");
    assert_eq!(reports[0].raw_exit, 12);
    assert_eq!(
        reports[0].sha256,
        format!("{:x}", Sha256::digest(out.stdout.strip_suffix(b"\n").unwrap()))
    );
    assert_eq!(sha256, format!("{:x}", Sha256::digest(&bytes)));
    let d: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(d["invocation"], r.invocation);
    assert_eq!(d["report_index"], 0);
    assert_eq!(d["source"]["graph"], reports[0].graph.as_ref().unwrap().as_str());
    assert_eq!(
        d["source"]["files"]["main.spock"],
        reports[0].files.as_ref().unwrap()["main.spock"]
    );
    assert_eq!(d["evidence"][0]["sha256"], reports[0].sha256);
}

#[test]
fn selection_failure_reports_no_publication() {
    let dir = fixture();
    let out = check(dir.path(), "out.jsonl").args(["--model", "absent"]).output().unwrap();
    assert_eq!(out.status.code(), Some(150));
    assert!(out.stdout.is_empty());
    assert!(!dir.path().join("out.jsonl").exists());
    assert!(matches!(receipt(&out, "out.jsonl", 150).outcome, Outcome::Failed { .. }));
}

#[test]
fn repaired_invariant_and_overflow_bound_publish_success() {
    // A guarded increment is finite and has no overflowing transition.
    let dir = tempfile::tempdir().unwrap();
    let repaired = LIB.replace("self.x > 0", "self.x >= 0").replace(
        "Self { ..self, x: self.x + 1 }",
        "if self.x < 2 { Self { ..self, x: self.x + 1 } } else { self }",
    );
    // Prove does not discharge deadlock. Ask only for the obligations it can establish.
    let model = MODEL.replace(" }", " deadlock = false; }");
    fs::write(dir.path().join("main.spock"), format!("{repaired}\n{model}")).unwrap();
    for mode in ["check", "prove"] {
        if mode == "prove" && Command::new("z3").arg("--version").output().is_err() {
            continue;
        }
        let path = format!("{mode}.jsonl");
        let run = |extra: &[&str]| {
            let out = Command::new(env!("CARGO_BIN_EXE_spock"))
                .current_dir(dir.path())
                .args([mode, "--json", "--no-cache", "main.spock"])
                .args(extra)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            let mut report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            report.as_object_mut().unwrap().remove("seconds");
            (out, report)
        };
        let (_, ordinary) = run(&[]);
        let (out, report) = run(&["--diagnostics-json", &path]);
        assert_eq!(report, ordinary);
        assert_empty(&out, &path, "success");
        assert!(fs::read(dir.path().join(path)).unwrap().is_empty());
    }
}

#[test]
fn only_the_winner_of_a_publication_race_can_claim_the_file() {
    let dir = fixture();
    let mut run = check(dir.path(), "out.jsonl");
    let other = std::thread::spawn(move || run.output().unwrap());
    let first = check(dir.path(), "out.jsonl").output().unwrap();
    let second = other.join().unwrap();
    let (winner, loser) = if first.status.success() { (first, second) } else { (second, first) };
    assert!(winner.status.success());
    assert_failed(&loser, "out.jsonl", 0);
    let bytes = fs::read(dir.path().join("out.jsonl")).unwrap();
    let winning = receipt(&winner, "out.jsonl", 0);
    let Outcome::Published { sha256, .. } = winning.outcome else { panic!("{winning:?}") };
    assert_eq!(sha256, format!("{:x}", Sha256::digest(&bytes)));
    let d: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(d["invocation"], winning.invocation);
    assert_ne!(d["invocation"], receipt(&loser, "out.jsonl", 0).invocation);
}
