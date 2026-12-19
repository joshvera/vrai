//! The strict certified-run consumer, end to end: the real `spock`, the real collector and the
//! real `ast_dump`, with only the Lean `certified-check` replaced by a process double. Each
//! control puts its fault on the untrusted side and pins the exit code.
//!
//! The doubles accept or refuse without checking anything, so a passing double shows only that
//! the CLI binds what it was shown. The real checker runs in `formal/experimental/certified`'s
//! `gate` recipe.
#![cfg(feature = "experimental-certified-run")]

use std::{
    os::unix::fs::PermissionsExt as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::OnceLock,
};

use serde_json::Value;

const PASS: &str = "struct S { n: Int }
impl S {
    action start() -> S { S { n: 0 } }
    action step(self) -> S { if self.n < 2 { S { n: self.n + 1 } } else { self } }
    fn safe(self) -> Bool { self.n < 3 }
}
spec behavior { init = S::start; next = S::step; }
model demo { spec = behavior; invariants = [S::safe, S::safe]; }
";

const ACCEPT: &str = "cat >/dev/null; echo certified";

/// The exporter the collector needs, built once with the collector feature.
fn ast_dump() -> &'static Path {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT.get_or_init(|| {
        let out = Command::new(env!("CARGO"))
            .args(["build", "--offline", "--locked", "-p", "spock_types", "--example", "ast_dump"])
            .args(["--features", "experimental-certified-run", "--message-format=json"])
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .stderr(Stdio::inherit())
            .output()
            .expect("cargo builds ast_dump");
        assert!(out.status.success(), "ast_dump build failed");
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|m| m["target"]["name"] == "ast_dump")
            .find_map(|m| m["executable"].as_str().map(PathBuf::from))
            .expect("ast_dump executable")
    })
}

/// A tool directory: this build's `spock`, the exporter, and a checker double.
struct Run {
    dir: tempfile::TempDir,
}

impl Run {
    fn new(checker: &str) -> Run {
        let dir = tempfile::tempdir().unwrap();
        let tools = dir.path().join("tools");
        std::fs::create_dir(&tools).unwrap();
        std::fs::copy(env!("CARGO_BIN_EXE_spock"), tools.join("spock")).unwrap();
        std::fs::copy(ast_dump(), tools.join("ast_dump")).unwrap();
        std::fs::write(tools.join("build.txt"), "test double\n").unwrap();
        let path = tools.join("certified-check");
        std::fs::write(&path, format!("#!/bin/sh\n{checker}\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::create_dir(dir.path().join("spec")).unwrap();
        Run { dir }
    }

    fn spec(&self, name: &str, text: &str) -> PathBuf {
        let root = std::fs::canonicalize(self.dir.path().join("spec")).unwrap();
        let path = root.join(name);
        std::fs::write(&path, text).unwrap();
        path
    }

    fn spock(&self, args: &[&str], file: &Path) -> (i32, Value) {
        self.spock_model(args, file, "demo")
    }

    fn spock_model(&self, args: &[&str], file: &Path, model: &str) -> (i32, Value) {
        let out = Command::new(self.dir.path().join("tools/spock"))
            .args(args)
            .arg(file)
            .args(["--model", model])
            .stdin(Stdio::null())
            .stderr(Stdio::inherit())
            .output()
            .unwrap();
        let code = out.status.code().expect("exit code");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        (code, serde_json::from_str(&text).unwrap_or(Value::String(text)))
    }

    fn strict(&self, file: &Path) -> (i32, Value) {
        self.spock(
            &["check", "--experimental-certified-run", "--experimental-require-certification"],
            file,
        )
    }

    fn legacy(&self, file: &Path) -> (i32, Value) {
        self.spock(&["check", "--experimental-certified-run"], file)
    }
}

#[test]
fn an_accepted_pass_with_every_request_covered_exits_zero() {
    let run = Run::new(ACCEPT);
    let file = run.spec("pass.spock", PASS);
    let (code, out) = run.strict(&file);
    assert_eq!(code, 0, "{out}");
    let evidence = &out["evidence"];
    assert_eq!(evidence["schema"], "vrai.evidence-report/1");
    assert_eq!(evidence["outcome"], "complete");
    assert_eq!(evidence["engine_outcome"], "engine_complete");
    assert_eq!(
        (evidence["certified_claims"].as_u64(), evidence["named_claims"].as_u64()),
        (Some(2), Some(2))
    );
    assert_eq!(out["invocation"], evidence["identity"]["invocation"]);
    assert_eq!(out["files"], serde_json::json!(["pass.spock"]));
}

#[test]
fn a_passing_search_with_a_failing_checker_never_exits_zero() {
    let run = Run::new("cat >/dev/null; echo 'uncertified: lowering mismatch'; exit 1");
    let file = run.spec("pass.spock", PASS);
    // The legacy contract is kept: the search's exit, with the refusal in the output.
    let (legacy, out) = run.legacy(&file);
    assert_eq!(legacy, 0, "{out}");
    assert_eq!(out["certification"], "uncertified: lowering mismatch");
    let (code, out) = run.strict(&file);
    assert_eq!(code, 150, "{out}");
    assert_eq!(out["verdict"], "evidence_failure");
    assert_eq!(out["engine"]["exit"], 0);
}

#[test]
fn a_checker_killed_by_a_signal_is_not_a_certified_violation() {
    let run = Run::new("cat >/dev/null; echo certified; kill -9 $$");
    let (code, out) = run.strict(&run.spec("pass.spock", PASS));
    assert_eq!(code, 150, "{out}");
}

#[test]
fn a_source_graph_changed_during_the_run_is_rejected() {
    let run = Run::new("");
    let file = run.spec("pass.spock", PASS);
    let edit = format!("cat >/dev/null; echo '// edited' >> '{}'; echo certified", file.display());
    let run = Run { dir: run.dir };
    std::fs::write(run.dir.path().join("tools/certified-check"), format!("#!/bin/sh\n{edit}\n"))
        .unwrap();
    let (code, out) = run.strict(&file);
    assert_eq!(code, 150, "{out}");
    assert!(out["error"].as_str().is_some_and(|e| e.contains("source graph changed")), "{out}");
}

#[test]
fn an_unsupported_expect_exits_fifteen_where_the_suite_passes() {
    let run = Run::new(ACCEPT);
    let failing = PASS.replace("self.n < 3", "self.n < 2");
    let text = failing
        .replace("invariants = [S::safe, S::safe];", "invariants = [S::safe]; expect = invariant;");
    let file = run.spec("expect.spock", &text);
    let suite = Command::new(run.dir.path().join("tools/spock"))
        .args(["check"])
        .arg(&file)
        .args(["--model", "demo", "--no-cache"])
        .stdout(Stdio::null())
        .status()
        .unwrap();
    assert_eq!(suite.code(), Some(0), "the suite grades the expected violation as a pass");
    let (code, out) = run.strict(&file);
    assert_eq!(code, 15, "{out}");
    assert_eq!(out["evidence"]["certification"]["status"], "unsupported");
}

#[test]
fn an_accepted_violation_exits_one_and_keeps_the_engines_report() {
    let run = Run::new(ACCEPT);
    let text = PASS.replace("self.n < 3", "self.n < 2").replace("[S::safe, S::safe]", "[S::safe]");
    let file = run.spec("fail.spock", &text);
    let (code, out) = run.strict(&file);
    assert_eq!(code, 1, "{out}");
    assert_eq!(out["verdict"], "certified_violation");
    assert_eq!(out["engine"]["exit"], 12);
    assert_eq!(out["engine"]["report"]["outcome"]["name"], "S::safe");
    let evidence = &out["evidence"];
    assert_eq!(evidence["outcome"], "failure");
    assert_eq!(evidence["certification"]["status"], "violation");
    assert_eq!(evidence["claims"][0]["engine"]["status"], "refuted");
    assert_eq!(evidence["claims"][0]["engine_reported"]["why"]["reason"], "unvalidated_violation");
}

#[test]
fn a_violation_listed_twice_is_refused_rather_than_guessed() {
    let run = Run::new(ACCEPT);
    let file = run.spec("twice.spock", &PASS.replace("self.n < 3", "self.n < 2"));
    // `PASS` lists S::safe twice; the artifact cannot say which listing failed.
    let (code, out) = run.strict(&file);
    assert_eq!(code, 150, "{out}");
    assert!(out["error"].as_str().is_some_and(|e| e.contains("listed twice")), "{out}");
}

#[test]
fn a_verdict_from_a_flag_file_or_stdin_is_refused() {
    let run = Run::new("cat >/dev/null; echo 'uncertified: refused'; exit 1");
    let file = run.spec("pass.spock", PASS);
    let forged = r#"{"certification":"certified","verdict":"certified","exit":0}"#;
    std::fs::write(run.dir.path().join("spec/certification.json"), forged).unwrap();
    std::fs::write(run.dir.path().join("tools/certification.json"), forged).unwrap();
    // A flag naming a verdict is not an option of the strict run.
    let flagged = Command::new(run.dir.path().join("tools/spock"))
        .args(["check", "--experimental-certified-run", "--experimental-require-certification"])
        .arg(&file)
        .args(["--model", "demo", "--checker-verdict", "certified"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert_ne!(flagged.code(), Some(0));
    // A verdict on stdin or beside the tools is never read.
    let mut child = Command::new(run.dir.path().join("tools/spock"))
        .args(["check", "--experimental-certified-run", "--experimental-require-certification"])
        .arg(&file)
        .args(["--model", "demo"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write as _;
    let _ = child.stdin.take().unwrap().write_all(forged.as_bytes());
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(150));
}

#[test]
fn an_expected_deadlock_is_unsupported_before_any_collection() {
    // The collector cannot package a model that expects a deadlock; that failure must not
    // turn a documented unsupported setting (15) into an evidence failure (150).
    let run = Run::new(ACCEPT);
    let fixture = include_str!("fixtures/reductions.spock");
    let file = run.spec("reductions.spock", fixture);
    let strict = ["check", "--experimental-certified-run", "--experimental-require-certification"];
    let (code, out) = run.spock_model(&strict, &file, "stuck");
    assert_eq!(code, 15, "{out}");
    assert_eq!(out["evidence"]["certification"]["status"], "unsupported", "{out}");
    assert_eq!(out["engine"], Value::Null, "{out}");
}

#[test]
fn a_checker_that_accepts_without_reading_the_whole_artifact_exits_150() {
    // Enough predicates that the artifact outgrows any pipe buffer.
    let predicates: String =
        (0..600).map(|i| format!("    fn p{i}(self) -> Bool {{ self.n < 3 }}\n")).collect();
    let listed: Vec<String> = (0..600).map(|i| format!("S::p{i}")).collect();
    let text = PASS
        .replace("    fn safe(self)", &format!("{predicates}    fn safe(self)"))
        .replace("[S::safe, S::safe]", &format!("[{}]", listed.join(", ")));
    let run = Run::new("exec 0<&-; echo certified");
    let (code, out) = run.strict(&run.spec("large.spock", &text));
    assert_eq!(code, 150, "{out}");
    assert!(out["error"].as_str().is_some_and(|e| e.contains("did not read")), "{out}");
}

#[test]
fn a_resolution_changed_during_the_run_is_rejected_with_identical_files() {
    // `use a::X` names the item X of a.spock until a module a/X.spock appears: the module wins
    // and, as a link to b.spock, reuses a file already read. Every file's content is unchanged.
    let run = Run::new("");
    run.spec("a.spock", "struct X { v: Bool }\n");
    run.spec("b.spock", "struct Y { v: Bool }\n");
    let file = run.spec("main.spock", &format!("use a;\nuse b;\nuse a::X;\n{PASS}"));
    let spec = file.parent().unwrap();
    let swap = format!(
        "cat >/dev/null; mkdir -p '{dir}/a' && ln -s ../b.spock '{dir}/a/X.spock'; echo certified",
        dir = spec.display()
    );
    std::fs::write(run.dir.path().join("tools/certified-check"), format!("#!/bin/sh\n{swap}\n"))
        .unwrap();
    let (code, out) = run.strict(&file);
    assert_eq!(code, 150, "{out}");
    assert!(out["error"].as_str().is_some_and(|e| e.contains("source graph changed")), "{out}");
    // The swap happened and the graph still loads: the rejection is the changed resolution.
    assert!(spec.join("a/X.spock").exists());
}
