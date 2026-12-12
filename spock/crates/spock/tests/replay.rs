//! F0024 M1. The host owns the receipt. Only Vrai can publish the directory.
use std::fs::{self, File};
use std::path::Path;
use std::process::{Command, Stdio};

use serde_json::{Value, json};
use tempfile::TempDir;

const CLI: &str = env!("CARGO_BIN_EXE_spock");
const CACHE: &str = include_str!("../../spock_trace/tests/drive/cache.spock");

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn run(mode: &str, capture: bool) -> (TempDir, Value) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    if mode == "imports" {
        fs::create_dir(root.join("lib")).unwrap();
        fs::write(root.join("cache.spock"), format!("use lib::holder;\n{CACHE}")).unwrap();
        fs::write(root.join("lib/holder.spock"), "use shared::B;\nconst C: Int = B;\n").unwrap();
        fs::write(root.join("shared.spock"), "const B: Int = 1;\n").unwrap();
        fs::write(root.join("unused.spock"), "not a source").unwrap();
    } else {
        fs::write(root.join("cache.spock"), CACHE).unwrap();
    }
    fs::write(root.join("replay.py"), include_bytes!("fixtures/replay.py")).unwrap();
    let mut command = Command::new(CLI);
    command.current_dir(root).env_remove("SPOCK_DRIVE_SEED").env_remove("SPOCK_DRIVE_DUMP").args([
        "trace",
        "drive",
        "cache.spock",
        "--model",
        "hook",
        "--seeds",
        "0..10",
        "--steps",
        "12",
        "--max-states",
        "4567",
        "--require-fields",
        "durable,pending",
    ]);
    if capture {
        command.args(["--capture", "sealed"]);
    }
    let mut checker = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(File::create(root.join("checker.stderr")).unwrap())
        .spawn()
        .unwrap();
    let mut adapter = Command::new("python3")
        .current_dir(root)
        .args(["replay.py", mode, if capture { "snapshot" } else { "original" }])
        .stdin(checker.stdout.take().unwrap())
        .stdout(checker.stdin.take().unwrap())
        .stderr(File::create(root.join("adapter.stderr")).unwrap())
        .spawn()
        .unwrap();
    let status = checker.wait().unwrap();
    let adapter_status = adapter.wait().unwrap();
    let stderr = fs::read_to_string(root.join("checker.stderr")).unwrap();
    let received = root.join("received.json");
    let eof = received.exists();
    let done = if eof { read(&received)["done"].take() } else { Value::Null };
    assert!(!root.join("sealed").exists());
    let revision = Command::new("git").args(["rev-parse", "HEAD"]).output().unwrap();
    let revision = String::from_utf8(revision.stdout).unwrap();
    let receipt = json!({
        "done": done, "done_count": usize::from(eof), "eof": eof,
        "checker_exit": status.code(), "adapter_exit": adapter_status.code(),
        "capture": stderr.lines().find_map(|l| l.strip_prefix("capture ")),
        "reset": "cache-empty/1", "reset_ok": eof,
        "checker_revision": revision.trim(), "rust": env!("CARGO_PKG_RUST_VERSION"),
        "driver": {"name":"cache", "source":["replay.py"], "binary":"replay.py"},
        "target":{"repo":"vrai", "revision":revision.trim(), "tree":["replay.py"],
                  "backend":"python", "editable":"replay.py", "binary":"replay.py"},
        "runtime":{"platform":std::env::consts::OS, "dependencies":[], "bug_flag":mode != "good"},
        "mapping":"cache/1", "mapping_sources":["replay.py"], "fields":["durable","pending"]
    });
    fs::write(root.join("receipt.json"), receipt.to_string()).unwrap();
    if let Some(path) = std::env::var_os("REPLAY_EVIDENCE") {
        let path = Path::new(&path).join(format!("{mode}-{capture}"));
        fs::create_dir_all(&path).unwrap();
        for item in fs::read_dir(root).unwrap() {
            let item = item.unwrap();
            if item.path().is_file() {
                fs::copy(item.path(), path.join(item.file_name())).unwrap();
            }
        }
    }
    (dir, receipt)
}

fn finalize(root: &Path, receipt: &Value, expected: i32) -> String {
    fs::write(root.join("receipt.json"), receipt.to_string()).unwrap();
    let result = Command::new(CLI)
        .current_dir(root)
        .args(["trace", "experimental-finalize", "sealed"])
        .stdin(File::open(root.join("receipt.json")).unwrap())
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(expected), "{result:?}");
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn relocated_flush_failure_agrees_with_batch() {
    // Run the same test on pre-capture CLIs. The red is a real 14 with no artifact.
    let help = Command::new(CLI).args(["trace", "drive", "--help"]).output().unwrap();
    let available = String::from_utf8(help.stdout).unwrap().contains("--capture");
    let (dir, receipt) = run("broken", available);
    let root = dir.path();
    assert_eq!(receipt["checker_exit"], 14, "{receipt}");
    assert_eq!(receipt["adapter_exit"], 14);
    let done = &receipt["done"];
    assert_eq!(done["failure"], "conformance");
    let trace = done["trace"].as_str().unwrap();
    assert!(!trace.ends_with('\n'));
    let last: Value = serde_json::from_str(trace.lines().last().unwrap()).unwrap();
    assert_eq!(last["action"], "State::flush");
    assert!(!last["state"]["pending"]["c"].is_null());
    if available {
        let id = finalize(root, &receipt, 0);
        assert_eq!(id.trim().len(), 64);
        assert!(!root.join(".sealed.pending").exists());
        if let Some(path) = std::env::var_os("REPLAY_EVIDENCE") {
            fs::write(Path::new(&path).join("id"), id).unwrap();
        }
    }
    assert!(root.join("sealed/manifest.json").is_file(), "drive exited 14 on flush, no package");
    let moved = tempfile::tempdir().unwrap();
    let package = moved.path().join("moved");
    fs::rename(root.join("sealed"), &package).unwrap();
    dir.close().unwrap();
    let manifest = read(&package.join("manifest.json"));
    assert_eq!(manifest["profile"], "drive-took/1");
    assert_eq!(manifest["campaign"]["max_states"], 4567);
    assert_eq!(manifest["receipt"]["batch_exit"], 14);
    assert_eq!(manifest["files"].as_object().unwrap().len(), 3);
    assert_eq!(read(&package.join("done.json")), *done);
    assert_eq!(fs::read_to_string(package.join("model/cache.spock")).unwrap(), CACHE);
    let report = read(&package.join("report.json"));
    assert_eq!(report["outcome"]["kind"], "diverges");
    assert_eq!(report["outcome"]["line"], trace.lines().count());
    let why = &report["outcome"]["misses"][0]["why"];
    assert_eq!(why["kind"], "differs");
    assert_eq!(why["step"]["action"], "State::flush");
    assert_eq!(why["differences"].as_array().unwrap().len(), 2);
    assert_eq!(manifest["seed"], done["seed"]);
    assert_eq!(manifest["line"], report["outcome"]["line"]);
    assert_eq!(manifest["applies"], done["step"]);
    assert_eq!(manifest["driver"]["alphabet"][1].as_array().unwrap().len(), 7);
    assert_eq!(manifest["coverage"], "aborted");
    assert_eq!(fs::read_dir(&package).unwrap().count(), 4);
    fs::write(moved.path().join("trace.jsonl"), trace).unwrap();
    let batch = Command::new(CLI)
        .current_dir(&package)
        .args([
            "trace",
            "check",
            "model/cache.spock",
            "../trace.jsonl",
            "--model",
            "hook",
            "--max-states",
            "4567",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(batch.status.code(), Some(14), "{batch:?}");
    let checked: Value = serde_json::from_slice(&batch.stdout).unwrap();
    assert_eq!(checked["outcome"], report["outcome"]);
    if let Some(path) = std::env::var_os("REPLAY_EVIDENCE") {
        fs::write(Path::new(&path).join("batch.json"), batch.stdout).unwrap();
        fs::rename(package, Path::new(&path).join("sealed")).unwrap();
    }
}

#[test]
fn no_capture_without_opt_in_or_on_success() {
    for (mode, capture, status) in [("broken", false, 14), ("good", true, 0)] {
        let (dir, receipt) = run(mode, capture);
        assert_eq!(receipt["checker_exit"], status, "{receipt}");
        assert_eq!(receipt["adapter_exit"], status);
        assert!(!dir.path().join(".sealed.pending").exists());
        if capture {
            assert_eq!(receipt["done"]["steps"], 120);
        }
    }
}

#[test]
fn incomplete_delivery_or_invalid_observation_never_publishes() {
    for (mode, exit) in [
        ("kill", 14),
        ("pipe", 150),
        ("omit", 150),
        ("duplicate", 150),
        ("refused", 150),
        ("saw", 150),
    ] {
        let (dir, receipt) = run(mode, true);
        assert_eq!(receipt["checker_exit"], exit, "{mode}: {receipt}");
        if mode == "kill" {
            assert!(dir.path().join(".sealed.pending").is_file());
            assert!(receipt["adapter_exit"].is_null());
        } else {
            assert!(!dir.path().join(".sealed.pending").exists());
        }
        finalize(dir.path(), &receipt, 150);
        assert!(!dir.path().join("sealed").exists());
    }
}

#[test]
fn host_must_confirm_the_same_done_and_successful_delivery() {
    let (dir, receipt) = run("changed", true);
    assert_eq!(receipt["checker_exit"], 14);
    for key in ["done", "checker_exit", "adapter_exit", "done_count", "eof", "reset_ok", "capture"]
    {
        let mut bad = receipt.clone();
        match key {
            "done" => bad[key]["message"] = json!("substituted"),
            "capture" => bad[key] = json!("0".repeat(64)),
            "reset_ok" | "eof" => bad[key] = json!(false),
            _ => bad[key] = json!(2),
        }
        finalize(dir.path(), &bad, 150);
        assert!(!dir.path().join("sealed").exists(), "{key}");
    }
}

#[test]
fn snapshots_imports_and_item_fallback_only_once_and_never_overwrites() {
    let (dir, receipt) = run("imports", true);
    let root = dir.path();
    assert_eq!(receipt["checker_exit"], 14, "{receipt}");
    fs::remove_dir_all(root.join("lib")).unwrap();
    fs::remove_file(root.join("shared.spock")).unwrap();
    finalize(root, &receipt, 0);
    let sealed = root.join("sealed");
    let manifest = read(&sealed.join("manifest.json"));
    assert_eq!(
        manifest["imports"],
        json!([
            ["model/cache.spock", 0, "model/lib/holder.spock"],
            ["model/lib/holder.spock", 0, "model/shared.spock"]
        ])
    );
    assert_eq!(manifest["files"].as_object().unwrap().len(), 5);
    assert!(!sealed.join("model/unused.spock").exists());
    assert_eq!(
        fs::read_to_string(sealed.join("model/shared.spock")).unwrap(),
        "const B: Int = 1;\n"
    );
    finalize(root, &receipt, 150);
    assert_eq!(read(&sealed.join("manifest.json")), manifest);
}

#[test]
fn a_late_inventory_failure_leaves_no_partial_directory() {
    let (dir, mut receipt) = run("inventory", true);
    let root = dir.path();
    assert_eq!(receipt["checker_exit"], 14);
    receipt["mapping_sources"] = json!(["missing.py"]);
    let before = fs::read_dir(root).unwrap().count();
    finalize(root, &receipt, 150);
    assert_eq!(fs::read_dir(root).unwrap().count(), before);
    assert!(!root.join("sealed").exists());
}

#[cfg(unix)]
#[test]
fn an_unsafe_module_must_not_silently_become_an_item_import() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("cache.spock"), format!("use shared::B;\n{CACHE}")).unwrap();
    fs::write(root.join("shared.spock"), "const B: Int = 1;\n").unwrap();
    fs::create_dir(root.join("shared")).unwrap();
    std::os::unix::fs::symlink("../shared.spock", root.join("shared/B.spock")).unwrap();
    let output = Command::new(CLI)
        .current_dir(root)
        .args(["trace", "drive", "cache.spock", "--model", "hook", "--capture", "sealed"])
        .env_remove("SPOCK_DRIVE_SEED")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(150));
    assert!(output.stdout.is_empty(), "unexpected handshake after a linked module was ignored");
    assert!(!root.join("sealed").exists());
}
