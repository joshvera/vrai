//! F0024 M1. The host owns the receipt. Only Vrai can publish the directory.
use std::fs::{self, File};
use std::path::Path;
use std::process::{Command, Stdio};

use serde_json::{Value, json};
use tempfile::TempDir;

fn cli() -> std::ffi::OsString {
    std::env::var_os("REPLAY_TEST_CLI").unwrap_or_else(|| env!("CARGO_BIN_EXE_spock").into())
}
const CACHE: &str = include_str!("../../spock_trace/tests/drive/cache.spock");

// Portable projection fixture. The replay-m1-tally recipe also runs these controls
// against the demo's actual sync.spock, including inherited definitions.
const TALLY: &str = r#"
type Device = 0..2;
type Count = 0..=3;
type Update = 1..=3;
struct Tally { total: Int, counts: Seq<Count> }
struct Lossy { pending: Set<(Device, Update)> }
struct State {
    store: Tally, net: Lossy, local: Seq<Count>, sent: Seq<Count>,
    ack: Seq<Count>, display: Seq<Int>,
}
impl State {
    action init() -> State {
        State { store: Tally { total: 0, counts: [0,0] }, net: Lossy { pending: {} },
                local: [0,0], sent: [0,0], ack: [0,0], display: [0,0] }
    }
    action submit(self, d: Device, c: Count) -> State { self }
    action submissions(self) -> State { any d: Device, c: Count { self.submit(d,c) } }
    action increment(self, d: Device) -> State { self }
    action send(self, d: Device) -> State { self }
    action retry(self, d: Device) -> State { self }
    action refresh(self, d: Device) -> State { self }
    action deliver(self, d: Device, c: Update) -> State { self }
    action drop(self, d: Device, c: Update) -> State { self }
    action next(self) -> State {
        any d: Device {
            self.increment(d), self.send(d), self.retry(d), self.refresh(d),
            any c: Update { self.deliver(d,c), self.drop(d,c) },
        }
    }
    fn exact_tally(self) -> Bool { self.store.total == 0 }
    fn consistent_clients(self) -> Bool { self.ack == self.sent }
    fn display_never_falls(self) -> Bool { self.display == [0,0] }
}
model server { init = State::init; next = State::submissions; invariants = [State::exact_tally]; }
model system {
    init = State::init; next = State::next;
    invariants = [State::exact_tally, State::consistent_clients, State::display_never_falls];
}
"#;

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn run(mode: &str, capture: bool) -> (TempDir, Value) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let tally = mode.starts_with("tally-");
    let model = if mode == "tally-server" {
        "server"
    } else if tally {
        "system"
    } else {
        "hook"
    };
    if tally {
        let mut source = std::env::var_os("REPLAY_TALLY_MODEL")
            .map(|p| fs::read_to_string(p).unwrap())
            .unwrap_or_else(|| TALLY.into());
        if mode == "tally-wrong-actions" {
            source = source.replace("refresh(", "other(");
        }
        fs::write(root.join("cache.spock"), source).unwrap();
    } else if matches!(mode, "safety" | "liveness") {
        let op = if mode == "safety" { "always" } else { "eventually" };
        let source = CACHE.replace("impl State {", &format!(
            "impl State {{ fn tracked() -> Temporal {{ {op}(fn(s: State) {{ s.durable == s.durable }}) }}"))
            .replace("model hook {", "model hook { properties = [State::tracked];");
        fs::write(root.join("cache.spock"), source).unwrap();
    } else if mode == "imports" {
        fs::create_dir(root.join("lib")).unwrap();
        fs::write(root.join("cache.spock"), format!("use lib::holder;\n{CACHE}")).unwrap();
        fs::write(root.join("lib/holder.spock"), "use shared::B;\nconst C: Int = B;\n").unwrap();
        fs::write(root.join("shared.spock"), "const B: Int = 1;\n").unwrap();
        fs::write(root.join("unused.spock"), "not a source").unwrap();
    } else {
        fs::write(root.join("cache.spock"), CACHE).unwrap();
    }
    fs::write(root.join("replay.py"), include_bytes!("fixtures/replay.py")).unwrap();
    let mut command = Command::new(cli());
    command.current_dir(root).env_remove("SPOCK_DRIVE_SEED").env_remove("SPOCK_DRIVE_DUMP").args([
        "trace",
        "drive",
        "cache.spock",
        "--model",
        model,
        "--seeds",
        if tally { "867" } else { "0..10" },
        "--steps",
        "12",
        "--max-states",
        "4567",
    ]);
    if !tally {
        command.args(["--require-fields", "durable,pending"]);
    } else if mode == "tally-server" {
        command.args(["--require-fields", "store"]);
    }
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
    let revision = Command::new("git").args(["rev-parse", "HEAD"]).output().ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .filter(|s| s.len() == 40)
        .unwrap_or_else(|| "0".repeat(40));
    let mut receipt = json!({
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
    if tally {
        receipt["reset"] = json!("tally-zero/1");
        if matches!(mode, "tally-system" | "tally-wrong-actions") {
            receipt["mapping"] = json!("tally-system/1");
            receipt["fields"] = json!([
                "store.total",
                "store.counts",
                "local",
                "sent",
                "ack",
                "display",
                "net.pending"
            ]);
        } else {
            receipt["mapping"] = json!("tally-server/1");
            receipt["fields"] = json!(["store.total", "store.counts"]);
        }
    }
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
    let result = Command::new(cli())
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
    let (dir, receipt) = run("broken", true);
    // Older CLIs reject --capture during argument parsing. Exercise their real drive too.
    let available = receipt["checker_exit"] != 2;
    let (dir, receipt) = if available { (dir, receipt) } else { run("broken", false) };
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
        // Inventory the actual build input separately from the embedded lockfile.
        let lock = std::env::var_os("REPLAY_TEST_LOCK")
            .unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../Cargo.lock").into());
        fs::copy(lock, root.join("Cargo.lock")).unwrap();
        let mut receipt = receipt.clone();
        receipt["runtime"]["dependencies"] = json!(["Cargo.lock"]);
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
    let lock = &manifest["runtime"]["dependencies"][1][0];
    assert_eq!(lock[0], "Cargo.lock");
    assert_eq!(manifest["checker"]["lock"], lock[2]);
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
    let batch = Command::new(cli())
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
fn empty_saw_seals_the_same_failure_as_omission() {
    // Each drive measures its own runtime. Keep the original receipt intact for sealing.
    fn without_elapsed(done: &Value) -> Value {
        let message = done["message"].as_str().unwrap();
        let (prefix, rest) = message.rsplit_once(" generated in ").unwrap();
        let (seconds, suffix) = rest.split_once(" s)\n").unwrap();
        let (whole, fraction) = seconds.split_once('.').unwrap();
        assert!(
            !whole.is_empty()
                && fraction.len() == 2
                && whole.bytes().chain(fraction.bytes()).all(|b| b.is_ascii_digit()),
            "unexpected elapsed time {seconds:?}"
        );
        let mut copy = done.clone();
        copy["message"] = format!("{prefix} generated in <elapsed> s)\n{suffix}").into();
        copy
    }

    let (_baseline, omitted) = run("broken", true);
    let (dir, empty) = run("empty-saw", true);
    assert_eq!(empty["checker_exit"], 14, "{}", empty["done"]["message"]);
    assert_eq!(without_elapsed(&empty["done"]), without_elapsed(&omitted["done"]));
    finalize(dir.path(), &empty, 0);
    assert!(dir.path().join("sealed/manifest.json").is_file());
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
    let output = Command::new(cli())
        .current_dir(root)
        .args(["trace", "drive", "cache.spock", "--model", "hook", "--capture", "sealed"])
        .env_remove("SPOCK_DRIVE_SEED")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(150));
    assert!(output.stdout.is_empty(), "unexpected handshake after a linked module was ignored");
    assert!(!root.join("sealed").exists());
}

#[test]
fn tally_system_cannot_seal_store_only_evidence() {
    let (dir, receipt) = run("tally-crossed", true);
    assert_eq!(receipt["checker_exit"], 14, "{receipt}");
    assert_eq!(receipt["adapter_exit"], 14);
    finalize(dir.path(), &receipt, 150);
    assert!(!dir.path().join("sealed").exists());
}

#[test]
fn tally_mapping_checks_resolved_actions_even_with_the_right_instance_name() {
    let (dir, receipt) = run("tally-wrong-actions", true);
    assert_eq!(receipt["checker_exit"], 14, "{receipt}");
    finalize(dir.path(), &receipt, 150);
    assert!(!dir.path().join("sealed").exists());
}

#[test]
fn tally_server_accepts_parent_field_gate() {
    let (dir, receipt) = run("tally-server", true);
    assert_eq!(receipt["checker_exit"], 14, "{receipt}");
    finalize(dir.path(), &receipt, 0);
    let manifest = read(&dir.path().join("sealed/manifest.json"));
    assert_eq!(manifest["model"], "server");
    assert_eq!(manifest["driver"]["alphabet"][1].as_array().unwrap().len(), 8);
    assert_eq!(manifest["campaign"]["require_fields"], json!(["store"]));
}

#[test]
fn tally_system_accepts_all_seven_observations() {
    let (dir, receipt) = run("tally-system", true);
    assert_eq!(receipt["checker_exit"], 14, "{receipt}");
    finalize(dir.path(), &receipt, 0);
    let manifest = read(&dir.path().join("sealed/manifest.json"));
    assert_eq!(manifest["model"], "system");
    assert_eq!(manifest["fields"], receipt["fields"]);
    assert_eq!(manifest["driver"]["alphabet"][1].as_array().unwrap().len(), 20);
}

#[test]
fn trailing_reply_invalidates_an_otherwise_delivered_failure() {
    let (dir, receipt) = run("trailing", true);
    assert_eq!(receipt["adapter_exit"], 14);
    assert_eq!(receipt["done_count"], 1);
    assert_eq!(receipt["eof"], true);
    assert_eq!(receipt["checker_exit"], 150, "accepted trailing reply");
    assert!(!dir.path().join(".sealed.pending").exists());
    finalize(dir.path(), &receipt, 150);
    assert!(!dir.path().join("sealed").exists());
}

#[test]
fn checked_temporal_safety_has_its_source_identity() {
    let (dir, receipt) = run("safety", true);
    assert_eq!(receipt["checker_exit"], 14);
    finalize(dir.path(), &receipt, 0);
    let manifest = read(&dir.path().join("sealed/manifest.json"));
    assert_eq!(manifest["checks"], json!(["State::tracked"]));
}

#[test]
fn unchecked_liveness_prevents_capture() {
    let (dir, receipt) = run("liveness", true);
    assert_eq!(receipt["checker_exit"], 150);
    assert!(
        fs::read_to_string(dir.path().join("checker.stderr")).unwrap().contains("trace-checkable")
    );
    assert!(!dir.path().join(".sealed.pending").exists());
}

#[test]
fn experimental_capture_is_hidden() {
    let help = Command::new(cli()).args(["trace", "drive", "--help"]).output().unwrap();
    assert!(help.status.success());
    assert!(!String::from_utf8(help.stdout).unwrap().contains("--capture"));
}

#[test]
fn experimental_finalize_is_hidden() {
    let help = Command::new(cli()).args(["trace", "--help"]).output().unwrap();
    assert!(help.status.success());
    assert!(!String::from_utf8(help.stdout).unwrap().contains("experimental-finalize"));
}

#[test]
fn experimental_replay_is_hidden_and_uses_the_sealing_checker_by_default() {
    let help = Command::new(cli()).args(["trace", "--help"]).output().unwrap();
    assert!(help.status.success());
    assert!(!String::from_utf8(help.stdout).unwrap().contains("experimental-replay"));
    let help =
        Command::new(cli()).args(["trace", "experimental-replay", "--help"]).output().unwrap();
    assert!(help.status.success());
    assert!(String::from_utf8(help.stdout).unwrap().contains("EXPERIMENTAL"));
    for mode in ["imports", "tally-server", "tally-system"] {
        let (dir, receipt) = run(mode, true);
        let id = finalize(dir.path(), &receipt, 0);
        let moved = tempfile::tempdir().unwrap();
        fs::rename(dir.path().join("sealed"), moved.path().join("package")).unwrap();
        dir.close().unwrap();
        let output = Command::new(cli())
            .current_dir(moved.path())
            .args(["trace", "experimental-replay", "package", "--package-id", id.trim()])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(14), "{mode}: {output:?}");
        #[derive(serde::Deserialize)]
        struct ResultRow {
            line: usize,
            package_id: String,
        }
        let result: ResultRow = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(result.line, if mode == "imports" { 13 } else { 2 });
        assert_eq!(result.package_id, id.trim());
    }
}
