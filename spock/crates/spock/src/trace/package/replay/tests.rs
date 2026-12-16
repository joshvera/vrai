//! Experimental M2. Only replay consumes an external ID and checker.
//! Compare intrinsic package controls separately with M1 trace-only batch.
use super::*;
use evidence::{Input, Miss, Observation};
use std::{env, process::Output};
use tempfile::TempDir;

const ORIGINAL: &str = "21e8aed02535b35faacb25950b1df1008941006f53f0a30b0a4ad310d6d99cf4";

fn path(name: &str) -> PathBuf {
    env::var_os(name).expect("use just replay-m2-controls").into()
}

fn read<T: DeserializeOwned>(dir: &Path, name: &str) -> T {
    decode(&fs::read(dir.join(name)).unwrap()).unwrap()
}

#[derive(Deserialize)]
struct Confirmation {
    package_id: String,
    line: usize,
    actual: Observation,
    misses: Vec<Miss>,
}

fn replay(dir: &Path, id: Option<&str>, checker: &Path) -> Output {
    let mut command = Command::new(path("M2_CLI"));
    command.args(["trace", "experimental-replay"]).arg(dir).arg("--checker").arg(checker);
    if let Some(id) = id {
        command.args(["--package-id", id]);
    }
    command.output().unwrap()
}

fn confirmed(dir: &Path, id: &str) -> Confirmation {
    let out = replay(dir, Some(id), &path("M1_CHECKER"));
    assert_eq!(out.status.code(), Some(14), "{out:?}");
    let result: Confirmation = decode(&out.stdout).unwrap();
    println!(
        "confirmed {id} -> 14 line {} {} {:?}, {} misses",
        result.line,
        result.actual.action,
        result.actual.args,
        result.misses.len()
    );
    assert_eq!(result.package_id, id);
    result
}

fn batch(checker: &Path, dir: &Path, trace: &str) -> Output {
    // Batch takes only the invocation settings, even for malformed host metadata.
    let m: Manifest =
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).unwrap()).unwrap();
    let mut input = tempfile::tempfile().unwrap();
    input.write_all(trace.as_bytes()).unwrap();
    input.rewind().unwrap();
    Command::new(checker)
        .current_dir(dir)
        .args([
            "trace",
            "check",
            &m.entry,
            "-",
            "--root",
            "model",
            "--model",
            &m.model,
            "--json",
            "--max-states",
        ])
        .arg(m.campaign.max_states.to_string())
        .stdin(input)
        .output()
        .unwrap()
}

struct Fixture {
    dir: TempDir,
    manifest: Manifest,
}

impl Fixture {
    fn cache() -> Self {
        let control = path("M2_REHASH").join("control");
        let manifest: Manifest = read(&control, "manifest.json");
        let dir = tempfile::tempdir().unwrap();
        for file in manifest.files.keys() {
            let dst = dir.path().join(file);
            fs::create_dir_all(dst.parent().unwrap()).unwrap();
            fs::copy(control.join(file), dst).unwrap();
        }
        fs::copy(control.join("manifest.json"), dir.path().join("manifest.json")).unwrap();
        Self { dir, manifest }
    }

    fn file(&mut self, name: &str, bytes: &[u8]) {
        self.manifest.files.insert(name.to_owned(), digest(bytes));
        fs::write(self.dir.path().join(name), bytes).unwrap();
    }

    fn seal(&self) -> String {
        let bytes = serde_json::to_vec(&serde_json::to_value(&self.manifest).unwrap()).unwrap();
        fs::write(self.dir.path().join("manifest.json"), &bytes).unwrap();
        digest(&bytes)
    }

    fn done(&mut self, edit: impl FnOnce(&mut Done)) {
        let mut done = read(self.dir.path(), "done.json");
        edit(&mut done);
        self.file("done.json", &serde_json::to_vec(&serde_json::to_value(&done).unwrap()).unwrap());
    }

    fn report(&mut self, edit: impl FnOnce(&mut Report)) {
        let mut report = read(self.dir.path(), "report.json");
        edit(&mut report);
        self.file("report.json", &serde_json::to_vec(&report).unwrap());
    }

    // Batch-only research traces. Build a test envelope, without claiming a
    // live Swift capture. Use the real model, handshake and checker output.
    fn tally(client: bool) -> Self {
        let mut f = Self::cache();
        fs::remove_dir_all(f.dir.path().join("model")).unwrap();
        fs::create_dir(f.dir.path().join("model")).unwrap();
        f.manifest.files.clear();
        let entry = "model/sync.spock";
        let source = fs::read(path("M2_TALLY_MODEL")).unwrap();
        f.file(entry, &source);
        let spec = f.dir.path().join(entry);
        let (_, program) = crate::load_with_root(
            spec.to_str().unwrap(),
            Some("system"),
            Some(&f.dir.path().join("model")),
            crate::in_color(&std::io::stderr()),
        )
        .map_err(|e| e.message)
        .unwrap();
        let m = &mut f.manifest;
        m.entry = entry.into();
        m.imports.clear();
        m.graph = composite(&(entry, [(entry, digest(&source))], &m.imports)).unwrap();
        m.model = "system".into();
        m.mapping = Mapping::TallySystem;
        m.fields = m.mapping.fields().iter().map(|s| s.to_string()).collect();
        m.bindings = model_bindings(&program, true)
            .unwrap()
            .into_iter()
            .map(|(k, v)| (k.into(), v.into()))
            .collect();
        m.checks = model_checks(&program).into_iter().cloned().collect();
        m.driver.alphabet.1 = crate::inputs::all(&program)
            .0
            .into_iter()
            .map(|v| {
                let input: Input = serde_json::from_value(v).unwrap();
                (input.action, input.args)
            })
            .collect();
        m.driver.alphabet.0 = composite(&m.driver.alphabet.1).unwrap();
        m.devices = Some([0, 1]);
        m.counts = Some([0, 3]);
        m.reset = "tally-zero/1".into();
        m.campaign.require_fields = m.fields.clone();
        m.campaign.seeds = "867..868".into();
        m.campaign.steps = 16;
        m.campaign.max_states = 1_000_000;
        m.seed = 867;
        m.events = 17;
        m.line = 17;
        m.step = 16;
        m.applies = 16;
        let mut trace = fs::read_to_string(path("M2_BACKEND")).unwrap();
        if client {
            let (prefix, last) = trace.rsplit_once('\n').unwrap();
            let mut row: Observation = decode(last.as_bytes()).unwrap();
            row.state["store"]["total"] = 2.into();
            row.state["store"]["counts"] = json!([2, 0]);
            row.state["display"] = json!([2, 0]);
            trace = format!("{prefix}\n{}", serde_json::to_string(&row).unwrap());
        }
        let inputs = trace
            .lines()
            .skip(1)
            .map(|line| {
                let row: Observation = decode(line.as_bytes()).unwrap();
                Input { action: row.action, args: row.args }
            })
            .collect();
        let done = Done {
            failure: "conformance".into(),
            seed: 867,
            step: 16,
            inputs,
            trace,
            message: "test divergence".into(),
        };
        f.file("done.json", &serde_json::to_vec(&serde_json::to_value(&done).unwrap()).unwrap());
        f.seal();
        let output = batch(&path("M1_CHECKER"), f.dir.path(), &done.trace);
        assert_eq!(output.status.code(), Some(14), "{output:?}");
        f.file("report.json", &output.stdout);
        f
    }
}

#[derive(Default)]
struct Matrix {
    cases: usize,
    failures: Vec<String>,
}

impl Matrix {
    fn reject(&mut self, name: &str, dir: &Path, id: Option<&str>, checker: &Path, reason: &str) {
        self.cases += 1;
        let output = replay(dir, id, checker);
        let status = output.status.code().unwrap();
        let err = String::from_utf8_lossy(&output.stderr);
        println!("{name} -> {status} {}", err.trim());
        if status != 150 || !err.contains(reason) || !output.stdout.is_empty() {
            self.failures.push(format!("{name} expected 150 {reason}, got {status} {err}"));
        }
    }

    fn compare_batch(&mut self, name: &str, dir: &Path, id: &str, reason: &str) {
        // This is a classification of trace inputs at 5ab15990, never a
        // regression claim for the ID, checker, receipt or report.
        #[derive(Deserialize)]
        struct BatchInput {
            trace: String,
        }
        let data: BatchInput =
            serde_json::from_slice(&fs::read(dir.join("done.json")).unwrap()).unwrap();
        let out = batch(&path("M2_BATCH_BASE"), dir, &data.trace);
        let status = out.status.code().unwrap();
        println!("base batch {name} -> {status}");
        let expected = match name {
            "repin/prefix-00" | "hooks" | "null saw" | "object saw" | "refused"
            | "duplicate row" | "cache type" | "sent" | "display" | "store" => 150,
            "clean" | "missing ack" | "prefix" | "repin/truncated" => 0,
            _ if name.starts_with("repin/prefix-") => 0,
            _ => 14,
        };
        assert_eq!(status, expected, "{name} {out:?}");
        if status == 150 {
            assert!(String::from_utf8_lossy(&out.stderr).contains("error:"));
        } else {
            #[derive(Deserialize)]
            struct BatchReport {
                outcome: BatchOutcome,
            }
            #[derive(Deserialize)]
            struct BatchOutcome {
                kind: String,
            }
            let report: BatchReport = decode(&out.stdout).unwrap();
            assert_eq!(report.outcome.kind, if status == 14 { "diverges" } else { "matches" });
        }
        self.reject(name, dir, Some(id), &path("M1_CHECKER"), reason);
    }

    fn compared_mutation(&mut self, name: &str, f: &Fixture, reason: &str) {
        self.compare_batch(name, f.dir.path(), &f.seal(), reason);
    }

    fn mutation(&mut self, name: &str, f: &Fixture, reason: &str) {
        self.reject(name, f.dir.path(), Some(&f.seal()), &path("M1_CHECKER"), reason);
    }

    fn finish(self) {
        assert!(self.cases > 0);
        println!("{} cases, {} failures", self.cases, self.failures.len());
        assert!(self.failures.is_empty(), "{}", self.failures.join("\n"));
    }
}

#[test]
#[ignore = "just replay-m2-controls supplies the two pinned checker builds and exports"]
fn external_controls() {
    let rehash = path("M2_REHASH");
    let corruption = path("M2_CORRUPTION");
    let checker = path("M1_CHECKER");
    let mut matrix = Matrix::default();
    let control = rehash.join("control");
    matrix.reject("missing ID", &control, None, &checker, "missing original");
    matrix.reject("wrong ID", &control, Some(&"0".repeat(64)), &checker, "ID mismatch");
    matrix.reject("cross-build", &control, Some(ORIGINAL), &path("M2_CLI"), "binary mismatch");
    for (name, reason) in [
        ("seed", "ID mismatch"),
        ("order", "digest mismatch"),
        ("truncated", "digest mismatch"),
        ("import", "digest mismatch"),
        ("terminal", "ID mismatch"),
    ] {
        matrix.reject(
            &format!("corruption/{name}"),
            &corruption.join(name),
            Some(ORIGINAL),
            &checker,
            reason,
        );
    }
    #[derive(Deserialize)]
    struct Ids {
        original: String,
        computed: BTreeMap<String, String>,
    }
    let ids: Ids = read(&rehash, "ids.json");
    assert_eq!(ids.original, ORIGINAL);
    assert_eq!(ids.computed.len(), 25);
    for (name, id) in &ids.computed {
        let dir = rehash.join(name);
        assert_eq!(digest(&fs::read(dir.join("manifest.json")).unwrap()), *id);
        if name == "control" {
            assert_eq!(id, ORIGINAL);
            continue;
        }
        assert_ne!(id, ORIGINAL);
        matrix.reject(&format!("rehash/{name}"), &dir, Some(ORIGINAL), &checker, "ID mismatch");
        let reason = match name.as_str() {
            "import" => continue, // No intrinsic distinction after full graph repair.
            "import-stale" => "source graph",
            "init-no-pending" => "row 1: missing state.pending",
            "terminal" => "terminal receipt",
            "duplicate" => "duplicate",
            "order" => "input disagrees",
            "missing" => "terminal divergence",
            "repeated" | "short" => "witness",
            _ => "done disagrees",
        };
        matrix.compare_batch(&format!("repin/{name}"), &dir, id, reason);
    }
    assert_eq!(matrix.cases, 55);
    matrix.finish();
}

#[test]
#[ignore = "just replay-m2-controls"]
fn relocated_control_and_reported_witnesses() {
    let f = Fixture::cache();
    assert_eq!(f.seal(), ORIGINAL, "typed manifest must preserve M1 bytes");
    let result = confirmed(f.dir.path(), ORIGINAL);
    assert_eq!(result.line, 13);
    assert_eq!(result.actual.action, "State::flush");
    assert!(result.actual.args.is_empty());
    assert_eq!(result.actual.state["pending"]["c"], "y");
    assert_eq!(result.misses.len(), 1);
    assert_eq!(result.misses[0].why["step"]["state"]["pending"][2][1], "None");
    let exported = confirmed(&path("M2_REHASH").join("control"), ORIGINAL);
    assert_eq!(exported.line, result.line);
    assert_eq!(exported.actual, result.actual);
    assert_eq!(exported.misses, result.misses);
    let control = path("M2_CORRUPTION").join("control");
    assert_eq!(confirmed(&control, ORIGINAL).actual, result.actual);
    let ids: Value = read(&path("M2_REHASH"), "ids.json");
    let repaired = path("M2_REHASH").join("import");
    assert_eq!(
        confirmed(&repaired, ids["computed"]["import"].as_str().unwrap()).actual,
        result.actual
    );
    let mut f = Fixture::cache();
    f.report(|r| {
        r.seconds = 42.into();
        r.spec = "/somewhere".into();
    });
    f.done(|d| d.trace = d.trace.replacen(r#""action":"#, r#""saw":[],"action":"#, 1));
    assert_eq!(confirmed(f.dir.path(), &f.seal()).actual, result.actual);
}

#[test]
#[ignore = "just replay-m2-controls"]
fn semantic_controls() {
    let mut matrix = Matrix::default();
    let mut f = Fixture::cache();
    let saved: Report = read(f.dir.path(), "report.json");
    f.done(|d| {
        let (initial, rest) = d.trace.split_once('\n').unwrap();
        let mut row: Value = decode(initial.as_bytes()).unwrap();
        row["state"].as_object_mut().unwrap().remove("pending").unwrap();
        d.trace = format!("{row}\n{rest}");
    });
    let done: Done = read(f.dir.path(), "done.json");
    let raw = batch(&path("M1_CHECKER"), f.dir.path(), &done.trace);
    assert_eq!(raw.status.code(), Some(14));
    let witness: Report = decode(&raw.stdout).unwrap();
    assert_eq!(witness.outcome.line, 13);
    assert_eq!(witness.outcome.misses, saved.outcome.misses);
    matrix.compared_mutation("isolated missing pending", &f, "row 1: missing state.pending");
    let mut f = Fixture::cache();
    let report = fs::read_to_string(f.dir.path().join("report.json")).unwrap();
    let duplicate =
        report.replacen(r#""path":"durable""#, r#""path":"durable","p\u0061th":"durable""#, 1);
    assert_ne!(duplicate, report);
    f.file("report.json", duplicate.as_bytes());
    matrix.compared_mutation("duplicate nested report key", &f, "duplicate JSON key");
    let f = Fixture::cache();
    let manifest = fs::read_to_string(f.dir.path().join("manifest.json")).unwrap();
    let duplicate = manifest.replacen('{', r#"{"extensions":{"key":0,"key":0},"#, 1);
    fs::write(f.dir.path().join("manifest.json"), &duplicate).unwrap();
    matrix.compare_batch(
        "duplicate nested manifest key",
        f.dir.path(),
        &digest(duplicate.as_bytes()),
        "duplicate JSON key",
    );
    for (name, edit) in [
        ("hooks", r#""saw":[{}],"action":"#),
        ("null saw", r#""saw":null,"action":"#),
        ("object saw", r#""saw":{},"action":"#),
        ("refused", r#""refused":true,"action":"#),
        ("duplicate row", r#""action":"bad","action":"#),
    ] {
        let mut f = Fixture::cache();
        f.done(|d| d.trace = d.trace.replacen(r#""action":"#, edit, 1));
        matrix.compared_mutation(name, &f, "experimental-replay");
    }
    let mut f = Fixture::cache();
    f.done(|d| d.trace = d.trace.replacen(r#""b":"x""#, r#""b":false"#, 1));
    matrix.compared_mutation("cache type", &f, "invalid cache value");
    let mut f = Fixture::cache();
    f.done(|d| d.inputs[0].action = "State::flush".into());
    matrix.compared_mutation("action", &f, "input disagrees");
    let mut f = Fixture::cache();
    f.done(|d| d.failure = "refused_enabled".into());
    matrix.compared_mutation("refused failure", &f, "done disagrees");
    for name in [
        "fields",
        "profile",
        "format",
        "protocol",
        "schema",
        "graph",
        "bindings",
        "checks",
        "alphabet",
        "inventory",
        "applies",
        "events",
        "extra",
        "missing file",
        "unsupported",
        "reset",
        "seed range",
    ] {
        let mut f = Fixture::cache();
        let m = &mut f.manifest;
        match name {
            "fields" => m.fields[1] = "durable".into(),
            "profile" => m.profile.push('2'),
            "format" => m.format.push('2'),
            "protocol" => m.driver.protocol += 1,
            "schema" => m.report_schema.push('2'),
            "graph" => m.imports.clear(),
            "bindings" => {
                m.bindings.insert("extra".into(), "extra".into());
            }
            "checks" => m.checks.push("extra".into()),
            "alphabet" => {
                m.driver.alphabet.1.swap(0, 1);
                m.driver.alphabet.0 = composite(&m.driver.alphabet.1).unwrap();
            }
            "inventory" => m.mapping_digest.1[0].1 = 0,
            "applies" => m.applies -= 1,
            "events" => m.events -= 1,
            "extra" => fs::write(f.dir.path().join("extra"), b"").unwrap(),
            "missing file" => fs::remove_file(f.dir.path().join("report.json")).unwrap(),
            "unsupported" => m.campaign.unsupported = 1,
            "reset" => m.reset_ok = false,
            "seed range" => m.campaign.seeds = "4..10".into(),
            _ => unreachable!(),
        }
        matrix.compared_mutation(name, &f, "experimental-replay");
    }
    for name in ["unchecked", "kind", "line", "from", "step", "seen", "spec", "path", "four misses"]
    {
        let mut f = Fixture::cache();
        f.report(|r| {
            let miss = &mut r.outcome.misses[0];
            match name {
                "unchecked" => r.unchecked.push("unchecked".into()),
                "kind" => r.outcome.kind = "matches".into(),
                "line" => r.outcome.line -= 1,
                "from" => miss.from = Value::Null,
                "step" => miss.why["step"]["args"] = json!([1]),
                "four misses" => r.outcome.misses = vec![miss.clone(); 4],
                field => miss.why["differences"][0][field] = "changed".into(),
            }
        });
        matrix.compared_mutation(name, &f, "experimental-replay");
    }
    matrix.finish();
}

#[test]
#[ignore = "just replay-m2-controls"]
fn tally_controls() {
    let mut matrix = Matrix::default();
    for client in [false, true] {
        let mut f = Fixture::tally(client);
        let done: Done = read(f.dir.path(), "done.json");
        {
            let result = confirmed(f.dir.path(), &f.seal());
            assert_eq!(result.line, 17);
            assert_eq!(result.actual.action, "State::deliver");
            assert_eq!(result.actual.args, vec![Value::from(0), Value::from(1)]);
            assert_eq!(result.actual.state["ack"], json!([1, 0]));
            assert_eq!(result.misses.len(), 1);
            let miss = &result.misses[0];
            assert_eq!(miss.from["args"], json!([0, 2]));
            assert_eq!(miss.why["step"]["state"]["ack"], json!([2, 0]));
            let differences = miss.why["differences"].as_array().unwrap();
            let paths: Vec<_> = differences.iter().map(|d| d["path"].as_str().unwrap()).collect();
            assert_eq!(paths, if client { vec!["ack"] } else { vec!["store", "ack", "display"] });
        }
        if client {
            for name in [
                "clean",
                "missing ack",
                "prefix",
                "count",
                "local",
                "sent",
                "display",
                "queue order",
                "queue bounds",
                "store",
            ] {
                let (prefix, last) = done.trace.rsplit_once('\n').unwrap();
                let mut row: Observation = decode(last.as_bytes()).unwrap();
                match name {
                    "clean" => row.state["ack"] = json!([2, 0]),
                    "missing ack" => {
                        row.state.as_object_mut().unwrap().remove("ack");
                    }
                    "prefix" => {}
                    "count" => row.state["store"]["counts"] = json!([4, 0]),
                    "local" => row.state["local"] = json!([0]),
                    "sent" => row.state["sent"] = json!([1, null]),
                    "display" => row.state["display"] = json!([false, 0]),
                    "queue order" => row.state["net"]["pending"] = json!([[1, 1], [0, 1]]),
                    "queue bounds" => row.state["net"]["pending"] = json!([[0, 0]]),
                    "store" => row.state["store"]["total"] = Value::Null,
                    _ => unreachable!(),
                }
                f.done(|d| {
                    d.trace = if name == "prefix" {
                        prefix.to_string()
                    } else {
                        format!("{prefix}\n{}", serde_json::to_string(&row).unwrap())
                    }
                });
                let reason = match name {
                    "clean" => "batch did not diverge",
                    "prefix" => "done disagrees",
                    _ => "row 17",
                };
                matrix.compared_mutation(name, &f, reason);
            }
        } else {
            let bytes = fs::read(f.dir.path().join("report.json")).unwrap();
            for name in ["delete predecessor", "repeat predecessor", "short differences"] {
                f.report(|r| {
                    let misses = &mut r.outcome.misses;
                    match name {
                        "delete predecessor" => misses.clear(),
                        "repeat predecessor" => misses.push(misses[0].clone()),
                        _ => {
                            misses[0].why["differences"].as_array_mut().unwrap().pop().unwrap();
                        }
                    }
                });
                matrix.compared_mutation(name, &f, "experimental-replay");
                f.file("report.json", &bytes);
            }
        }
    }
    assert_eq!(matrix.cases, 13);
    matrix.finish();
}

#[test]
#[ignore = "just replay-m2-controls"]
fn miss_order_is_irrelevant_but_multiplicity_matters() {
    let f = Fixture::cache();
    let mut a: Report = read(f.dir.path(), "report.json");
    let mut b: Report = read(f.dir.path(), "report.json");
    let one = a.outcome.misses[0].clone();
    let mut other = one.clone();
    other.from["args"] = json!(["c", "x"]);
    a.outcome.misses = vec![one.clone(), one.clone(), other.clone()];
    b.outcome.misses = vec![other.clone(), one.clone(), one];
    a.compare(&b).unwrap();
    b.outcome.misses[1] = other;
    assert!(a.compare(&b).is_err());
}

// serde also accepts positional arrays for structs. Those are malformed at
// these boundaries even if the decoded contents would compare equal.
#[test]
#[ignore = "just replay-m2-controls"]
fn record_and_gate_controls() {
    let mut matrix = Matrix::default();
    for (name, file) in [
        ("input array", "done.json"),
        ("miss array", "report.json"),
        ("receipt array", "manifest.json"),
    ] {
        let mut f = Fixture::cache();
        let mut raw: Value = read(f.dir.path(), file);
        match name {
            "input array" => {
                let input = &mut raw["inputs"][0];
                *input = json!([input["action"], input["args"]]);
            }
            "miss array" => {
                let miss = &mut raw["outcome"]["misses"][0];
                *miss = json!([miss["from"], miss["why"]]);
            }
            _ => raw["receipt"] = json!([1, true, 14, 14, 14]),
        }
        let bytes = serde_json::to_vec(&raw).unwrap();
        if file == "manifest.json" {
            fs::write(f.dir.path().join(file), &bytes).unwrap();
            matrix.reject(
                name,
                f.dir.path(),
                Some(&digest(&bytes)),
                &path("M1_CHECKER"),
                "record shape",
            );
        } else {
            f.file(file, &bytes);
            matrix.mutation(name, &f, "record shape");
        }
    }
    let mut f = Fixture::cache();
    f.manifest.campaign.require_fields = vec!["ack".into()];
    matrix.mutation("unmapped campaign field", &f, "campaign fields");
    matrix.finish();
}

// Corrupt only the producer's schema. The original trace and complete
// divergence witness survive, and every case has a new digest and test ID.
#[test]
#[ignore = "just replay-m2-controls"]
fn malformed_saved_reports() {
    let mut matrix = Matrix::default();
    for (name, pointer, malformed, reason) in [
        ("null step", "/behavior", json!([null]), "invalid type"),
        ("boolean coverage", "/coverage", json!(false), "invalid type"),
        ("step line", "/behavior/0/line", json!("1"), "invalid type"),
        ("step action", "/behavior/1/action", json!({}), "invalid type"),
        ("step args", "/behavior/1/args", json!({}), "invalid type"),
        ("step state", "/behavior/0/state", json!([]), "invalid type"),
        ("step argument type", "/behavior/1/args/0", json!(false), "report behavior"),
        ("partial step", "/behavior/0/state", json!({}), "report behavior"),
        ("step option", "/behavior/0/state/pending/0/1", Value::Null, "report behavior"),
        ("step sequence", "/behavior/1/line", json!(1), "matched prefix"),
        ("coverage field", "/coverage/spec_fields/0", Value::Null, "invalid type"),
        ("stutters", "/coverage/stutters", json!(-1), "invalid value"),
    ] {
        let mut f = Fixture::cache();
        let mut raw: Value = read(f.dir.path(), "report.json");
        *raw.pointer_mut(pointer).unwrap() = malformed;
        f.file("report.json", &serde_json::to_vec(&raw).unwrap());
        matrix.mutation(name, &f, reason);
    }
    for (name, pointer) in [("unknown step", "/behavior/0"), ("unknown coverage", "/coverage")] {
        let mut f = Fixture::cache();
        let mut raw: Value = read(f.dir.path(), "report.json");
        raw.pointer_mut(pointer).unwrap()["unexpected"] = true.into();
        f.file("report.json", &serde_json::to_vec(&raw).unwrap());
        matrix.mutation(name, &f, "unknown field");
    }
    matrix.finish();
}

// Keep the numbered prefix, terminal misses and trace unchanged in every case.
#[test]
#[ignore = "just replay-m2-controls"]
fn impossible_report_steps() {
    let mut matrix = Matrix::default();
    for (name, reason) in [
        ("actionless hidden step", "hidden report step requires an action"),
        ("visible put as hidden", "not hidden in this model"),
        ("step before init", "expected initial report step"),
        ("named init", "expected initial report step"),
        ("stutter on flush", "named took event cannot stutter"),
        ("stutter count", "coverage cannot include stutters"),
        ("non-step action", "not a model step"),
    ] {
        let mut f = Fixture::cache();
        f.report(|report| {
            let steps = &mut report.behavior;
            match name {
                "actionless hidden step" | "visible put as hidden" | "step before init" => {
                    let (source, position) = match name {
                        "visible put as hidden" => (1, 1),
                        "step before init" => (0, 0),
                        _ => (0, 1),
                    };
                    let mut extra = steps[source].clone();
                    extra.line = None;
                    steps.insert(position, extra);
                }
                "named init" => steps[0].action = Some("State::init".into()),
                "stutter on flush" => {
                    assert_eq!(steps[3].action.as_deref(), Some("State::flush"));
                    assert!(steps[3].args.is_empty());
                    steps[3].action = None;
                }
                "stutter count" => report.coverage.stutters = 1,
                "non-step action" => {
                    steps[1].action = Some("State::write_back".into());
                    steps[1].args.truncate(1);
                }
                _ => unreachable!(),
            }
        });
        matrix.mutation(name, &f, reason);
    }
    matrix.finish();
}

// Exercise the report schema with a real hidden step. Only the background
// model can write back b between the two puts. This is a batch report,
// not a claim that the background model supports the hook capture profile.
#[test]
#[ignore = "just replay-m2-controls"]
fn producer_hidden_step_is_valid_in_its_own_model() {
    let mut f = Fixture::cache();
    f.manifest.model = "background".into();
    f.manifest.step = 3;
    f.manifest.events = 4;
    f.manifest.line = 4;
    f.seal();
    let done: Done = read(f.dir.path(), "done.json");
    let mut rows = done.trace.lines();
    let init = rows.next().unwrap();
    let put_x = rows.next().unwrap();
    let mut put_y: Observation = decode(rows.next().unwrap().as_bytes()).unwrap();
    put_y.state["durable"]["b"] = "x".into();
    let put_y = serde_json::to_string(&put_y).unwrap();
    let trace = format!("{init}\n{put_x}\n{put_y}\n{put_x}");
    let out = batch(&path("M1_CHECKER"), f.dir.path(), &trace);
    assert_eq!(out.status.code(), Some(14), "{out:?}");
    let report: Report = record(&out.stdout).unwrap();
    let hidden = &report.behavior[2];
    assert_eq!(hidden.line, None);
    assert_eq!(hidden.action.as_deref(), Some("State::write_back"));
    assert_eq!(hidden.args, [Value::from("b")]);
    let spec = f.dir.path().join(&f.manifest.entry);
    let (_, program) = crate::load_with_root(
        spec.to_str().unwrap(),
        Some(&f.manifest.model),
        Some(&f.dir.path().join("model")),
        crate::in_color(&std::io::stderr()),
    )
    .map_err(|e| e.message)
    .unwrap();
    report.validate(&f.manifest, &program).unwrap();
}
