//! `spock check --experimental-certified-run --experimental-require-certification FILE --model M`:
//! the strict consumer of a certified run (roadmap §3, docs/evidence-contract.md).
//!
//! The legacy collector prints the search's exit even when certification fails. This path
//! never exits 0 unless an accepted certificate covers the complete request:
//!
//! - The CLI computes the expected identity and request inventory itself, from the files it
//!   reads and the model it lowers, before it reads anything the collector prints.
//! - The collector searches and packages the evidence (`--emit-artifact`), but does not check
//!   it. This module runs the checker itself on those exact bytes. [`run_checker`] is the only
//!   place a [`CheckerVerdict`] is made, and [`judge`] the only caller of [`accept`].
//! - The candidate (outcome, identity, coverage) is decoded from the same bytes the checker
//!   accepted, and `accept` binds it to the CLI's own identity and inventory.
//!
//! Exits: 0 certified complete, 1 certified violation, 15 unsupported, partial or
//! inconclusive, 150 anything else (missing, malformed, rejected or contradictory evidence,
//! tool failure, timeout).

pub(crate) mod proof;

use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::{Read as _, Write as _},
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    time::{Duration, Instant},
};

use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use spock_ir::Program;
use spock_report::evidence::{
    CandidateClaim, CertificationCandidate, CertificationSetup, CertifiedScope, CheckerVerdict,
    ClaimKind, ClaimResult, Digest, EngineObservation, EntryPath, EvidenceError, ExecutionProfile,
    Expected, Generator, Mandatory, MandatoryResult, ModelBinding, ModelKey, Name, OmissionReason,
    Origin, QualifiedName, RawExecution, RawViolation, Request, RequestInventory, RequestKey,
    Resolution, RunIdentity, RunScope, SourceSite, StrictVerdict, Text, ToolIdentity,
    VerificationReport, accept, strict, wire::ReportRecord,
};

/// The flag that selects this path. It is removed before the collector sees the arguments.
pub(crate) const FLAG: &str = "--experimental-require-certification";

/// The tools whose bytes the run pins, in the collector's order.
const TOOLS: [&str; 4] = ["spock", "ast_dump", "certified-check", "build.txt"];

/// The checker's limit, as the legacy collector's.
const CHECKER_LIMIT: Duration = Duration::from_secs(600);

/// The settings the collector fixes for the search (`SETTINGS` in certified_run.py), stated
/// here independently so the CLI can compute the settings digest it expects.
fn settings() -> Value {
    json!({
        "backend": "Vm", "workers": 1, "gpu": false, "progress": false, "cache": false,
        "max_distinct": null, "expected_distinct": null, "max_memory_bytes": null,
        "coi": false, "por": false,
    })
}

/// Why the strict run could not produce a report, with what to print.
struct Failure {
    error: EvidenceError,
    detail: String,
}

fn fail<T>(error: EvidenceError, detail: impl Into<String>) -> Result<T, Failure> {
    Err(Failure { error, detail: detail.into() })
}

fn malformed<T>(detail: impl Into<String>) -> Result<T, Failure> {
    let detail = detail.into();
    fail(EvidenceError::Malformed(detail.clone()), detail)
}

/// What the strict run prints, whatever happened.
struct Printed {
    verdict: StrictVerdict,
    report: Option<ReportRecord>,
    engine: Option<Value>,
    files: Vec<String>,
    invocation: Option<String>,
    error: Option<String>,
}

/// Run the strict path. `file`, `model` and `root` are the parsed selection; the raw arguments
/// go to the collector, which rejects any option it does not know.
pub(crate) fn run(paths: &[PathBuf], model: Option<&str>, root: Option<&Path>) -> ExitCode {
    let printed = execute(paths, model, root);
    let verdict = match printed.verdict {
        StrictVerdict::Certified => "certified",
        StrictVerdict::CertifiedViolation => "certified_violation",
        StrictVerdict::Incomplete(..) => "incomplete",
        StrictVerdict::Evidence(_) => "evidence_failure",
    };
    let out = json!({
        "verdict": verdict,
        "exit": printed.verdict.exit_code(),
        "invocation": printed.invocation,
        "files": printed.files,
        "evidence": printed.report,
        "engine": printed.engine,
        "error": printed.error,
    });
    println!("{out}");
    ExitCode::from(u8::try_from(printed.verdict.exit_code()).unwrap_or(150))
}

fn execute(paths: &[PathBuf], model: Option<&str>, root: Option<&Path>) -> Printed {
    let mut printed = Printed {
        verdict: strict(Err(EvidenceError::Missing), CertifiedScope::TypedModel),
        report: None,
        engine: None,
        files: vec![],
        invocation: None,
        error: None,
    };
    let result = (|| {
        let directory = tool_directory()?;
        let selection = Selection::of(paths, model, root)?;
        let pins = pin(&directory)?;
        let nonce = nonce()?;
        printed.invocation = Some(nonce.clone());
        let local = Local::load(&selection)?;
        printed.files = local.files.keys().cloned().collect();
        let identity = expected_identity(&selection, &local, &pins, &nonce)?;
        let inventory = inventory(&selection.model_key()?, &local.program, &local.names)?;
        let report = if local.expect_is_set {
            unsupported(identity, inventory)?
        } else {
            let collected = collect(&directory, &nonce)?;
            printed.engine = Some(json!({"exit": collected.exit, "report": collected.report}));
            judge(&directory, &selection, &local, &pins, identity, inventory, collected)?
        };
        printed.report = Some(ReportRecord::of(&report));
        Ok(report)
    })();
    match result {
        Ok(report) => printed.verdict = strict(Ok(&report), CertifiedScope::TypedModel),
        Err(Failure { error, detail }) => {
            printed.error = Some(detail);
            printed.verdict = strict(Err(error), CertifiedScope::TypedModel);
        }
    }
    printed
}

/// The checker run, candidate decoding and the only call to [`accept`].
fn judge(
    directory: &Path,
    selection: &Selection,
    local: &Local,
    pins: &Pins,
    identity: RunIdentity,
    inventory: RequestInventory,
    collected: Collected,
) -> Result<VerificationReport, Failure> {
    let artifact = Artifact::new(collected.artifact);
    let packet = Packet::parse(&artifact)?;
    // Coverage is keyed from the artifact's program, so it must be the program this process
    // lowered from the files it read, not only one whose sources digest the collector claims.
    // Compared as the checker reads it: serialized, without derived fields IR never writes.
    let mut lowered = local.program.clone();
    lowered.files = local.names.clone();
    if serde_json::to_value(&lowered).ok() != packet.value.get("program").cloned() {
        return fail(
            EvidenceError::Rejected(spock_report::evidence::Rejection::Identity),
            "the artifact's program is not the one the CLI lowered",
        );
    }
    let candidate = packet.candidate(&artifact, &identity, pins)?;
    let checker = run_checker(&directory.join("certified-check"), &artifact, CHECKER_LIMIT)?;
    // The tools and the sources must be the ones the identity was computed from, after too.
    if pin(directory)? != *pins {
        return fail(
            EvidenceError::Rejected(spock_report::evidence::Rejection::Identity),
            "tool identity changed during the run",
        );
    }
    let after = Local::load(selection)?;
    // Contents, resolution edges and the lowered program, as they were when the identity was
    // computed: a file that starts shadowing an import changes the edges alone.
    let program = |local: &Local| serde_json::to_value(&local.program).ok();
    if after.graph != local.graph || program(&after) != program(local) {
        return fail(
            EvidenceError::Rejected(spock_report::evidence::Rejection::SourceGraph {
                expected: local.graph.clone(),
                found: after.graph,
            }),
            "the source graph changed during the run",
        );
    }
    let expected =
        Expected { identity: &identity, inventory: &inventory, scope: CertifiedScope::TypedModel };
    let certification = accept(candidate, checker, &expected)
        .or_else(|error| fail(error.clone(), format!("certification not accepted: {error:?}")))?;
    let (claims, mandatory) = engine_observations(&inventory, &collected.report, collected.exit)?;
    let raw = RawExecution { exit: Some(collected.exit), cached: packet.cached };
    VerificationReport::assemble(
        identity,
        inventory,
        RunScope::Model,
        raw,
        claims,
        mandatory,
        certification,
    )
    .or_else(|error| fail(error.clone(), format!("evidence does not assemble: {error:?}")))
}

/// A model whose `expect` is not the default is outside a certified run: classified from the
/// CLI's own lowering, before any collector runs, so no search or tool failure can mask it.
fn unsupported(
    identity: RunIdentity,
    inventory: RequestInventory,
) -> Result<VerificationReport, Failure> {
    let affected = inventory
        .requests()
        .iter()
        .filter(|r| r.key.kind.is_safety())
        .map(|r| r.key.clone())
        .collect();
    let reason = text("the model's expect setting is not part of a certified run")?;
    let claim = CandidateClaim::Unsupported { reason, affected };
    let candidate = CertificationCandidate {
        identity: identity.clone(),
        scope: CertifiedScope::TypedModel,
        claim,
    };
    let expected =
        Expected { identity: &identity, inventory: &inventory, scope: CertifiedScope::TypedModel };
    let certification = accept(candidate, CheckerVerdict::not_run(), &expected)
        .or_else(|error| fail(error.clone(), format!("certification not accepted: {error:?}")))?;
    let not_run = || {
        let detail = text("no search ran: the request is unsupported")?;
        Ok(EngineObservation::unchecked(OmissionReason::PrerequisiteUnavailable { detail }))
    };
    let claims = inventory
        .requests()
        .iter()
        .map(|r| Ok(ClaimResult::new(r.key.clone(), vec![], not_run()?, None)))
        .collect::<Result<_, Failure>>()?;
    let mandatory = inventory
        .mandatory()
        .iter()
        .map(|m| Ok(MandatoryResult { obligation: *m, engine: not_run()?, lean: None }))
        .collect::<Result<_, Failure>>()?;
    let raw = RawExecution { exit: None, cached: false };
    VerificationReport::assemble(
        identity,
        inventory,
        RunScope::Model,
        raw,
        claims,
        mandatory,
        certification,
    )
    .or_else(|error| fail(error.clone(), format!("evidence does not assemble: {error:?}")))
}

// ---------------------------------------------------------------------------------------------
// The CLI's own view
// ---------------------------------------------------------------------------------------------

fn text(value: &str) -> Result<Text, Failure> {
    Text::parse(value).or_else(|e| malformed(e.to_string()))
}

fn tool_directory() -> Result<PathBuf, Failure> {
    let exe = std::env::current_exe().or_else(|e| fail(EvidenceError::Missing, e.to_string()))?;
    match exe.parent() {
        Some(dir) => Ok(dir.to_path_buf()),
        None => fail(EvidenceError::Missing, "no tool directory"),
    }
}

/// The selected file, model and root, under the collector's root policy.
struct Selection {
    path: PathBuf,
    root: PathBuf,
    entry: String,
    model: String,
}

impl Selection {
    fn of(
        paths: &[PathBuf],
        model: Option<&str>,
        root: Option<&Path>,
    ) -> Result<Selection, Failure> {
        let invalid = |detail: &str| Failure {
            error: EvidenceError::Missing,
            detail: format!("unsupported invocation: {detail}"),
        };
        let [file] = paths else { return Err(invalid("expected one source file")) };
        let Some(model) = model else { return Err(invalid("--model is required")) };
        let path = std::path::absolute(file).map_err(|e| invalid(&e.to_string()))?;
        if !path.is_file() || std::fs::canonicalize(&path).ok().as_deref() != Some(path.as_path()) {
            return Err(invalid("expected one source file named by its canonical path"));
        }
        let default = path
            .ancestors()
            .skip(1)
            .find(|p| p.file_name().is_some_and(|n| n == "spec"))
            .or_else(|| path.parent())
            .map(Path::to_path_buf);
        let root = match root.map(Path::to_path_buf).or(default) {
            Some(root) => std::fs::canonicalize(root).map_err(|e| invalid(&e.to_string()))?,
            None => return Err(invalid("no root")),
        };
        let entry = match path.strip_prefix(&root).ok().and_then(Path::to_str) {
            Some(entry) if !entry.starts_with('-') => entry.to_owned(),
            _ => return Err(invalid("invalid entry")),
        };
        Ok(Selection { path, root, entry, model: model.to_owned() })
    }

    fn model_key(&self) -> Result<ModelKey, Failure> {
        Ok(ModelKey {
            entry: EntryPath::parse(&self.entry).or_else(|e| malformed(e.to_string()))?,
            binding: ModelBinding {
                model: Name::parse(&self.model).or_else(|e| malformed(e.to_string()))?,
                bindings: BTreeMap::new(),
            },
        })
    }
}

/// The model as this process lowers it, and the source files it reads.
struct Local {
    program: Program,
    /// The program's files, relative to the root, in its order.
    names: Vec<String>,
    files: BTreeMap<String, String>,
    /// The collector's `graph` digest: entry, contents and resolution edges.
    graph: Digest,
    expect_is_set: bool,
}

impl Local {
    fn load(selection: &Selection) -> Result<Local, Failure> {
        let unreadable = |e: std::io::Error| Failure {
            error: EvidenceError::Missing,
            detail: format!("{}: {e}", selection.path.display()),
        };
        let source = std::fs::read_to_string(&selection.path).map_err(unreadable)?;
        let path = selection.path.to_string_lossy();
        let root = spock_syntax::SourceRoot::new(&selection.root);
        let entry = spock_types::Entry {
            path: &path,
            source: &source,
            root: &root,
            files: &spock_report::Disk,
        };
        let loaded = match spock_types::load_entry(
            entry,
            Some(&selection.model),
            spock_types::Constants::Bound,
        ) {
            Ok(loaded) => loaded,
            Err(errors) => {
                let first = errors.first().map(|d| d.message.clone()).unwrap_or_default();
                return fail(EvidenceError::Missing, format!("the model did not load: {first}"));
            }
        };
        let mut names = Vec::new();
        let mut files = BTreeMap::new();
        for file in &loaded.program.files {
            let given = Path::new(file);
            let absolute =
                if given.is_absolute() { given.to_path_buf() } else { selection.root.join(given) };
            let canonical = std::fs::canonicalize(&absolute).map_err(unreadable)?;
            let relative = match canonical.strip_prefix(&selection.root).ok().and_then(Path::to_str)
            {
                Some(relative) => relative.to_owned(),
                None => return malformed(format!("{file} is outside the root")),
            };
            let body = std::fs::read_to_string(&canonical).map_err(unreadable)?;
            files.insert(relative.clone(), body);
            names.push(relative);
        }
        let edges = Local::edges(selection, &source)?;
        let graph = python_digest(&json!([selection.entry, files, edges]))?;
        let expect_is_set = loaded.expect != spock_types::Expect::Ok;
        Ok(Local { program: loaded.program, names, files, graph, expect_is_set })
    }

    /// How each `use` resolves, with paths relative to the root, as the collector's capture
    /// writes them. A module that starts shadowing an imported item changes these even when
    /// every file's content stays the same.
    fn edges(selection: &Selection, source: &str) -> Result<Vec<Value>, Failure> {
        let path = selection.path.to_string_lossy();
        let root = spock_syntax::SourceRoot::new(&selection.root);
        let entry =
            spock_types::Entry { path: &path, source, root: &root, files: &spock_report::Disk };
        let edges = spock_types::resolution_edges(entry).or_else(|d| {
            fail(EvidenceError::Missing, format!("the graph did not read: {}", d.message))
        })?;
        let relative = |file: &str| match Path::new(file)
            .strip_prefix(&selection.root)
            .ok()
            .and_then(Path::to_str)
        {
            Some(relative) => Ok(relative.to_owned()),
            None => malformed(format!("{file} is outside the root")),
        };
        edges
            .into_iter()
            .map(|(parent, lo, hi, target, item)| {
                Ok(json!([relative(&parent)?, lo, hi, relative(&target)?, item]))
            })
            .collect()
    }
}

/// The SHA-256 of each pinned tool.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Pins(BTreeMap<String, String>);

impl Pins {
    fn get(&self, name: &str) -> Result<Text, Failure> {
        match self.0.get(name) {
            Some(pin) => text(pin),
            None => fail(EvidenceError::Missing, format!("missing tool {name}")),
        }
    }

    /// The collector's `tools` digest of these pins.
    fn digest(&self) -> Result<Digest, Failure> {
        python_digest(&json!(self.0))
    }
}

fn pin(directory: &Path) -> Result<Pins, Failure> {
    let mut pins = BTreeMap::new();
    for name in TOOLS {
        let bytes = std::fs::read(directory.join(name))
            .or_else(|e| fail(EvidenceError::Missing, format!("tool {name}: {e}")))?;
        pins.insert(name.to_owned(), hex(&Sha256::digest(bytes)));
    }
    Ok(Pins(pins))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn sha256(bytes: &[u8]) -> Result<Digest, Failure> {
    Digest::parse(&hex(&Sha256::digest(bytes))).or_else(|e| malformed(e.to_string()))
}

/// A fresh 256-bit invocation identifier.
fn nonce() -> Result<String, Failure> {
    let mut bytes = [0u8; 32];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut bytes))
        .or_else(|e| fail(EvidenceError::Missing, format!("no randomness: {e}")))?;
    Ok(hex(&bytes))
}

/// JSON as Python's `json.dumps(value, sort_keys=True, separators=(",", ":"))` writes it, with
/// its default `ensure_ascii`, so digests match the collector's.
fn python_json(value: &Value, out: &mut String) {
    match value {
        Value::Null | Value::Bool(_) | Value::Number(_) => out.push_str(&value.to_string()),
        Value::String(s) => python_string(s, out),
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                python_json(item, out);
            }
            out.push(']');
        }
        Value::Object(map) => {
            let mut entries: Vec<_> = map.iter().collect();
            entries.sort_by(|a, b| a.0.cmp(b.0));
            out.push('{');
            for (i, (key, item)) in entries.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                python_string(key, out);
                out.push(':');
                python_json(item, out);
            }
            out.push('}');
        }
    }
}

fn python_string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

fn python_digest(value: &Value) -> Result<Digest, Failure> {
    let mut out = String::new();
    python_json(value, &mut out);
    sha256(out.as_bytes())
}

fn expected_identity(
    selection: &Selection,
    local: &Local,
    pins: &Pins,
    nonce: &str,
) -> Result<RunIdentity, Failure> {
    Ok(RunIdentity {
        model: selection.model_key()?,
        graph: local.graph.clone(),
        settings: python_digest(&settings())?,
        profile: ExecutionProfile::Standard,
        tools: ToolIdentity {
            spock: pins.get("spock")?,
            exporter: pins.get("ast_dump")?,
            checker: Some(pins.get("certified-check")?),
        },
        certification: Some(setup(pins.get("build.txt")?)?),
        invocation: text(nonce)?,
    })
}

fn setup(toolchain: Text) -> Result<CertificationSetup, Failure> {
    Ok(CertificationSetup {
        toolchain,
        strategy: text("cover or replay")?,
        assumptions: [text("compiled Lean evaluation")?, text("trusted Python collector")?]
            .into_iter()
            .collect(),
    })
}

/// The keys of `program`'s requests, in effective order: invariants, step properties,
/// temporal properties, refinements. `files` names the program's files relative to the root.
/// A request this cannot key is an error, never dropped.
fn request_keys(
    model: &ModelKey,
    program: &Program,
    files: &[String],
) -> Result<Vec<RequestKey>, Failure> {
    let site = |span: spock_ir::Span| -> Result<SourceSite, Failure> {
        let Some(file) = files.get(span.file as usize) else {
            return malformed(format!("span in unknown file {}", span.file));
        };
        Ok(SourceSite {
            file: EntryPath::parse(file).or_else(|e| malformed(e.to_string()))?,
            lo: span.lo,
            hi: span.hi,
        })
    };
    let function = |id: spock_ir::FnId| match program.fns.get(id.index()) {
        Some(f) => Ok(f),
        None => malformed(format!("unknown function {}", id.index())),
    };
    let name = |s: &str| {
        QualifiedName::parse(s).or_else(|e| malformed(format!("cannot key request: {e}")))
    };
    let mut keys = Vec::new();
    let mut push = |kind, name: QualifiedName, origin| {
        let occurrence = u32::try_from(keys.len()).unwrap_or(u32::MAX);
        keys.push(RequestKey {
            model: model.clone(),
            kind,
            name,
            specialization: vec![],
            occurrence,
            origin,
        });
    };
    let m = &program.model;
    for (kind, list) in
        [(ClaimKind::Invariant, &m.invariants), (ClaimKind::StepProperty, &m.step_properties)]
    {
        for (position, id) in list.iter().enumerate() {
            let f = function(*id)?;
            let origin = Origin::Setting { site: site(f.span)?, position: position as u32 };
            push(kind, name(&f.name)?, origin);
        }
    }
    for property in &m.properties {
        push(
            ClaimKind::Temporal,
            name(&property.name)?,
            Origin::Source { site: site(property.span)? },
        );
    }
    for (index, refinement) in m.refinements.iter().enumerate() {
        let map = function(refinement.map)?;
        let origin = Origin::Generated {
            by: Generator::Refinement,
            site: site(map.span)?,
            index: index as u32,
        };
        push(ClaimKind::Refinement, name(&map.name)?, origin);
    }
    Ok(keys)
}

fn inventory(
    model: &ModelKey,
    program: &Program,
    files: &[String],
) -> Result<RequestInventory, Failure> {
    let requests = request_keys(model, program, files)?
        .into_iter()
        .map(|key| Request { key, resolution: Resolution::Resolved })
        .collect();
    let m = &program.model;
    let mut mandatory = std::collections::BTreeSet::from([Mandatory::Initialization]);
    if m.deadlock {
        mandatory.insert(Mandatory::Deadlock);
    }
    if !m.assumptions.is_empty() {
        mandatory.insert(Mandatory::Assumptions);
    }
    if !m.constraints.is_empty() || !m.step_constraints.is_empty() {
        mandatory.insert(Mandatory::Constraints);
    }
    RequestInventory::new(model.clone(), requests, mandatory)
        .or_else(|error| fail(error.clone(), format!("inventory: {error:?}")))
}

// ---------------------------------------------------------------------------------------------
// The collector and the checker
// ---------------------------------------------------------------------------------------------

struct Collected {
    artifact: String,
    exit: i32,
    report: Value,
}

/// Run the collector's `--emit-artifact` mode with this invocation's arguments, minus [`FLAG`].
fn collect(directory: &Path, nonce: &str) -> Result<Collected, Failure> {
    let exe = directory.join("spock");
    let args: Vec<OsString> = std::env::args_os().skip(1).filter(|a| a != FLAG).collect();
    let output = Command::new("python3")
        .args(["-I", "-B", "-c", include_str!("certified_run.py")])
        .arg(exe)
        .arg("--emit-artifact")
        .arg(nonce)
        .args(args)
        .stdin(Stdio::null())
        .stderr(Stdio::inherit())
        .output()
        .or_else(|e| fail(EvidenceError::ToolFailure { exit: None }, format!("collector: {e}")))?;
    let value: Value = match serde_json::from_slice(&output.stdout) {
        Ok(value) => value,
        Err(e) => {
            return fail(
                EvidenceError::ToolFailure { exit: output.status.code() },
                format!("collector printed no report: {e}"),
            );
        }
    };
    if let Some(error) = value.get("error").and_then(Value::as_str) {
        return fail(
            EvidenceError::ToolFailure { exit: output.status.code() },
            format!("collector: {error}"),
        );
    }
    if !output.status.success() {
        return fail(EvidenceError::ToolFailure { exit: output.status.code() }, "collector failed");
    }
    let artifact = value.get("artifact").and_then(Value::as_str);
    let exit = value.get("exit").and_then(Value::as_i64).and_then(|e| i32::try_from(e).ok());
    let report = value.get("report").filter(|r| r.is_object());
    match (artifact, exit, report) {
        (Some(artifact), Some(exit), Some(report)) => {
            Ok(Collected { artifact: artifact.to_owned(), exit, report: report.clone() })
        }
        _ => malformed("collector output lacks artifact, exit or report"),
    }
}

/// The exact bytes the checker reads, and their digest.
struct Artifact {
    bytes: Vec<u8>,
}

impl Artifact {
    fn new(text: String) -> Artifact {
        Artifact { bytes: text.into_bytes() }
    }

    fn digest(&self) -> Result<Digest, Failure> {
        sha256(&self.bytes)
    }
}

/// Run the checker on `artifact` and observe it. The only maker of a [`CheckerVerdict`] here.
fn run_checker(
    checker: &Path,
    artifact: &Artifact,
    limit: Duration,
) -> Result<CheckerVerdict, Failure> {
    let sent = artifact.digest()?;
    let mut child = Command::new(checker)
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .or_else(|e| fail(EvidenceError::ToolFailure { exit: None }, format!("checker: {e}")))?;
    let (Some(mut stdin), Some(mut stdout)) = (child.stdin.take(), child.stdout.take()) else {
        let _ = child.kill();
        let _ = child.wait();
        return fail(EvidenceError::ToolFailure { exit: None }, "checker pipes");
    };
    let bytes = artifact.bytes.clone();
    let writer = std::thread::spawn(move || stdin.write_all(&bytes));
    let reader = std::thread::spawn(move || {
        let mut out = Vec::new();
        stdout.read_to_end(&mut out).map(|_| out)
    });
    let deadline = Instant::now() + limit;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if Instant::now() >= deadline => break None,
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(_) => break None,
        }
    };
    let Some(status) = status else {
        let _ = child.kill();
        let _ = child.wait();
        return Ok(CheckerVerdict::timed_out());
    };
    // The verdict is about the artifact only if the checker read all of it: a checker that
    // closed its input early and still printed `certified` has not seen what it accepted.
    match writer.join() {
        Ok(Ok(())) => {}
        Ok(Err(e)) => {
            let detail = format!("checker did not read the whole artifact: {e}");
            return fail(EvidenceError::ToolFailure { exit: status.code() }, detail);
        }
        Err(_) => return fail(EvidenceError::ToolFailure { exit: status.code() }, "checker input"),
    }
    let stdout = match reader.join() {
        Ok(Ok(out)) => out,
        _ => return fail(EvidenceError::ToolFailure { exit: status.code() }, "checker output"),
    };
    Ok(CheckerVerdict::from_process(sent, status.code(), &stdout))
}

// ---------------------------------------------------------------------------------------------
// The artifact as a candidate
// ---------------------------------------------------------------------------------------------

/// The fields of the checker's input this module reads. The checker reads the same bytes.
struct Packet {
    value: Value,
    program: Program,
    cached: bool,
}

impl Packet {
    fn parse(artifact: &Artifact) -> Result<Packet, Failure> {
        let value: Value = serde_json::from_slice(&artifact.bytes)
            .or_else(|e| malformed(format!("artifact: {e}")))?;
        let program = value
            .get("program")
            .cloned()
            .map(serde_json::from_value::<Program>)
            .transpose()
            .or_else(|e| malformed(format!("artifact program: {e}")))?;
        let cached = value.get("cached").and_then(Value::as_bool);
        match (program, cached) {
            (Some(program), Some(cached)) => Ok(Packet { value, program, cached }),
            _ => malformed("artifact lacks program or cached"),
        }
    }

    fn str(&self, path: &[&str]) -> Result<&str, Failure> {
        let mut at = &self.value;
        for key in path {
            at = match at.get(key) {
                Some(next) => next,
                None => return malformed(format!("artifact lacks {}", path.join("."))),
            };
        }
        match at.as_str() {
            Some(s) => Ok(s),
            None => malformed(format!("artifact {} is not a string", path.join("."))),
        }
    }

    fn names(&self, key: &str) -> Result<Vec<String>, Failure> {
        match self.value.get(key).and_then(Value::as_array) {
            Some(items) => items
                .iter()
                .map(|v| match v.as_str() {
                    Some(s) => Ok(s.to_owned()),
                    None => malformed(format!("artifact {key} entry")),
                })
                .collect(),
            None => malformed(format!("artifact lacks {key}")),
        }
    }

    /// The run identity the artifact claims, in the CLI's terms. Tool pins arrive only as a
    /// digest, so they take the expected values exactly when that digest matches.
    fn identity(&self, expected: &RunIdentity, pins: &Pins) -> Result<RunIdentity, Failure> {
        if self.value.get("requested") != self.value.get("observed") {
            return malformed("artifact observed invocation differs from the requested one");
        }
        let digest = |key: &str| {
            Digest::parse(self.str(&["requested", key])?).or_else(|e| malformed(e.to_string()))
        };
        let tools_digest = self.str(&["requested", "tools"])?;
        let (tools, certification) = if pins.digest()?.as_str() == tools_digest {
            (expected.tools.clone(), expected.certification.clone())
        } else {
            let unknown = text(&format!("unpinned {tools_digest}"))?;
            let tools = ToolIdentity {
                spock: unknown.clone(),
                exporter: unknown.clone(),
                checker: Some(unknown.clone()),
            };
            (tools, Some(setup(unknown)?))
        };
        Ok(RunIdentity {
            model: self.model(&["requested"])?,
            graph: digest("graph")?,
            settings: digest("settings")?,
            profile: ExecutionProfile::Standard,
            tools,
            certification,
            invocation: text(self.str(&["requested", "run"])?)?,
        })
    }

    fn model(&self, at: &[&str]) -> Result<ModelKey, Failure> {
        let field = |key: &str| {
            let mut path = at.to_vec();
            path.push(key);
            self.str(&path).map(str::to_owned)
        };
        Ok(ModelKey {
            entry: EntryPath::parse(&field("entry")?).or_else(|e| malformed(e.to_string()))?,
            binding: ModelBinding {
                model: Name::parse(&field("model")?).or_else(|e| malformed(e.to_string()))?,
                bindings: BTreeMap::new(),
            },
        })
    }

    /// The safety keys the artifact asks the checker about, keyed from its own program.
    fn safety_keys(&self, model: &ModelKey) -> Result<Vec<RequestKey>, Failure> {
        let mut program = self.program.clone();
        let by_name = |names: Vec<String>| -> Result<Vec<spock_ir::FnId>, Failure> {
            names
                .iter()
                .map(|n| match self.program.fns.iter().position(|f| f.name == *n) {
                    Some(i) => Ok(spock_ir::FnId(i as u32)),
                    None => malformed(format!("artifact names unknown predicate {n}")),
                })
                .collect()
        };
        // Key exactly the lists the checker is asked about, not the program's own.
        program.model.invariants = by_name(self.names("invariants")?)?;
        program.model.step_properties = by_name(self.names("steps")?)?;
        program.model.properties.clear();
        program.model.refinements.clear();
        let files = program.files.clone();
        request_keys(model, &program, &files)
    }

    fn candidate(
        &self,
        artifact: &Artifact,
        expected: &RunIdentity,
        pins: &Pins,
    ) -> Result<CertificationCandidate, Failure> {
        let identity = self.identity(expected, pins)?;
        let keys = self.safety_keys(&identity.model)?;
        let receipt = artifact.digest()?;
        let claim = match self.str(&["kind"])? {
            "ok" => {
                let cover = self.value.get("cover").and_then(Value::as_array).map_or(0, Vec::len);
                CandidateClaim::Safe { covered: keys, obligations: cover as u64, receipt }
            }
            "invariant" => {
                let name = self.str(&["name"])?;
                let mut matching = keys
                    .iter()
                    .filter(|k| k.kind == ClaimKind::Invariant && k.name.as_str() == name);
                let (Some(key), None) = (matching.next(), matching.next()) else {
                    return malformed(format!(
                        "violated invariant {name} is missing or listed twice"
                    ));
                };
                let rows = self.value.get("rows").cloned().unwrap_or(Value::Null);
                let mut encoded = String::new();
                python_json(&rows, &mut encoded);
                CandidateClaim::Violation {
                    key: key.clone(),
                    origin: self.model(&["origin"])?,
                    trace: sha256(encoded.as_bytes())?,
                    receipt,
                }
            }
            other => return malformed(format!("unsupported artifact outcome {other}")),
        };
        Ok(CertificationCandidate { identity, scope: CertifiedScope::TypedModel, claim })
    }
}

// ---------------------------------------------------------------------------------------------
// The engine's own report
// ---------------------------------------------------------------------------------------------

/// The engine tier from the search's public report: a pass establishes everything; a
/// violation leaves its invariant unknown (until a replay is accepted) and stops the rest.
fn engine_observations(
    inventory: &RequestInventory,
    report: &Value,
    exit: i32,
) -> Result<(Vec<ClaimResult>, Vec<MandatoryResult>), Failure> {
    let unchecked = report.get("unchecked").and_then(Value::as_array).map_or(0, Vec::len);
    if unchecked != 0 {
        return malformed("the search left unchecked obligations");
    }
    let kind = report.pointer("/outcome/kind").and_then(Value::as_str);
    let stopped = || EngineObservation::unchecked(OmissionReason::StoppedAtFailure);
    let observe = |o: EngineObservation| MandatoryResult {
        obligation: Mandatory::Initialization,
        engine: o,
        lean: None,
    };
    match kind {
        Some("ok") if exit == 0 => {
            let claims = inventory
                .requests()
                .iter()
                .map(|r| {
                    ClaimResult::new(r.key.clone(), vec![], EngineObservation::established(), None)
                })
                .collect();
            let mandatory = inventory
                .mandatory()
                .iter()
                .map(|m| MandatoryResult {
                    obligation: *m,
                    ..observe(EngineObservation::established())
                })
                .collect();
            Ok((claims, mandatory))
        }
        Some("invariant") if exit == 12 => {
            let name = report.pointer("/outcome/name").and_then(Value::as_str).unwrap_or_default();
            let reported = text(name)?;
            let mut found = false;
            let claims = inventory
                .requests()
                .iter()
                .map(|r| {
                    let first =
                        !found && r.key.kind == ClaimKind::Invariant && r.key.name.as_str() == name;
                    found |= first;
                    let engine = if first {
                        EngineObservation::reported_violation(RawViolation {
                            exit,
                            reported: reported.clone(),
                        })
                    } else {
                        stopped()
                    };
                    ClaimResult::new(r.key.clone(), vec![], engine, None)
                })
                .collect();
            if !found {
                return malformed(format!("the search reported {name}, which is not requested"));
            }
            let mandatory = inventory
                .mandatory()
                .iter()
                .map(|m| {
                    let engine = match m {
                        Mandatory::Initialization => EngineObservation::established(),
                        _ => stopped(),
                    };
                    MandatoryResult { obligation: *m, ..observe(engine) }
                })
                .collect();
            Ok((claims, mandatory))
        }
        _ => malformed(format!("unsupported search outcome {kind:?} with exit {exit}")),
    }
}

#[cfg(test)]
mod tests;
