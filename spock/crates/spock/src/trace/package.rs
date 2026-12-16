//! F0024 M1. The trusted host provides a private parent and a fresh destination.
//! On done, the adapter closes replies before waiting for checker EOF. Drive
//! verifies reply EOF and leaves a sibling .NAME.pending file and its BLAKE3
//! on stderr. After one done, EOF and both waits, the host supplies Receipt (see
//! tests/replay.rs). Only finalization can create NAME. No commands come from JSON.

pub(super) mod replay;

use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs::{self, File},
    io::{self, Read, Seek, Write},
    path::{Component, Path, PathBuf},
    process::{Command, ExitCode},
};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json, value::RawValue};
use spock_ir::{Program, Type, TypeDefKind};
use spock_trace::{Coverage, CoverageSuite};
use spock_types::{Files, SourceRoot};
use tempfile::{NamedTempFile, TempDir};

use crate::trace::{Exit, drive::PROTOCOL};

pub(super) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
pub(super) const LIMIT: u64 = 64 << 20;

fn bounded(reader: impl Read) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    reader.take(LIMIT + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > LIMIT {
        return Err("capture exceeds 64 MiB".into());
    }
    Ok(bytes)
}

fn digest(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

fn binary(path: &Path) -> Result<String> {
    let mut hasher = blake3::Hasher::new();
    io::copy(&mut regular(path)?, &mut hasher)?;
    Ok(hasher.finalize().to_hex().to_string())
}

fn regular(path: &Path) -> Result<File> {
    let meta = path.symlink_metadata()?;
    if !meta.is_file() {
        return Err(format!("expected regular file: {}", path.display()).into());
    }
    let file = File::open(path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let opened = file.metadata()?;
        if opened.ino() != meta.ino() || opened.dev() != meta.dev() {
            return Err("file changed during capture".into());
        }
    }
    Ok(file)
}

fn relative(name: &str) -> Result<&Path> {
    let path = Path::new(name);
    if name.is_empty()
        || name.contains('\\')
        || name.chars().any(char::is_control)
        || name.split('/').any(|p| matches!(p, "" | "." | ".."))
        || path.components().any(|c| !matches!(c, Component::Normal(_)))
    {
        return Err(format!("invalid relative path {name:?}").into());
    }
    Ok(path)
}

fn private_dir(parent: &Path) -> Result<TempDir> {
    let mut builder = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o700));
    }
    Ok(builder.tempdir_in(parent)?)
}

fn pending(dir: &Path) -> Result<PathBuf> {
    let name = dir.file_name().and_then(|n| n.to_str()).ok_or("expected a directory name")?;
    if dir.try_exists()? || dir.is_symlink() {
        return Err("destination already exists".into());
    }
    Ok(dir.with_file_name(format!(".{name}.pending")))
}

fn write(root: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let path = root.join(relative(name)?);
    fs::create_dir_all(path.parent().ok_or("missing parent")?)?;
    let mut file = File::create_new(path)?;
    file.write_all(bytes)?;
    file.flush()?;
    file.sync_all()?;
    let mut permissions = file.metadata()?.permissions();
    permissions.set_readonly(true);
    file.set_permissions(permissions)?;
    Ok(())
}

type Sources = BTreeMap<String, String>;
type Edges = Vec<(String, u32, String)>;

/// The loader sees package-relative names. Resolve once against the original
/// source root, recording the actual reads (including transitive imports).
struct Recording {
    root: PathBuf,
    sources: RefCell<Sources>,
    error: RefCell<Option<String>>,
}

impl Files for Recording {
    fn read(&self, name: &str) -> std::result::Result<String, String> {
        let read = || -> Result<String> {
            let relative = relative(name)?.strip_prefix("model")?;
            let path = self.root.join(relative);
            let file = regular(&path)?;
            if path.canonicalize()? != path {
                return Err("model aliases and links are not supported".into());
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                if file.metadata()?.nlink() != 1 {
                    return Err("hard-linked model sources are not supported".into());
                }
            }
            let text = String::from_utf8(bounded(file)?)?;
            let mut sources = self.sources.borrow_mut();
            if sources.len() >= 1024
                || sources.values().map(String::len).sum::<usize>() + text.len() > LIMIT as usize
            {
                return Err("model snapshot too large".into());
            }
            sources.insert(name.to_owned(), text.clone());
            Ok(text)
        };
        read().map_err(|error| {
            // The loader can fall back from a module to an item when a read
            // fails. Only absence is a legitimate reason to change the target.
            if !error
                .downcast_ref::<io::Error>()
                .is_some_and(|e| e.kind() == io::ErrorKind::NotFound)
            {
                self.error.replace(Some(format!("{name}: {error}")));
            }
            error.to_string()
        })
    }
}

#[derive(Serialize, Deserialize)]
struct Model {
    entry: String,
    sources: Sources,
    imports: Edges,
}

impl Model {
    fn read(root: &Path, entry: String) -> Result<Self> {
        let files = Recording {
            root: root.canonicalize()?,
            sources: RefCell::default(),
            error: RefCell::default(),
        };
        let source = files.read(&entry)?;
        let parsed = spock_syntax::parse(&source).map_err(|d| d.message)?;
        let imports =
            spock_types::resolved_imports(&parsed, &entry, &SourceRoot::new("model"), &files)
                .map_err(|d| d.message)?;
        if let Some(error) = files.error.into_inner() {
            return Err(error.into());
        }
        Ok(Self { entry, sources: files.sources.into_inner(), imports })
    }
}

pub(super) struct Snapshot {
    temp: TempDir,
    model: Model,
    pending: PathBuf,
}

impl Snapshot {
    pub(super) fn prepare(spec: &str, dir: &Path) -> Result<Self> {
        let pending = pending(dir)?;
        if pending.try_exists()? {
            return Err("another capture is pending".into());
        }
        let path = std::path::absolute(spec)?;
        let root = SourceRoot::infer(&path);
        let suffix = path.strip_prefix(root.dir())?.to_str().ok_or("non-UTF-8 path")?;
        let entry = format!("model/{suffix}");
        let model = Model::read(root.dir(), entry)?;
        // Drive infers its root from a directory named spec, even for nested entries.
        let temp = private_dir(&std::env::temp_dir())?;
        for (name, text) in &model.sources {
            write(
                &temp.path().join("spec"),
                name.strip_prefix("model/").ok_or("bad source")?,
                text.as_bytes(),
            )?;
        }
        Ok(Self { temp, model, pending })
    }

    pub(super) fn spec(&self) -> Result<String> {
        let suffix = self.model.entry.strip_prefix("model/").ok_or("bad entry")?;
        Ok(self.temp.path().join("spec").join(suffix).to_str().ok_or("non-UTF-8 path")?.to_owned())
    }
}

#[derive(Serialize, Deserialize)]
struct Pending {
    model: Model,
    instance: String,
    campaign: Value,
    alphabet: Vec<Value>,
    checker: String,
    done: String,
}

/// Keep only the current seed. Reconstruct each event from the actual request
/// and reply before the adapter converts them to Drive's in-process types.
pub(super) struct Capture {
    program: Program,
    seed: Option<u64>,
    inputs: Vec<Value>,
    trace: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Start<'a> {
    #[serde(borrow)]
    state: &'a RawValue,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Took<'a> {
    applied: String,
    #[serde(borrow)]
    state: &'a RawValue,
    #[serde(default, rename = "why")]
    _why: String,
    #[serde(default, rename = "saw", deserialize_with = "no_observations")]
    _saw: (),
}

// Only absence gets the default. A present null must fail like any other non-array.
fn no_observations<'de, D: serde::Deserializer<'de>>(d: D) -> std::result::Result<(), D::Error> {
    if Vec::<serde::de::IgnoredAny>::deserialize(d).is_ok_and(|saw| saw.is_empty()) {
        Ok(())
    } else {
        Err(serde::de::Error::custom("capture requires `saw` to be omitted or an empty array"))
    }
}

impl Capture {
    pub(super) fn new(program: Program) -> Self {
        Self { program, seed: None, inputs: Vec::new(), trace: String::new() }
    }

    pub(super) fn answer(&mut self, request: &Value, line: &str) -> Result<Value> {
        if !line.ends_with('\n') {
            return Err("incomplete or oversized reply".into());
        }
        let state = if let Some(start) = request.get("start") {
            self.seed = start["seed"].as_u64();
            self.inputs.clear();
            self.trace.clear();
            serde_json::from_str::<Start>(line)?.state
        } else {
            let reply: Took = serde_json::from_str(line)?;
            if reply.applied != "took" {
                return Err("capture requires sequential took replies".into());
            }
            self.inputs.push(request["apply"].clone());
            reply.state
        };
        // The trace parser checks duplicate keys recursively, before conversion
        // to Value can erase them. Option::None remains a valid observation.
        let raw = format!(r#"{{"state":{}}}"#, state.get());
        spock_types::trace_line(&self.program, &raw, 1, true).map_err(|d| d.message)?;
        let answer: Value = serde_json::from_str(line)?;
        if !answer["state"].is_object() {
            return Err("missing state object".into());
        }
        let mut event = request.get("apply").cloned().unwrap_or_else(|| json!({}));
        event["state"] = answer["state"].clone();
        if !self.trace.is_empty() {
            self.trace.push('\n');
        }
        self.trace.push_str(&event.to_string());
        if self.trace.len() as u64 > LIMIT {
            return Err("trace too large".into());
        }
        Ok(answer)
    }

    pub(super) fn save(
        &self,
        snapshot: Snapshot,
        alphabet: &[Value],
        done: &Value,
        campaign: Value,
    ) -> Result<()> {
        if done["failure"] != "conformance"
            || self.seed.is_none()
            || done["seed"].as_u64() != self.seed
            || done["step"] != self.inputs.len()
            || done["inputs"].as_array() != Some(&self.inputs)
            || done["trace"] != self.trace
        {
            return Err("terminal report does not match the took prefix".into());
        }
        let pending = Pending {
            model: snapshot.model,
            instance: self.program.model.name.clone(),
            campaign,
            alphabet: alphabet.to_vec(),
            checker: binary(&std::env::current_exe()?)?,
            done: digest(&serde_json::to_vec(done)?),
        };
        let bytes = serde_json::to_vec(&pending)?;
        if bytes.len() as u64 > LIMIT {
            return Err("capture too large".into());
        }
        let mut file = NamedTempFile::new_in(snapshot.pending.parent().ok_or("missing parent")?)?;
        file.write_all(&bytes)?;
        file.flush()?;
        file.as_file().sync_all()?;
        drop(file.persist_noclobber(snapshot.pending)?);
        writeln!(io::stderr().lock(), "capture {}", digest(&bytes))?;
        Ok(())
    }
}

/// A projection is versioned separately from protocol 1. The trace reader
/// accepts partial observations, but a capture must cover the whole projection.
#[derive(Deserialize, Serialize)]
enum Mapping {
    #[serde(rename = "cache/1")]
    Cache,
    #[serde(rename = "tally-system/1")]
    TallySystem,
    #[serde(rename = "tally-server/1")]
    TallyServer,
}

impl Mapping {
    fn fields(&self) -> &'static [&'static str] {
        match self {
            Self::Cache => &["durable", "pending"],
            Self::TallySystem => {
                &["store.total", "store.counts", "local", "sent", "ack", "display", "net.pending"]
            }
            Self::TallyServer => &["store.total", "store.counts"],
        }
    }

    // Compare the entire input domain, including disabled actions. The handshake's
    // order is recorded separately and does not determine adapter compatibility.
    fn check_model(&self, program: &Program, alphabet: &[Value]) -> Result<()> {
        let (instance, next, invariants): (_, _, &[&str]) = match self {
            Self::Cache => ("hook", "State::on_request", &[]),
            Self::TallyServer => ("server", "State::submissions", &["State::exact_tally"]),
            Self::TallySystem => (
                "system",
                "State::next",
                &["State::exact_tally", "State::consistent_clients", "State::display_never_falls"],
            ),
        };
        let model = &program.model;
        if model.name != instance
            || program.actions[model.next.index()].name != next
            || !invariants
                .iter()
                .all(|name| model.invariants.iter().any(|id| program.fns[id.index()].name == *name))
        {
            return Err("incompatible model instance or checks for mapping".into());
        }

        let mut expected = Vec::new();
        let mut add = |action: &str, args: Value| {
            expected.push(json!({"action":format!("State::{action}"), "args":args}));
        };
        match self {
            Self::Cache => {
                for key in ["a", "b", "c"] {
                    for value in ["x", "y"] {
                        add("put", json!([key, value]));
                    }
                }
                add("flush", json!([]));
            }
            Self::TallyServer => {
                for device in 0..=1 {
                    for count in 0..=3 {
                        add("submit", json!([device, count]));
                    }
                }
            }
            Self::TallySystem => {
                for device in 0..=1 {
                    for action in ["increment", "send", "retry", "refresh"] {
                        add(action, json!([device]));
                    }
                    for count in 1..=3 {
                        add("deliver", json!([device, count]));
                        add("drop", json!([device, count]));
                    }
                }
            }
        }
        if alphabet.len() != expected.len()
            || !expected.iter().all(|input| alphabet.contains(input))
        {
            return Err("incompatible input alphabet for mapping".into());
        }
        Ok(())
    }

    fn check_fields(
        &self,
        program: &Program,
        observed: &[String],
        required: Vec<String>,
        all_fields: bool,
    ) -> Result<()> {
        // These mappings observe State leaves and immediate handler leaves. Use
        // trace's coverage rule for parent names, including unmapped siblings.
        let mut suite = CoverageSuite::new();
        for field in program.state_fields() {
            if let Type::Def(id) = program.ty(field.ty)
                && let TypeDefKind::Struct(children) = &program.def(*id).kind
            {
                suite
                    .spec_fields
                    .extend(children.iter().map(|f| format!("{}.{}", field.name, f.name)));
            } else {
                suite.spec_fields.push(field.name.clone());
            }
        }
        suite.observed_fields.extend(observed.iter().cloned());
        suite.check_coverage(&Coverage { fields: required, all_fields, ..Coverage::default() })?;
        let fields = self.fields();
        if fields.len() != observed.len()
            || !fields.iter().all(|key| observed.iter().any(|f| f == key))
        {
            return Err("mapping fields differ from the selected version".into());
        }
        Ok(())
    }

    fn check_state(&self, state: &Value, initial: bool) -> Result<()> {
        let width = |object: &Value, n| object.as_object().is_some_and(|m| m.len() == n);
        match self {
            Self::Cache => {
                if !width(state, 2) {
                    return Err("expected durable and pending".into());
                }
                for field in self.fields() {
                    let map = &state[*field];
                    for key in ["a", "b", "c"] {
                        let value = map.get(key).ok_or("incomplete cache map")?;
                        if !width(map, 3) || (initial && !value.is_null()) {
                            return Err("invalid cache observation".into());
                        }
                    }
                }
            }
            Self::TallySystem | Self::TallyServer => {
                let system = matches!(self, Self::TallySystem);
                if !width(state, if system { 6 } else { 1 })
                    || !width(&state["store"], 2)
                    || (initial && state["store"]["total"] != 0)
                {
                    return Err("invalid Tally observation".into());
                }
                for field in self.fields() {
                    if matches!(*field, "store.total" | "net.pending") {
                        continue;
                    }
                    let value = if *field == "store.counts" {
                        &state["store"]["counts"]
                    } else {
                        &state[*field]
                    };
                    if !value.as_array().is_some_and(|a| a.len() == 2)
                        || (initial && value != &json!([0, 0]))
                    {
                        return Err(format!("invalid Tally field {field}").into());
                    }
                }
                if system {
                    let queue: Vec<[u64; 2]> =
                        serde_json::from_value(state["net"]["pending"].clone())?;
                    if !width(&state["net"], 1)
                        || (initial && !queue.is_empty())
                        || queue.windows(2).any(|p| p[0] >= p[1])
                        || queue.iter().any(|[d, c]| *d > 1 || !(1..=3).contains(c))
                    {
                        return Err("invalid Tally queue".into());
                    }
                }
            }
        }
        Ok(())
    }
}

/// The host attests the checkout and reset. Its file lists are relative to the
/// trusted working directory. Only the resulting inventories enter the package.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt<'a> {
    #[serde(borrow)]
    done: &'a RawValue,
    done_count: usize,
    eof: bool,
    checker_exit: i32,
    adapter_exit: i32,
    capture: String,
    reset: String,
    reset_ok: bool,
    checker_revision: String,
    rust: String,
    driver: Driver,
    target: Target,
    runtime: Runtime,
    mapping: Mapping,
    mapping_sources: Vec<String>,
    fields: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Driver {
    name: String,
    source: Vec<String>,
    binary: PathBuf,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Target {
    repo: String,
    revision: String,
    tree: Vec<String>,
    backend: String,
    editable: String,
    binary: PathBuf,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Runtime {
    platform: String,
    dependencies: Vec<String>,
    bug_flag: bool,
    #[serde(default)]
    service: Option<String>,
    #[serde(default)]
    swift: Option<String>,
    #[serde(default)]
    build_flags: Vec<String>,
    #[serde(default)]
    environment: BTreeMap<String, String>,
    #[serde(default)]
    random_sources: Vec<String>,
    #[serde(default)]
    fixtures: Vec<String>,
}

// Composite digests use compact JSON with lowercase \u00xx even for short escapes.
fn composite(rows: &impl Serialize) -> Result<String> {
    let bytes = serde_json::to_vec(rows)?;
    let mut hash = blake3::Hasher::new();
    let mut iter = bytes.into_iter();
    while let Some(byte) = iter.next() {
        if byte == b'\\' {
            let next = iter.next().ok_or("incomplete escape")?;
            hash.update(match next {
                b'b' => br"\u0008",
                b't' => br"\u0009",
                b'n' => br"\u000a",
                b'f' => br"\u000c",
                b'r' => br"\u000d",
                _ => {
                    hash.update(&[byte, next]);
                    continue;
                }
            });
        } else {
            hash.update(&[byte]);
        }
    }
    Ok(hash.finalize().to_hex().to_string())
}

fn inventory(names: &[String]) -> Result<Value> {
    let root = std::env::current_dir()?;
    let mut rows = Vec::new();
    for name in names {
        let path = root.join(relative(name)?);
        if path.canonicalize()? != path {
            return Err("inventory aliases and links are not supported".into());
        }
        #[cfg(unix)]
        let mode = {
            use std::os::unix::fs::PermissionsExt;
            path.metadata()?.permissions().mode() & 0o777
        };
        #[cfg(not(unix))]
        let mode = 0o644;
        rows.push((name, mode, binary(&path)?));
    }
    rows.sort();
    if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("duplicate inventory path".into());
    }
    Ok(json!([composite(&rows)?, rows]))
}

impl Receipt<'_> {
    fn validate(&self) -> Result<()> {
        if !self.eof
            || self.done_count != 1
            || self.checker_exit != 14
            || self.adapter_exit != 14
            || !self.reset_ok
            || self.reset.is_empty()
        {
            return Err("need a successful reset, one done, EOF and both exits 14".into());
        }
        for id in [&self.checker_revision, &self.target.revision] {
            if !matches!(id.len(), 40 | 64) || !id.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("expected a full Git revision".into());
            }
        }
        if self.driver.source.is_empty()
            || self.mapping_sources.is_empty()
            || !self.target.tree.contains(&self.target.editable)
            || self.fields.is_empty()
            || [
                &self.driver.name,
                &self.rust,
                &self.target.repo,
                &self.target.backend,
                &self.runtime.platform,
            ]
            .iter()
            .any(|s| s.is_empty())
        {
            return Err("incomplete host inventory".into());
        }
        Ok(())
    }

    fn check_observations(&self, trace: &str, campaign: &Value, program: &Program) -> Result<()> {
        self.mapping.check_fields(
            program,
            &self.fields,
            serde_json::from_value(campaign["require_fields"].clone())?,
            campaign["all_fields"] == true,
        )?;
        for (index, line) in trace.split('\n').enumerate() {
            let event: Value = serde_json::from_str(line)?;
            let state = &event["state"];
            self.mapping.check_state(state, index == 0)?;
            for field in &self.fields {
                if field.split('.').try_fold(state, |v, key| v.get(key)).is_none_or(Value::is_null)
                {
                    return Err(format!("missing mapped field {field}").into());
                }
            }
        }
        Ok(())
    }
}

fn batch(root: &Path, capture: &Pending, trace: &str, line: usize) -> Result<Vec<u8>> {
    let mut input = tempfile::tempfile()?;
    input.write_all(trace.as_bytes())?;
    input.rewind()?;
    let output = Command::new(std::env::current_exe()?)
        .current_dir(root)
        .args([
            "trace",
            "check",
            &capture.model.entry,
            "-",
            "--root",
            "model",
            "--model",
            &capture.instance,
            "--json",
            "--max-states",
        ])
        .arg(capture.campaign["max_states"].to_string())
        .stdin(input)
        .output()?;
    if output.status.code() != Some(14) {
        return Err(format!(
            "batch did not confirm divergence: {} {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        )
        .into());
    }
    let report: Value = serde_json::from_slice(&output.stdout)?;
    if report["outcome"]["kind"] != "diverges"
        || report["outcome"]["line"] != line
        || report["unchecked"] != json!([])
    {
        return Err("batch disagrees with the captured failure".into());
    }
    Ok(output.stdout)
}

fn model_bindings(program: &Program, tally: bool) -> Result<BTreeMap<&str, &str>> {
    let mut bindings: BTreeMap<_, _> = program
        .traits
        .iter()
        .map(|t| (t.name.as_str(), program.def(t.impl_type).name.as_str()))
        .collect();
    if tally {
        // F0014 effect bindings survive lowering as concrete State fields.
        let handler = |name: &str| -> Result<_> {
            let field =
                program.state_fields().iter().find(|f| f.name == name).ok_or("missing handler")?;
            let Type::Def(id) = program.ty(field.ty) else {
                return Err("expected a concrete handler".into());
            };
            Ok(program.def(*id))
        };
        let store = handler("store")?;
        let net = handler("net")?;
        if store.name != "Tally" || net.name != "Lossy" {
            return Err("incompatible Tally handlers".into());
        }
        bindings.insert("Store", &store.name);
        bindings.insert("Net", &net.name);
        let TypeDefKind::Struct(fields) = &store.kind else {
            return Err("expected a store".into());
        };
        let counts = fields.iter().find(|f| f.name == "counts").ok_or("missing counts")?;
        let Type::Seq(count) = program.ty(counts.ty) else {
            return Err("expected a sequence".into());
        };
        let Type::Range { lo, hi } = program.ty(*count) else {
            return Err("expected bounded counts".into());
        };
        let constants = crate::inputs::constants(program).ok_or("cannot resolve count bounds")?;
        if constants.get(lo.index()) != Some(&spock_ir::Value::Int(0))
            || constants.get(hi.index()) != Some(&spock_ir::Value::Int(3))
        {
            return Err("unexpected Tally bounds".into());
        }
    }
    Ok(bindings)
}

fn model_checks(program: &Program) -> Vec<&String> {
    program
        .model
        .invariants
        .iter()
        .chain(&program.model.step_properties)
        .map(|id| &program.fns[id.index()].name)
        // Drive rejects any unchecked property, and batch independently
        // confirms that list is empty. Keep one name per source declaration,
        // even when lowering splits it into multiple safety predicates.
        .chain(program.model.properties.iter().map(|property| &property.name))
        .collect()
}

fn seal(dir: &Path, receipt: Receipt<'_>) -> Result<String> {
    receipt.validate()?;
    let path = pending(dir)?;
    let bytes = bounded(regular(&path)?)?;
    if digest(&bytes) != receipt.capture {
        return Err("wrong capture digest".into());
    }
    let capture: Pending = serde_json::from_slice(&bytes)?;
    let received = receipt.done.get().as_bytes();
    if digest(received) != capture.done || binary(&std::env::current_exe()?)? != capture.checker {
        return Err("received done or checker differs from capture".into());
    }
    let done: Value = serde_json::from_slice(received)?;
    let trace = done["trace"].as_str().ok_or("missing trace")?;
    let events = trace.lines().count();

    let stage = private_dir(dir.parent().ok_or("missing parent")?)?;
    let root = stage.path();
    let model = &capture.model;
    let mut files = BTreeMap::new();
    for (name, text) in &model.sources {
        write(root, name, text.as_bytes())?;
        files.insert(name.as_str(), digest(text.as_bytes()));
    }
    let graph = composite(&(&model.entry, files.iter().collect::<Vec<_>>(), &model.imports))?;
    let staged = Model::read(&root.join("model"), model.entry.clone())?;
    if staged.imports != model.imports || staged.sources != model.sources {
        return Err("snapshot import resolution changed".into());
    }
    let spec = root.join(&model.entry);
    let (_, program) = crate::load_with_root(
        spec.to_str().ok_or("invalid path")?,
        Some(&capture.instance),
        Some(&root.join("model")),
        crate::in_color(&std::io::stderr()),
    )
    .map_err(|e| e.message)?;
    if crate::inputs::all(&program).0 != capture.alphabet {
        return Err("snapshot handshake changed".into());
    }
    let tally = matches!(receipt.mapping, Mapping::TallySystem | Mapping::TallyServer);
    receipt.mapping.check_model(&program, &capture.alphabet)?;
    receipt.check_observations(trace, &capture.campaign, &program)?;
    let bindings = model_bindings(&program, tally)?;
    let checks = model_checks(&program);
    let alphabet: Vec<_> = capture.alphabet.iter().map(|i| (&i["action"], &i["args"])).collect();

    let report = batch(root, &capture, trace, events)?;
    for (name, content) in [("done.json", received), ("report.json", &report)] {
        write(root, name, content)?;
        files.insert(name, digest(content));
    }
    let driver = receipt.driver;
    let target = receipt.target;
    let runtime = receipt.runtime;
    let mut manifest = json!({
        "format":"vrai-replay/1", "profile":"drive-took/1", "report_schema":"trace/32eb6f7",
        "entry":model.entry, "imports":model.imports, "graph":graph, "files":files,
        "model":capture.instance, "bindings":bindings, "checks":checks,
        "checker":{"version":env!("CARGO_PKG_VERSION"), "revision":receipt.checker_revision,
                   "binary":capture.checker, "lock":digest(include_bytes!(env!("SPOCK_LOCKFILE"))), "rust":receipt.rust},
        "driver":{"name":driver.name, "protocol":PROTOCOL, "source":inventory(&driver.source)?,
                  "binary":binary(&driver.binary)?, "alphabet":[composite(&alphabet)?,alphabet]},
        "target":{"repo":target.repo, "revision":target.revision, "tree":inventory(&target.tree)?,
                  "backend":target.backend, "editable":target.editable, "binary":binary(&target.binary)?},
        "runtime":{"platform":runtime.platform, "dependencies":inventory(&runtime.dependencies)?,
                   "service":runtime.service, "swift":runtime.swift, "bug_flag":runtime.bug_flag,
                   "build_flags":runtime.build_flags, "environment":runtime.environment,
                   "fixtures":runtime.fixtures, "random_sources":runtime.random_sources},
        "mapping":receipt.mapping, "mapping_digest":inventory(&receipt.mapping_sources)?,
        "fields":receipt.fields, "campaign":capture.campaign, "seed":done["seed"],
        "reset":receipt.reset, "reset_ok":true, "applies":done["step"], "events":events,
        "stop":"first_divergence", "step":done["step"], "line":events,
        "expected":"matches", "actual":"diverges", "coverage":"aborted",
        "receipt":{"done_count":1,"eof":true,"checker_exit":14,"adapter_exit":14,"batch_exit":14}
    });
    if tally {
        manifest["devices"] = json!([0, 1]);
        manifest["counts"] = json!([0, 3]);
    }
    let bytes = serde_json::to_vec(&manifest)?;
    write(root, "manifest.json", &bytes)?;
    fs::rename(root, dir)?;
    let _ = stage.keep();
    if let Err(error) = fs::remove_file(path) {
        eprintln!("could not remove pending capture: {error}");
    }
    Ok(digest(&bytes))
}

pub(super) fn finalize(dir: &Path) -> ExitCode {
    let run = || -> Result<String> {
        let bytes = bounded(io::stdin().lock())?;
        seal(dir, serde_json::from_slice(&bytes)?)
    };
    match run() {
        Ok(id) => {
            println!("{id}");
            Exit::Matches.into()
        }
        Err(error) => {
            eprintln!("spock trace experimental-finalize: {error}");
            Exit::Error.into()
        }
    }
}
