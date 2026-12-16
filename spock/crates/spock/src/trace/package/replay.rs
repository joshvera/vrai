//! F0024 experimental M2. The caller owns the original ID and the trusted
//! checker path. Never execute anything selected by the package.
use super::{
    Edges, Exit, LIMIT, Mapping, Model, PROTOCOL, Result, binary, bounded, composite, digest,
    model_bindings, model_checks, private_dir, regular, relative, write,
};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};
use spock_ir::Program;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Seek, Write},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

mod evidence;
use evidence::{Done, Report};

#[cfg(test)]
mod tests;

fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T> {
    let text = std::str::from_utf8(bytes)?;
    if !text.trim_start().starts_with('{') {
        return Err("expected JSON object".into());
    }
    let value = serde_json::from_str(text)?;
    spock_types::check_no_duplicate_json_keys(text)?;
    Ok(value)
}

// Serde can decode a struct from a positional array. Require the exact
// record shapes, including nested inputs, receipt, outcome and misses.
// Compare JSON values so whitespace and object key order are immaterial.
fn record<T: DeserializeOwned + Serialize>(bytes: &[u8]) -> Result<T> {
    let typed: T = decode(bytes)?;
    if serde_json::to_value(&typed)? != serde_json::from_slice::<Value>(bytes)? {
        return Err("unexpected record shape".into());
    }
    Ok(typed)
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    format: String,
    profile: String,
    report_schema: String,
    entry: String,
    imports: Edges,
    graph: String,
    files: BTreeMap<String, String>,
    model: String,
    bindings: BTreeMap<String, String>,
    checks: Vec<String>,
    checker: Checker,
    driver: Driver,
    target: Target,
    runtime: Runtime,
    mapping: Mapping,
    mapping_digest: Inventory,
    fields: Vec<String>,
    campaign: Campaign,
    seed: u64,
    reset: String,
    reset_ok: bool,
    applies: usize,
    events: usize,
    stop: String,
    step: usize,
    line: usize,
    expected: String,
    actual: String,
    coverage: String,
    receipt: Receipt,
    #[serde(skip_serializing_if = "Option::is_none")]
    devices: Option<[u32; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counts: Option<[u32; 2]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    extensions: Option<BTreeMap<String, Value>>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Checker {
    version: String,
    revision: String,
    binary: String,
    lock: String,
    rust: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Driver {
    name: String,
    protocol: u32,
    binary: String,
    source: Inventory,
    alphabet: (String, Vec<(String, Vec<Value>)>),
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Target {
    repo: String,
    revision: String,
    tree: Inventory,
    backend: String,
    editable: String,
    binary: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Runtime {
    platform: String,
    dependencies: Inventory,
    service: Option<String>,
    swift: Option<String>,
    bug_flag: bool,
    build_flags: Vec<String>,
    environment: BTreeMap<String, String>,
    fixtures: Vec<String>,
    random_sources: Vec<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Campaign {
    seeds: String,
    steps: u32,
    disabled_every: u32,
    max_states: usize,
    all_actions: bool,
    require_actions: Vec<String>,
    all_fields: bool,
    require_fields: Vec<String>,
    max_stutters: Option<usize>,
    unsupported: usize,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    done_count: usize,
    eof: bool,
    checker_exit: i32,
    adapter_exit: i32,
    batch_exit: i32,
}

#[derive(Deserialize, Serialize)]
struct Inventory(String, Vec<(String, u32, String)>);

impl Inventory {
    fn validate(&self, allow_empty: bool) -> Result<()> {
        if (!allow_empty && self.1.is_empty())
            || self.1.windows(2).any(|pair| pair[0].0 >= pair[1].0)
            || composite(&self.1)? != self.0
        {
            return Err("invalid inventory or digest".into());
        }
        for (path, mode, hash) in &self.1 {
            relative(path)?;
            if *mode > 0o777 || blake3::Hash::from_hex(hash).is_err() {
                return Err("invalid inventory row".into());
            }
        }
        Ok(())
    }
}

impl Manifest {
    fn validate(&self) -> Result<()> {
        let tally = !matches!(self.mapping, Mapping::Cache);
        if self.format != "vrai-replay/1"
            || self.profile != "drive-took/1"
            || self.report_schema != "trace/32eb6f7"
            || self.driver.protocol != PROTOCOL
            || self.checker.version != env!("CARGO_PKG_VERSION")
            || self.checker.lock != digest(include_bytes!(env!("SPOCK_LOCKFILE")))
            || self.devices != tally.then_some([0, 1])
            || self.counts != tally.then_some([0, 3])
            || self.campaign.unsupported != 0
        {
            return Err("unsupported package, checker or mapping bounds".into());
        }
        let receipt = &self.receipt;
        if !self.reset_ok
            || self.reset.is_empty()
            || !receipt.eof
            || receipt.done_count != 1
            || receipt.checker_exit != 14
            || receipt.adapter_exit != 14
            || receipt.batch_exit != 14
            || self.stop != "first_divergence"
            || self.expected != "matches"
            || self.actual != "diverges"
            || self.coverage != "aborted"
        {
            return Err("inconsistent terminal receipt".into());
        }
        let (start, end) = self.campaign.seeds.split_once("..").ok_or("expected seed range")?;
        if !(start.parse::<u64>()?..end.parse::<u64>()?).contains(&self.seed)
            || self.step > self.campaign.steps as usize
            || self.step == 0
            || self.step != self.applies
            || self.step.checked_add(1) != Some(self.events)
            || self.events != self.line
        {
            return Err("invalid seed or terminal counts".into());
        }
        for revision in [&self.checker.revision, &self.target.revision] {
            if !matches!(revision.len(), 40 | 64)
                || !revision.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err("invalid revision".into());
            }
        }
        if [
            &self.driver.name,
            &self.target.repo,
            &self.target.backend,
            &self.checker.rust,
            &self.runtime.platform,
        ]
        .iter()
        .any(|s| s.is_empty())
            || !self.target.tree.1.iter().any(|row| row.0 == self.target.editable)
            || blake3::Hash::from_hex(&self.driver.binary).is_err()
            || blake3::Hash::from_hex(&self.target.binary).is_err()
        {
            return Err("incomplete host inventory".into());
        }
        self.driver.source.validate(false)?;
        self.target.tree.validate(false)?;
        self.mapping_digest.validate(false)?;
        self.runtime.dependencies.validate(true)
    }

    fn program(&self, root: &Path) -> Result<Program> {
        let model = Model::read(&root.join("model"), self.entry.clone())?;
        let sources: Vec<_> =
            model.sources.iter().map(|(k, v)| (k, digest(v.as_bytes()))).collect();
        if sources.len() + 2 != self.files.len()
            || model.imports != self.imports
            || composite(&(&self.entry, sources, &model.imports))? != self.graph
        {
            return Err("source graph disagrees with snapshot".into());
        }
        let spec = root.join(&self.entry);
        let (_, program) = crate::load_with_root(
            spec.to_str().ok_or("invalid entry")?,
            Some(&self.model),
            Some(&root.join("model")),
            crate::in_color(&std::io::stderr()),
        )
        .map_err(|e| e.message)?;
        self.mapping
            .check_fields(
                &program,
                &self.fields,
                self.campaign.require_fields.clone(),
                self.campaign.all_fields,
            )
            .map_err(|e| format!("campaign fields: {e}"))?;
        let (alphabet, omitted) = crate::inputs::all(&program);
        self.mapping.check_model(&program, &alphabet)?;
        let (hash, declared) = &self.driver.alphabet;
        let bindings = model_bindings(&program, !matches!(self.mapping, Mapping::Cache))?;
        if self.model != program.model.name
            || !omitted.is_empty()
            || !alphabet
                .into_iter()
                .eq(declared.iter().map(|(action, args)| json!({"action":action,"args":args})))
            || !spock_engine::trace::unchecked(&program).is_empty()
            || composite(declared)? != *hash
            || !model_checks(&program).into_iter().eq(&self.checks)
            || !bindings
                .iter()
                .map(|(&k, &v)| (k, v))
                .eq(self.bindings.iter().map(|(k, v)| (k.as_str(), v.as_str())))
        {
            return Err("instance, bindings, checks or ordered alphabet changed".into());
        }
        Ok(program)
    }
}

// Walk actual directory entries, including empty directories. Only the verified
// bytes go to the private root, so neither resolution nor batch reopens the input.
fn snapshot(dir: &Path, root: &Path, manifest: &Manifest) -> Result<(Done, Report)> {
    let mut remaining: BTreeSet<_> = manifest.files.keys().map(String::as_str).collect();
    if remaining.len() > 1026
        || !remaining.contains("done.json")
        || !remaining.contains("report.json")
    {
        return Err("invalid package file set".into());
    }
    let mut dirs = BTreeSet::new();
    for &name in &remaining {
        let path = relative(name)?;
        if !matches!(name, "done.json" | "report.json") && !name.starts_with("model/") {
            return Err("unexpected payload".into());
        }
        dirs.extend(path.ancestors().skip(1).filter(|p| !p.as_os_str().is_empty()));
    }
    let mut todo = vec![PathBuf::new()];
    let mut size = 0;
    let mut done = None;
    let mut report = None;
    while let Some(parent) = todo.pop() {
        for entry in fs::read_dir(dir.join(&parent))? {
            let entry = entry?;
            let path = parent.join(entry.file_name());
            let name = path.to_str().ok_or("invalid package path")?;
            let kind = entry.file_type()?;
            if kind.is_dir() && dirs.remove(path.as_path()) {
                todo.push(path);
                continue;
            }
            if name == "manifest.json" && kind.is_file() {
                continue;
            }
            if !kind.is_file() || !remaining.remove(name) {
                return Err(format!("unexpected file {name}").into());
            }
            let bytes = bounded(regular(&entry.path())?)?;
            if manifest.files.get(name) != Some(&digest(&bytes)) {
                return Err(format!("digest mismatch for {name}").into());
            }
            match name {
                "done.json" => done = Some(record(&bytes)?),
                "report.json" => report = Some(record(&bytes)?),
                _ => {
                    size += bytes.len() as u64;
                    if size > LIMIT {
                        return Err("model snapshot too large".into());
                    }
                    write(root, name, &bytes)?;
                }
            }
        }
    }
    if !remaining.is_empty() || !dirs.is_empty() {
        return Err("missing package file".into());
    }
    Ok((done.ok_or("missing done")?, report.ok_or("missing report")?))
}

fn confirm(dir: &Path, id: Option<&str>, checker: Option<&Path>) -> Result<Value> {
    let id = id.filter(|s| !s.is_empty()).ok_or("missing original package ID")?;
    if !dir.symlink_metadata()?.is_dir() {
        return Err("expected package directory".into());
    }
    let bytes = bounded(regular(&dir.join("manifest.json"))?)?;
    if digest(&bytes) != id {
        return Err("original package ID mismatch".into());
    }
    let manifest: Manifest = record(&bytes)?;
    manifest.validate()?;
    let checker = match checker {
        Some(path) => std::path::absolute(path)?,
        None => std::env::current_exe()?,
    };
    if binary(&checker)? != manifest.checker.binary {
        return Err("checker binary mismatch".into());
    }
    let stage = private_dir(&std::env::temp_dir())?;
    let root = stage.path();
    let (done, saved) = snapshot(dir, root, &manifest)?;
    let program = manifest.program(root)?;
    let (trace, actual) = done.validate(&manifest, &program)?;
    saved.validate(&manifest, &program)?;

    let mut input = tempfile::tempfile()?;
    input.write_all(trace.as_bytes())?;
    input.rewind()?;
    let output = Command::new(checker)
        .current_dir(root)
        .args([
            "trace",
            "check",
            &manifest.entry,
            "-",
            "--root",
            "model",
            "--model",
            &manifest.model,
            "--json",
            "--max-states",
        ])
        .arg(manifest.campaign.max_states.to_string())
        .stdin(input)
        .output()?;
    if output.status.code() != Some(14) {
        return Err(format!("batch did not diverge: {}", output.status).into());
    }
    let fresh: Report = record(&output.stdout)?;
    fresh.validate(&manifest, &program)?;
    saved.compare(&fresh)?;
    Ok(json!({"version":1, "phase":"offline", "package_id":id, "kind":"implementation_divergence",
        "line":manifest.line, "actual":actual, "misses":fresh.outcome.misses}))
}

pub(in crate::trace) fn run(dir: &Path, id: Option<&str>, checker: Option<&Path>) -> ExitCode {
    let result = confirm(dir, id, checker).and_then(|result| {
        writeln!(std::io::stdout().lock(), "{result}")?;
        Ok(())
    });
    match result {
        Ok(()) => Exit::Diverges.into(),
        Err(error) => {
            let _ = writeln!(std::io::stderr().lock(), "spock trace experimental-replay: {error}");
            Exit::Error.into()
        }
    }
}
