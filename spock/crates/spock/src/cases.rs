//! Case files (RFD0016): what `spock check --cover F --cases DIR` writes, and what `spock cases
//! check DIR` re-checks against the spec.
//!
//! Every goal of a coverage report gets an `id`: twelve hex digits of a digest of the model's
//! name, the goal's family and action, the source text it is about (a require's condition, a
//! write's expression and its wrong version), and its place among the goals of the same action
//! with the same text. Text that parses as an expression is digested as its syntax tree, so
//! spacing, comments and redundant parentheses keep the id. An edit elsewhere in the spec keeps
//! the id; an edit of what the goal's own text says makes it a new
//! goal.
//!
//! Both files record the canonical entry and an explicit RFD0020 `root`
//! for imports or when the canonical entry would imply a different root.
//! `DIR/<id>.json` is one goal's case: `{version, spec, model, goal, family, action, describes,
//! source, drivable, inputs: [{action, args, expect}]}`, where `expect` is `taken`, `refused`
//! or `either` (a hidden step, which a driver can neither give nor wait for, so a case with one is
//! `drivable: false`). A case is never replaced: if a later run gives a goal different inputs,
//! the old case is kept and the run exits 21. `DIR/goals.json` is the manifest: every goal the
//! last run of each family had, its status, and its case file if there is one.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::io::Write as _;
use std::path::Path;
use std::process::ExitCode;

use serde_json::{Value, json};

use crate::{SPEC_ERROR, load_with_root, source_root};

/// The exit code of a case that conflicts with the spec, or with what a run now gives.
pub(crate) const CASE_CONFLICT: u8 = 21;

/// The manifest's file name.
const MANIFEST: &str = "goals.json";

/// The case files' format.
const VERSION: u64 = 1;

/// FNV-1a: small, and the same on every platform and build, as an id must be.
fn fnv1a(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// `text` with every run of whitespace one space, so reformatting keeps an id.
fn normalize(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// What an id digests of a goal's source text: its syntax tree when the text is an expression,
/// so spacing, comments and redundant parentheses (which the tree doesn't keep) don't change
/// the id (issue #71); else the whitespace-normalized text.
fn canonical(text: &str) -> String {
    match spock_syntax::parse_expr(text) {
        Ok(expr) => without_spans(&format!("{expr:?}")),
        Err(_) => normalize(text),
    }
}

/// A syntax tree's `Debug` text without its spans: `span: Span { lo: 3, hi: 9 }`.
fn without_spans(debug: &str) -> String {
    const SPAN: &str = "span: Span { lo: ";
    let mut out = String::with_capacity(debug.len());
    let mut rest = debug;
    while let Some(at) = rest.find(SPAN) {
        out.push_str(&rest[..at]);
        rest = &rest[at + SPAN.len()..];
        // Skip `N, hi: N }`.
        let end = rest.find('}').map_or(rest.len(), |i| i + 1);
        rest = &rest[end..];
        out.push_str("span");
    }
    out.push_str(rest);
    out
}

/// Every goal of `coverage`, by family, in report order: its entry and its identifying text.
fn goal_keys(coverage: &Value) -> Vec<(&'static str, Vec<String>)> {
    let s = |v: &Value| v.as_str().map(normalize).unwrap_or_else(|| v.to_string());
    let code = |v: &Value| v.as_str().map(canonical).unwrap_or_else(|| v.to_string());
    let mut keys = Vec::new();
    for e in coverage["guards"].as_array().into_iter().flatten() {
        keys.push(("guard", vec![s(&e["action"]), code(&e["condition"])]));
    }
    for e in coverage["arms"].as_array().into_iter().flatten() {
        keys.push(("arm", vec![s(&e["kind"]), code(&e["decision"]), e["arm"].to_string()]));
    }
    for e in coverage["writes"].as_array().into_iter().flatten() {
        keys.push((
            "write",
            vec![s(&e["action"]), code(&e["expression"]), s(&e["op"]), code(&e["with"])],
        ));
    }
    for e in coverage["negated_guards"].as_array().into_iter().flatten() {
        let mut parts = vec![s(&e["action"])];
        let conditions = e["conditions"].as_array().into_iter().flatten();
        parts.extend(conditions.map(|c| code(&c["condition"])));
        keys.push(("negated_guard", parts));
    }
    for e in coverage["history"].as_array().into_iter().flatten() {
        keys.push((
            "history",
            vec![s(&e["goal"]), code(&e["body"]), s(&e["carrier"]), s(&e["stage"])],
        ));
    }
    keys
}

/// The id of each goal of `coverage`, in [`goal_keys`]' order.
pub(crate) fn ids(model: &str, coverage: &Value) -> Result<Vec<String>, String> {
    key_ids(model, goal_keys(coverage))
}

fn key_ids(model: &str, keys: Vec<(&str, Vec<String>)>) -> Result<Vec<String>, String> {
    let mut seen: HashMap<(String, Vec<String>), usize> = Default::default();
    let mut taken: HashMap<String, Vec<String>> = Default::default();
    let mut out = Vec::new();
    for (family, key) in keys {
        let n = seen.entry((family.to_string(), key.clone())).or_default();
        let occurrence = *n;
        *n += 1;
        let mut text = format!("{model}\0{family}");
        for part in &key {
            text.push('\0');
            text.push_str(part);
        }
        text.push_str(&format!("\0{occurrence}"));
        let id = format!("{:012x}", fnv1a(text.as_bytes()) >> 16);
        let mut full = vec![family.to_string()];
        full.extend(key);
        if let Some(other) = taken.insert(id.clone(), full.clone())
            && other != full
        {
            return Err(format!("two goals have the id {id}: {other:?} and {full:?}"));
        }
        out.push(id);
    }
    Ok(out)
}

/// Adds an `id` to every goal of `coverage`.
pub(crate) fn add_ids(model: &str, coverage: &mut Value) -> Result<(), String> {
    let mut ids = ids(model, coverage)?.into_iter();
    let mut set = |e: &mut Value| {
        if let Some(map) = e.as_object_mut() {
            map.insert("id".into(), ids.next().expect("an id per goal").into());
        }
    };
    // `get_mut`, not indexing: indexing a missing family would add it as `null`.
    for key in ["guards", "arms", "writes", "negated_guards", "history"] {
        if let Some(goals) = coverage.get_mut(key).and_then(Value::as_array_mut) {
            goals.iter_mut().for_each(&mut set);
        }
    }
    if let Some(entries) = coverage.get_mut("history").and_then(Value::as_array_mut) {
        // Bind the whole prefix, even when an earlier predicate changes under the same name.
        let ids: Vec<_> = entries.iter().map(|e| e["id"].clone()).collect();
        for entry in entries {
            if let Some(hits) = entry.get_mut("stages").and_then(Value::as_array_mut) {
                for (hit, id) in hits.iter_mut().zip(&ids) {
                    hit["id"] = id.clone();
                }
            }
        }
    }
    Ok(())
}

/// One goal of a run: what the manifest lists, and its case's inputs if it has one.
struct Goal {
    id: String,
    family: &'static str,
    action: Value,
    describes: Value,
    status: String,
    inputs: Option<Vec<Value>>,
    stages: Option<Value>,
}

/// The goals of a coverage report that [`add_ids`] gave ids, with their cases' inputs.
fn goals(coverage: &Value) -> Vec<Goal> {
    // A step a driver neither gives nor waits for (F0011): its case can't say it is taken.
    let roles = coverage["roles"].as_object().into_iter().flatten();
    let hidden: Vec<&str> =
        roles.filter(|(_, role)| role["seen"] == "hidden").map(|(name, _)| name.as_str()).collect();
    let input = |step: &Value, expect: &str| {
        let action = step["action"].as_str().unwrap_or_default();
        let expect = if hidden.contains(&action) { "either" } else { expect };
        let args = if step["args"].is_null() { json!([]) } else { step["args"].clone() };
        json!({ "action": step["action"], "args": args, "expect": expect })
    };
    let trace = |e: &Value| -> Vec<Value> {
        let steps = e["trace"].as_array().into_iter().flatten();
        steps.filter(|step| step["action"].is_string()).map(|step| input(step, "taken")).collect()
    };
    let status = |e: &Value| e["status"].as_str().unwrap_or("reached").to_string();
    let mut out = Vec::new();
    let mut goal = |e: &Value, action: &Value, family, describes: Value, inputs| {
        out.push(Goal {
            id: e["id"].as_str().expect("an id").to_string(),
            family,
            action: action.clone(),
            describes,
            status: status(e),
            stages: e.get("stages").cloned(),
            inputs,
        })
    };
    for (key, family) in [("guards", "guard"), ("negated_guards", "negated_guard")] {
        for e in coverage[key].as_array().into_iter().flatten() {
            let inputs = (!e["probe"].is_null()).then(|| {
                let mut steps = trace(e);
                steps.push(input(&e["probe"], "refused"));
                steps
            });
            let describes = if let Some(conditions) = e["conditions"].as_array() {
                Value::Array(conditions.iter().map(|c| c["condition"].clone()).collect())
            } else {
                e["condition"].clone()
            };
            goal(e, &e["action"], family, describes, inputs);
        }
    }
    for e in coverage["writes"].as_array().into_iter().flatten() {
        let inputs = (!e["input"].is_null()).then(|| {
            let mut steps = trace(e);
            steps.push(input(&e["input"], "taken"));
            steps
        });
        let describes = json!({ "expression": e["expression"], "with": e["with"] });
        goal(e, &e["action"], "write", describes, inputs);
    }
    for e in coverage["history"].as_array().into_iter().flatten() {
        let inputs = e["trace"].as_array().map(|steps| {
            steps
                .iter()
                .skip(1)
                .map(|step| {
                    let mut item = input(step, "taken");
                    item["expect"] = "taken".into();
                    item
                })
                .collect()
        });
        goal(e, &e["goal"], "history", e["body"].clone(), inputs);
    }
    out
}

/// What writing the cases did, by file name.
#[derive(Default)]
pub(crate) struct Written {
    written: Vec<String>,
    identical: Vec<String>,
    /// Cases already there whose inputs this run gives differently: kept, and exit 21.
    pub(crate) conflicts: Vec<String>,
}

impl Written {
    pub(crate) fn summary(&self, dir: &Path, missed: usize, depth: usize) -> String {
        let mut text = format!(
            "wrote {} new case{} to {} ({} already there",
            self.written.len(),
            if self.written.len() == 1 { "" } else { "s" },
            dir.display(),
            self.identical.len() + self.conflicts.len()
        );
        if !self.conflicts.is_empty() {
            text += &format!(", {} different", self.conflicts.len());
        }
        text += ")";
        if missed > 0 {
            text += &format!(
                "; {missed} goal{} not reached within the budget (no witness of {depth} inputs \
                 or fewer) have no case yet",
                if missed == 1 { "" } else { "s" }
            );
        }
        text
    }

    pub(crate) fn json(&self, dir: &Path) -> Value {
        json!({
            "dir": dir.display().to_string(),
            "written": self.written,
            "identical": self.identical,
            "conflicts": self.conflicts,
        })
    }
}

/// Writes `text` to `path` whole, via a file of its own: a run killed while writing leaves no
/// half a file. With `replace`, an existing file is replaced; without, it is an error
/// ([`std::io::ErrorKind::AlreadyExists`]).
fn write_whole(path: &Path, text: &str, replace: bool) -> std::io::Result<()> {
    let dir = path.parent().expect("a file in a directory");
    let name = path.file_name().expect("a file name").to_string_lossy();
    let temp = dir.join(format!(".{name}.{}.tmp", std::process::id()));
    let written = std::fs::File::create(&temp)
        .and_then(|mut file| {
            file.write_all(text.as_bytes())?;
            file.sync_all()
        })
        .and_then(|()| {
            if replace { std::fs::rename(&temp, path) } else { std::fs::hard_link(&temp, path) }
        });
    let _ = std::fs::remove_file(&temp);
    written
}

#[derive(serde::Deserialize, PartialEq, Eq)]
struct SpecIdentity {
    spec: String,
    root: Option<String>,
}

impl SpecIdentity {
    fn resolve(spec: &str, root: Option<&Path>, imported: bool) -> Result<Self, String> {
        let imports = source_root(spec, root).map_err(|e| e.to_string())?;
        let resolve = |path: &Path| {
            path.canonicalize()
                .map_err(|e| format!("resolving {}: {e}", path.display()))?
                .into_os_string()
                .into_string()
                .map_err(|_| "resolved path isn't UTF-8".to_owned())
        };
        let spec = resolve(Path::new(spec))?;
        let dir = imports.dir();
        let root = resolve(if dir.as_os_str().is_empty() { Path::new(".") } else { dir })?;
        // A single-file model with the default root needs no extra field.
        let inferred = spock_types::SourceRoot::infer(&spec);
        let root = (imported || inferred.dir() != Path::new(&root)).then_some(root);
        Ok(Self { spec, root })
    }

    // No entry spelling can tell us whether generation used --root.
    fn require_root(root: Option<&str>, imported: bool) -> Result<(), &'static str> {
        if imported && root.is_none() {
            return Err(
                "missing import root for an imported model. Please regenerate these cases in a fresh directory with the original import root",
            );
        }
        Ok(())
    }

    fn record(&self, value: &mut Value) {
        value["spec"] = self.spec.as_str().into();
        if let Some(root) = &self.root {
            value["root"] = root.as_str().into();
        }
    }

    fn check_existing(&self, path: &Path, old: &Self, imported: bool) -> Result<(), String> {
        Self::require_root(old.root.as_deref(), imported)
            .map_err(|message| format!("{}: {message}", path.display()))?;
        if self != old
            && *self != Self::resolve(&old.spec, old.root.as_deref().map(Path::new), imported)?
        {
            return Err(format!("{} belongs to a different spec or import root", path.display()));
        }
        Ok(())
    }
}

fn case_names(dir: &Path) -> Result<Vec<String>, String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("reading {}: {e}", dir.display()))?;
    let mut names = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("reading {}: {e}", dir.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.ends_with(".json") && name != MANIFEST && !name.starts_with('.') {
            names.push(name);
        }
    }
    names.sort();
    Ok(names)
}

/// Writes the cases and the manifest of a `--cover` run to `dir`. A case already there is
/// kept: with the same inputs it's skipped; with different inputs it's a conflict. A run the
/// budget stopped writes what it reached, the same cases a full run writes, so a larger budget
/// only adds files. The manifest keeps the goals of families this run didn't cover.
pub(crate) fn write(
    dir: &Path,
    spec: &str,
    root: Option<&Path>,
    program: &spock_ir::Program,
    families: &[&str],
    coverage: &Value,
) -> Result<Written, String> {
    let model = program.model.name.as_str();
    let imported = program.files.len() > 1;
    let identity = SpecIdentity::resolve(spec, root, imported)?;
    std::fs::create_dir_all(dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
    let manifest_path = dir.join(MANIFEST);
    let old: Option<Value> = match std::fs::read_to_string(&manifest_path) {
        Ok(text) => Some(
            serde_json::from_str(&text)
                .map_err(|e| format!("reading {}: {e}", manifest_path.display()))?,
        ),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("reading {}: {e}", manifest_path.display())),
    };
    if let Some(old) = &old
        && old["model"] != model
    {
        return Err(format!(
            "{} holds the cases of model {}, not {model}: give each model its own directory",
            dir.display(),
            old["model"]
        ));
    }
    // Validate even cases retained from other families before changing any
    // file. Older runs could mix aliases under the same canonical entry.
    if let Some(old) = &old {
        let stored = serde::Deserialize::deserialize(old)
            .map_err(|e| format!("reading {}: {e}", manifest_path.display()))?;
        identity.check_existing(&manifest_path, &stored, imported)?;
    }
    for name in case_names(dir)? {
        let path = dir.join(name);
        // A malformed file has no identity to migrate. Leave it to the
        // existing conflict path below, which keeps the file and exits 21.
        if let Ok(stored) = read_json::<SpecIdentity>(&path) {
            identity.check_existing(&path, &stored, imported)?;
        }
    }
    let mut out = Written::default();
    let mut listed = Vec::new();
    for goal in goals(coverage) {
        let name = format!("{}.json", goal.id);
        let path = dir.join(&name);
        if let Some(inputs) = &goal.inputs {
            let drivable = inputs.iter().all(|i| {
                i["expect"] != "either"
                    && !i["action"]
                        .as_str()
                        .is_some_and(|name| coverage["roles"][name]["seen"] == "hidden")
            });
            let mut case = json!({
                "version": VERSION,
                "model": model,
                "goal": goal.id,
                "family": goal.family,
                "action": goal.action,
                "describes": goal.describes,
                "source": "generated",
                "drivable": drivable,
                "inputs": inputs,
            });
            if let Some(stages) = &goal.stages {
                case["stages"] = stages.clone();
            }
            identity.record(&mut case);
            let text = serde_json::to_string_pretty(&case).expect("a case is JSON") + "\n";
            match write_whole(&path, &text, false) {
                Ok(()) => out.written.push(name.clone()),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    // Compare inputs, expectations and history hits: the spec's path or
                    // the text of the goal may be spelled differently by another run.
                    let kept: Option<Value> = std::fs::read_to_string(&path)
                        .ok()
                        .and_then(|t| serde_json::from_str(&t).ok());
                    if kept.is_some_and(|k| {
                        k["inputs"] == case["inputs"]
                            && k["stages"] == case["stages"]
                            && <SpecIdentity as serde::Deserialize>::deserialize(&k).is_ok()
                    }) {
                        out.identical.push(name.clone());
                    } else {
                        out.conflicts.push(name.clone());
                    }
                }
                Err(e) => return Err(format!("writing {}: {e}", path.display())),
            }
        }
        listed.push(json!({
            "id": goal.id,
            "family": goal.family,
            "action": goal.action,
            "describes": goal.describes,
            "status": goal.status,
            "case": path.exists().then_some(name),
        }));
    }
    for (family, key) in [
        ("action", "unreachable"),
        ("action", "unreachable_within_constraints"),
        ("action", "budget_exhausted"),
    ] {
        for action in coverage[key].as_array().into_iter().flatten() {
            listed.push(json!({
                "family": family,
                "action": action,
                "describes": action,
                "status": key,
                "case": null,
            }));
        }
    }
    let kept = old
        .as_ref()
        .and_then(|o| o["goals"].as_array())
        .into_iter()
        .flatten()
        .filter(|g| !families.contains(&g["family"].as_str().unwrap_or_default()))
        .cloned();
    let goals: Vec<Value> = kept.chain(listed).collect();
    let mut manifest = json!({
        "version": VERSION,
        "model": model,
        "complete": coverage["complete"],
        // Goals a cap kept out of this run's families: they have no case, and no entry.
        "truncated": coverage.get("truncated").cloned().unwrap_or(json!([])),
        "goals": goals,
    });
    identity.record(&mut manifest);
    let text = serde_json::to_string_pretty(&manifest).expect("a manifest is JSON") + "\n";
    write_whole(&manifest_path, &text, true)
        .map_err(|e| format!("writing {}: {e}", manifest_path.display()))?;
    Ok(out)
}

#[derive(clap::Args)]
pub struct CasesArgs {
    #[command(subcommand)]
    command: CasesCommand,
}

#[derive(clap::Subcommand)]
enum CasesCommand {
    /// Re-check each case in DIR against the spec: from some initial state, the model must
    /// take every input the case expects taken and refuse every input it expects refused.
    /// Exits 0 when every case agrees, 21 when one conflicts, and 150 for an error.
    Check(CheckArgs),
}

#[derive(clap::Args)]
struct CheckArgs {
    /// The directory `spock check --cover F --cases DIR` wrote.
    dir: std::path::PathBuf,
    /// The `.spock` file, if not the one the manifest names.
    #[arg(long, value_name = "FILE")]
    spec: Option<String>,
    /// Print the result as JSON.
    #[arg(long)]
    json: bool,
    /// Worker threads for checking the initial states.
    #[arg(long, value_name = "N")]
    workers: Option<usize>,
}

pub fn run(args: CasesArgs) -> ExitCode {
    match args.command {
        CasesCommand::Check(args) => check(&args),
    }
}

/// A case file, as [`write`] writes it. Anything else in the file is an error, so a typo or a
/// file from another tool is never read as a case that agrees.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseFile {
    version: u64,
    spec: String,
    root: Option<String>,
    model: String,
    goal: String,
    family: String,
    action: Value,
    describes: Value,
    #[allow(dead_code)]
    source: String,
    #[allow(dead_code)]
    drivable: bool,
    inputs: Vec<CaseInput>,
    #[cfg(feature = "experimental-history-goals")]
    stages: Option<Vec<HistoryStage>>,
}

#[cfg(feature = "experimental-history-goals")]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct HistoryStage {
    goal: String,
    id: String,
    input_index: usize,
    depth: usize,
    key: Value,
}

#[cfg(feature = "experimental-history-goals")]
struct HistoryProbes {
    probes: spock_engine::history::ReplayProbes,
    goals: Vec<Value>,
}

#[cfg(feature = "experimental-history-goals")]
impl HistoryProbes {
    fn new(sources: &spock_report::Sources<'_>) -> Result<Self, String> {
        use spock_engine::cover::{Family, plan};
        let program = sources.program;
        let stages = plan(program, &[Family::History]).history.ok_or("history unsupported")?;
        let mut coverage = json!({"history": spock_report::json::history(sources, &stages)?});
        add_ids(&program.model.name, &mut coverage)?;
        Ok(Self {
            probes: spock_engine::history::ReplayProbes::new(program),
            goals: serde_json::from_value(coverage["history"].take()).map_err(|e| e.to_string())?,
        })
    }

    fn check(
        &self,
        program: &spock_ir::Program,
        case: &CaseFile,
        options: &spock_engine::Options,
    ) -> Result<Option<(usize, String)>, String> {
        let hits = case.stages.as_deref().unwrap_or_default();
        let Some(last) = hits.last() else { return Err("missing history stages".into()) };
        if case.inputs.iter().any(|i| !matches!(i.expect, CaseExpect::Taken)) {
            return Err("history inputs must be taken".into());
        }
        // Insert observation steps at cumulative offsets. Keeping one frontier
        // rules out splicing hits from incompatible nondeterministic paths.
        let mut positions = Vec::new();
        let mut previous = 0;
        for (j, hit) in hits.iter().enumerate() {
            if hit.input_index > case.inputs.len()
                || hit.input_index.checked_sub(previous) != Some(hit.depth)
                || !self.goals.get(j).is_some_and(|g| g["id"] == hit.id && g["goal"] == hit.goal)
            {
                return Ok(Some((previous, format!("history stage {} no longer matches", j + 1))));
            }
            positions.push(hit.input_index + j);
            previous = hit.input_index;
        }
        if previous != case.inputs.len()
            || last.id != case.goal
            || case.action != last.goal
            || case.describes.as_str().map(canonical)
                != self.goals[hits.len() - 1]["body"].as_str().map(canonical)
        {
            return Ok(Some((previous, "wrong final history goal or offset".into())));
        }
        let expect = vec![spock_engine::walk::Expect::Taken; case.inputs.len() + hits.len()];
        let value = |v: &spock_engine::Value| spock_report::json::value_json(program, v);
        let matches =
            |i: usize, action: spock_ir::ActionId, values: &[spock_engine::Value]| match positions
                .binary_search(&i)
            {
                Ok(j) => {
                    action == self.probes.actions[j]
                        && match values {
                            [] => hits[j].key.is_null(),
                            [key] => value(key) == hits[j].key,
                            _ => false,
                        }
                }
                Err(before) => {
                    let input = &case.inputs[i - before];
                    program.actions.get(action.index()).is_some_and(|a| a.name == input.action)
                        && values.iter().map(value).eq(input.args.iter().cloned())
                }
            };
        let replay = spock_engine::walk::Replay {
            expect: &expect,
            matches: &matches,
            found: Default::default(),
        };
        let report = self.probes.replay(options, &replay, &positions);
        if report.outcome != spock_engine::Outcome::Ok {
            return Err(format!("history replay failed: {:?}", report.outcome));
        }
        let found = replay.found.lock().map_err(|_| "history replay interrupted")?;
        Ok(found.as_ref().map(|d| match positions.binary_search(&d.input) {
            Ok(j) => (
                hits[j].input_index,
                format!(
                    "history stage {} ({}) is false at this key and prefix",
                    j + 1,
                    hits[j].goal
                ),
            ),
            Err(before) => {
                (d.input - before, format!("input {} is not taken", d.input - before + 1))
            }
        }))
    }
}

/// A case file's model and inputs, for a command that replays them as taken (`spock reach
/// --inputs`). An input expected `refused` or `either` is an error: such a case isn't a
/// behavior of the model.
pub(crate) fn taken_inputs(json: Value) -> Result<(String, Vec<(String, Value)>), String> {
    let case: CaseFile = serde_json::from_value(json).map_err(|e| format!("a case file: {e}"))?;
    let inputs = case
        .inputs
        .into_iter()
        .enumerate()
        .map(|(i, input)| match input.expect {
            CaseExpect::Taken => Ok((input.action, Value::Array(input.args))),
            other => {
                Err(format!("input {i} ({}) is expected {}, not taken", input.action, other.name()))
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok((case.model, inputs))
}

/// One input of a case.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseInput {
    action: String,
    args: Vec<Value>,
    expect: CaseExpect,
}

#[derive(serde::Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum CaseExpect {
    Taken,
    Refused,
    Either,
}

impl CaseExpect {
    fn engine(self) -> spock_engine::walk::Expect {
        use spock_engine::walk::Expect;
        match self {
            CaseExpect::Taken => Expect::Taken,
            CaseExpect::Refused => Expect::Refused,
            CaseExpect::Either => Expect::Either,
        }
    }

    fn name(self) -> &'static str {
        match self {
            CaseExpect::Taken => "taken",
            CaseExpect::Refused => "refused",
            CaseExpect::Either => "either",
        }
    }
}

/// The manifest, as [`write`] writes it.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    version: u64,
    spec: String,
    root: Option<String>,
    model: String,
    #[allow(dead_code)]
    complete: Value,
    #[allow(dead_code)]
    #[serde(default)]
    truncated: Value,
    goals: Vec<Value>,
}

/// Reads a JSON file into `T`, saying which file failed and why.
fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, String> {
    let text =
        std::fs::read_to_string(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("reading {}: {e}", path.display()))
}

// Resolve the recorded identity against the spec being replayed, including
// duplicate occurrences. A different guard can refuse exactly the same input.
enum ProbeReplay {
    Guard(spock_ir::Program),
    Negated(spock_engine::cover::negated_guards::ReplayProbes),
}

struct Probes {
    replay: ProbeReplay,
    entries: HashMap<String, spock_engine::cover::RefusalProbe>,
}

impl Probes {
    fn new(sources: &spock_report::Sources<'_>, family: &str) -> Result<Self, String> {
        let (replay, probes) = match family {
            "guard" => {
                let (p, probes) = spock_engine::requires::replay_probes(sources.program);
                (ProbeReplay::Guard(p), probes)
            }
            "negated_guard" => {
                let (p, probes) =
                    spock_engine::cover::negated_guards::replay_probes(sources.program);
                (ProbeReplay::Negated(p), probes)
            }
            _ => return Err(format!("unknown refusal family {family}")),
        };
        let mut keys = Vec::new();
        for probe in &probes {
            let mut parts = vec![normalize(&sources.program.actions[probe.action.index()].name)];
            for &span in &probe.spans {
                let text = crate::require_text(sources, span).ok_or("missing guard source text")?;
                parts.push(canonical(&text));
            }
            keys.push((family, parts));
        }
        let ids = key_ids(&sources.program.model.name, keys)?;
        Ok(Self { replay, entries: ids.into_iter().zip(probes).collect() })
    }

    fn resolve(
        &self,
        case: &CaseFile,
        sources: &spock_report::Sources<'_>,
    ) -> Option<spock_ir::ActionId> {
        let probe = self.entries.get(&case.goal)?;
        let input = case.inputs.last()?;
        if !matches!(input.expect, CaseExpect::Refused)
            || case.inputs.iter().rev().skip(1).any(|i| matches!(i.expect, CaseExpect::Refused))
            || case.action != input.action
            || sources.program.actions[probe.action.index()].name != input.action
        {
            return None;
        }
        let conditions = match case.family.as_str() {
            "guard" => std::slice::from_ref(&case.describes),
            _ => case.describes.as_array()?.as_slice(),
        };
        if conditions.len() != probe.spans.len() {
            return None;
        }
        for (&span, condition) in probe.spans.iter().zip(conditions) {
            if canonical(&crate::require_text(sources, span)?) != canonical(condition.as_str()?) {
                return None;
            }
        }
        Some(probe.entry)
    }
}

fn same_spec(case: &CaseFile, manifest: &Manifest, imported: bool) -> bool {
    // Keep --spec usable when the recorded source has since moved.
    if case.spec == manifest.spec && case.root == manifest.root {
        return true;
    }
    matches!(
        (SpecIdentity::resolve(&case.spec, case.root.as_deref().map(Path::new), imported),
         SpecIdentity::resolve(&manifest.spec, manifest.root.as_deref().map(Path::new), imported)),
        (Ok(a), Ok(b)) if a == b
    )
}

fn check(args: &CheckArgs) -> ExitCode {
    let fail = |message: String| {
        eprintln!("spock cases check: {message}");
        ExitCode::from(SPEC_ERROR)
    };
    let manifest_path = args.dir.join(MANIFEST);
    let manifest: Manifest = match read_json(&manifest_path) {
        Ok(m) => m,
        Err(e) => return fail(e),
    };
    if manifest.version != VERSION {
        return fail(format!(
            "{} is version {}; this spock reads version {VERSION}",
            manifest_path.display(),
            manifest.version
        ));
    }
    // Inspect the entry before following imports under a guessed root. A
    // missing module there must not obscure the migration diagnostic. With
    // --spec, also check the original graph when its entry is still available.
    let recorded_imports = (manifest.root.is_none() || args.spec.is_some())
        && std::fs::read_to_string(&manifest.spec)
            .ok()
            .and_then(|text| spock_syntax::parse(&text).ok())
            .is_some_and(|file| {
                file.items.iter().any(|item| matches!(item, spock_syntax::ast::Item::Use(_)))
            });
    if let Err(message) = SpecIdentity::require_root(manifest.root.as_deref(), recorded_imports) {
        return fail(format!("{}: {message}", manifest_path.display()));
    }
    let model = Some(manifest.model.clone());
    // An explicit replacement spec starts its own source graph.
    let (spec, root) = match &args.spec {
        Some(path) => (path, None),
        None => (&manifest.spec, manifest.root.as_deref().map(Path::new)),
    };
    let (source, program) = match load_with_root(spec, model.as_deref(), root, false) {
        Ok(loaded) => loaded,
        Err(not) => {
            eprint!("{}", not.text);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let imported = recorded_imports || program.files.len() > 1;
    if let Err(message) = SpecIdentity::require_root(manifest.root.as_deref(), imported) {
        return fail(format!("{}: {message}", manifest_path.display()));
    }
    let sources = spock_report::Sources {
        spec,
        source: &source,
        program: &program,
        files: &spock_report::Disk,
        color: false,
    };
    let mut options = spock_engine::Options { progress: false, ..Default::default() };
    if let Some(n) = args.workers {
        options.workers = n;
    }
    #[cfg(feature = "experimental-history-goals")]
    let history = OnceCell::new();
    let guards = OnceCell::new();
    let negated = OnceCell::new();
    let names = match case_names(&args.dir) {
        Ok(names) => names,
        Err(e) => return fail(e),
    };
    let mut agree = Vec::new();
    let mut conflicts = Vec::new();
    for name in &names {
        let path = args.dir.join(name);
        let case: CaseFile = match read_json(&path) {
            Ok(c) => c,
            Err(e) => return fail(e),
        };
        // A case must be one this run of the manifest wrote: the same format, model and spec
        // (as the manifest names it, whatever `--spec` reads), and some inputs to check.
        let problem = if case.version != VERSION {
            Some(format!("is version {}; this spock reads version {VERSION}", case.version))
        } else if case.model != manifest.model {
            Some(format!("is a case of model {}, not {}", case.model, manifest.model))
        } else if let Err(message) = SpecIdentity::require_root(case.root.as_deref(), imported) {
            Some(message.to_owned())
        } else if !same_spec(&case, &manifest, imported) {
            Some(format!("is a case of a different spec or import root ({})", case.spec))
        } else if manifest.goals.iter().any(|g| g["id"] == case.goal && g["family"] != case.family)
        {
            Some("has a different family from its manifest goal".into())
        } else if case.inputs.is_empty()
            && !(cfg!(feature = "experimental-history-goals") && case.family == "history")
        {
            Some("has no inputs".into())
        } else if format!("{}.json", case.goal) != *name {
            Some(format!("names goal {}, but its file name says otherwise", case.goal))
        } else {
            None
        };
        if let Some(problem) = problem {
            return fail(format!("{} {problem}", path.display()));
        }
        #[cfg(feature = "experimental-history-goals")]
        if case.family == "history" {
            let probes = match history.get_or_init(|| HistoryProbes::new(&sources)) {
                Ok(p) => p,
                Err(e) => return fail(format!("{}: {e}", path.display())),
            };
            match probes.check(&program, &case, &options) {
                Ok(None) => agree.push(name.clone()),
                Ok(Some((input, why))) => conflicts.push((name.clone(), input, why)),
                Err(e) => return fail(format!("{}: {e}", path.display())),
            }
            continue;
        } else if case.stages.is_some() {
            return fail(format!("{}: unexpected history stages", path.display()));
        }
        let inputs = &case.inputs;
        let last = inputs.len() - 1;
        let mut expects: Vec<_> = inputs.iter().map(|i| i.expect.engine()).collect();
        let cache = match case.family.as_str() {
            "guard" => Some(&guards),
            "negated_guard" => Some(&negated),
            _ => None,
        };
        // Resolve the exact probe. Legacy guard cases look for one witness.
        // Whole-action refusals require this probe in every compatible state.
        let (target, entry) = if let Some(cache) = cache {
            let probes = match cache.get_or_init(|| Probes::new(&sources, &case.family)) {
                Ok(probes) => probes,
                Err(message) => return fail(format!("{}: {message}", path.display())),
            };
            let Some(entry) = probes.resolve(&case, &sources) else {
                conflicts.push((
                    name.clone(),
                    last,
                    format!("missing or mismatched refusal probe for goal {}", case.goal),
                ));
                continue;
            };
            if matches!(probes.replay, ProbeReplay::Guard(_)) {
                expects[last] = spock_engine::walk::Expect::Taken;
            }
            (Some(&probes.replay), Some(entry))
        } else {
            (None, None)
        };
        let matches = |i: usize, action: spock_ir::ActionId, values: &[spock_engine::Value]| {
            let input = &inputs[i];
            if let Some(probe) = entry.filter(|_| i == last) {
                if action != probe {
                    return false;
                }
            } else if !program.actions.get(action.index()).is_some_and(|a| a.name == input.action) {
                return false;
            }
            let got: Vec<Value> =
                values.iter().map(|v| spock_report::json::value_json(&program, v)).collect();
            input.args == got
        };
        let replay = spock_engine::walk::Replay {
            expect: &expects,
            matches: &matches,
            found: Default::default(),
        };
        let report = match target {
            Some(ProbeReplay::Negated(probes)) => probes.replay(&options, &replay),
            Some(ProbeReplay::Guard(target)) => spock_engine::replay(target, &options, &replay),
            None => spock_engine::replay(&program, &options, &replay),
        };
        match &report.outcome {
            spock_engine::Outcome::Ok => {}
            spock_engine::Outcome::Error { message, .. } => {
                return fail(format!("replaying {}: {message}", path.display()));
            }
            // The initial states break an invariant or a property: the spec has a bug to fix
            // before its cases mean anything.
            _ => {
                return fail(format!(
                    "replaying {}: the model's initial states fail its checks; run spock check",
                    path.display()
                ));
            }
        }
        match *replay.found.lock().expect("the replay") {
            None => agree.push(name.clone()),
            Some(d) => {
                let input = &inputs[d.input];
                let why = if entry.is_some() && d.input == last {
                    format!(
                        "input {} ({} {}) does not witness the recorded guard refusal",
                        last + 1,
                        input.action,
                        Value::Array(input.args.clone())
                    )
                } else if matches!(target, Some(ProbeReplay::Negated(_))) {
                    format!(
                        "input {} ({} {}) leaves no compatible state for the refusal",
                        d.input + 1,
                        input.action,
                        Value::Array(input.args.clone()),
                    )
                } else {
                    format!(
                        "input {} ({} {}) expects {}, but the model {} it",
                        d.input + 1,
                        input.action,
                        Value::Array(input.args.clone()),
                        input.expect.name(),
                        if d.taken { "takes" } else { "refuses" },
                    )
                };
                conflicts.push((name.clone(), d.input, why));
            }
        }
    }
    if args.json {
        let conflicts: Vec<Value> = conflicts
            .iter()
            .map(|(case, input, why)| json!({ "case": case, "input": input, "why": why }))
            .collect();
        let out = json!({
            "spec": spec,
            "model": program.model.name,
            "cases": names.len(),
            "agree": agree,
            "conflicts": conflicts,
        });
        println!("{out}");
    } else {
        for (case, _, why) in &conflicts {
            println!("conflict {case}: {why}");
        }
        println!(
            "{} of {} case{} agree with {spec}",
            agree.len(),
            names.len(),
            if names.len() == 1 { "" } else { "s" }
        );
    }
    if conflicts.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(CASE_CONFLICT) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "experimental-history-goals")]
    #[test]
    fn history_keeps_the_ordinary_report_manifest_and_cases_byte_identical() {
        use spock_engine::cover::{Family, cover};
        let spec = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../spock_engine/tests/fixtures/history_fork.spock"
        );
        let source = include_str!("../../spock_engine/tests/fixtures/history_fork.spock");
        let program = spock_types::load(spec, source, Some("m")).unwrap();
        let sources = spock_report::Sources {
            spec,
            source,
            program: &program,
            files: &spock_report::Disk,
            color: false,
        };
        let generate = |history| {
            let mut families = vec![Family::Actions, Family::Guards, Family::Writes];
            if history {
                families.push(Family::History);
            }
            let options = spock_engine::Options {
                workers: 1,
                progress: false,
                ..spock_engine::Options::exact()
            };
            let (mut report, covered) = cover(&program, &options, &families);
            let covered = covered.unwrap();
            assert!(covered.failure.is_none(), "{:?}", covered.failure);
            assert_eq!(covered.history.is_some(), history);
            assert!(!covered.guards.as_ref().unwrap().is_empty());
            assert!(!covered.writes.as_ref().unwrap().is_empty());
            assert_eq!(covered.history_searches, if history { 2 } else { 0 });
            // Fix the two clocks and output directory at the serialization
            // boundary. Compare every field of the ordinary reports.
            report.elapsed = std::time::Duration::ZERO;
            let mut text = crate::cover_text(&sources, &report, Some(&covered));
            let mut value = crate::cover_value(&sources, &report, Some(&covered), 0.0).unwrap();
            if history {
                let coverage = value["coverage"].as_object_mut().unwrap();
                assert_eq!(coverage.remove("history").unwrap().as_array().unwrap().len(), 2);
                assert_eq!(coverage.remove("history_searches").unwrap(), 2);
                let start = text.find("experimental history:").unwrap();
                let end = text[start..].split_inclusive('\n').take(3).map(str::len).sum::<usize>();
                text.replace_range(start..start + end, "");
            }
            let dir = tempfile::tempdir().unwrap();
            let files = write(
                dir.path(),
                spec,
                None,
                &program,
                &["action", "guard", "write"],
                &value["coverage"],
            )
            .unwrap();
            assert!(!files.written.is_empty());
            value["coverage"]["cases"] = files.json(Path::new("out"));
            let report_bytes = serde_json::to_vec(&value).unwrap();
            let manifest = std::fs::read(dir.path().join(MANIFEST)).unwrap();
            let cases = files
                .written
                .into_iter()
                .map(|name| {
                    let bytes = std::fs::read(dir.path().join(&name)).unwrap();
                    (name, bytes)
                })
                .collect::<std::collections::BTreeMap<_, _>>();
            (text, report_bytes, manifest, cases)
        };
        assert_eq!(generate(false), generate(true));
    }

    #[test]
    fn an_id_ignores_whitespace_and_counts_repeats() {
        let report = |cond: &str| {
            json!({ "guards": [
                { "action": "S::a", "condition": cond },
                { "action": "S::a", "condition": "x" },
                { "action": "S::a", "condition": "x" },
            ]})
        };
        let a = ids("m", &report("self.x  ==\n 1")).unwrap();
        let b = ids("m", &report("self.x == 1")).unwrap();
        assert_eq!(a, b);
        assert_ne!(a[1], a[2], "the same text twice is two goals");
        assert_ne!(ids("other", &report("self.x == 1")).unwrap(), b, "the model is in the id");
        assert_eq!(a[0].len(), 12);
    }

    #[test]
    fn an_id_ignores_comments_and_redundant_parentheses() {
        // Issue #71: each of these is the same condition as `self.tm_state == Init`.
        let id = |cond: &str| {
            ids("m", &json!({ "guards": [{ "action": "S::a", "condition": cond }] })).unwrap()
        };
        let plain = id("self.tm_state == Init");
        for same in [
            "self.tm_state==Init",
            "self . tm_state == Init",
            "(self.tm_state == Init)",
            "self.tm_state /* c */ == Init",
            "self.tm_state // c\n == Init",
            "((self.tm_state) == (Init))",
        ] {
            assert_eq!(id(same), plain, "{same}");
        }
        for other in ["self.tm_state != Init", "self.tm_state == Done", "(a || b) && c"] {
            assert_ne!(id(other), plain, "{other}");
        }
        // Parentheses that change the meaning change the id.
        assert_ne!(id("(a || b) && c"), id("a || (b && c)"));
    }

    #[test]
    fn the_id_format_is_pinned() {
        // Case files, pins and lint goldens are keyed by ids: a change to what an id digests
        // must be deliberate, and changes this value. The syntax tree's `Debug` text is part
        // of the digest, so a change to `spock_syntax::ast`'s shape fails here too.
        let ids = ids("m", &json!({ "guards": [{ "action": "S::a", "condition": "x == 1" }] }));
        assert_eq!(ids.unwrap(), ["8ceb91b8b2ea"]);
    }
}
