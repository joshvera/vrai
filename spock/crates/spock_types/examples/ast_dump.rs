//! Dumps each entry file's syntax tree, and those of the modules it uses, as JSON, for the Lean
//! surface semantics (F0019). One JSON object per line:
//! `{"entry", "root", "models", "files": [{"path", "module", "ast"}]}`, the entry first.
//! `lowered` maps each model to `null` when `lower.rs` accepts it with every constant bound, or
//! to its first error: what D0 compares the Lean checker's verdict with. With `--types` first,
//! `types` maps each accepted model to the `[file, lo, hi, type]` of every IR expression, for
//! D0.5. The trees are the parser's: Lean runs its own rewrites (the pure-trait desugar, effect
//! traits as interfaces). With `--rewritten` first, `rewritten` is the entry's tree after
//! Rust's rewrites (`lift_effect_traits`), or `null` when they change nothing, so that
//! `surface rewrite` can compare Lean's rewrites with Rust's.
//! `--inventory` adds the resolved IR names for the property differential. Keep these
//! separate from the parser tree and the model list, including synthesized refinements.
//! A file that doesn't parse, or whose uses can't be read, gives `{"entry", "error"}`.
mod graph;

use serde_json::json;
use spock_types::{Constants, Disk, Entry, SourceRoot};
use std::path::Path;

// SourceRoot::infer_on_disk uses absolute paths for imports outside the working
// directory (e.g. ../ci from spock/). Keep those for loading and module lookup.
// Only the exported file identities, including type spans, should be portable.
fn graph_path<'a>(repo: Option<&Path>, file: &'a str) -> &'a str {
    repo.and_then(|dir| Path::new(file).strip_prefix(dir).ok())
        .and_then(Path::to_str)
        .unwrap_or(file)
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut inventory = false;
    let mut types = false;
    let mut rewritten = false;
    while let Some(flag) = args.first() {
        match flag.as_str() {
            "--inventory" => inventory = true,
            "--types" => types = true,
            "--rewritten" => rewritten = true,
            _ => break,
        }
        args.remove(0);
    }
    let cwd = std::env::current_dir().ok();
    let repo =
        cwd.as_deref().and_then(|p| p.ancestors().find(|d| d.join("spock/Cargo.toml").is_file()));
    for entry in args {
        println!("{}", dump(&entry, types, rewritten, inventory, repo));
    }
}

/// Every expression of the program, with its file, span and type.
fn ir_types(
    program: &spock_ir::Program,
    entry: &str,
    repo: Option<&Path>,
) -> Vec<serde_json::Value> {
    let mut out = Vec::new();
    let mut record = |e: &spock_ir::Expr| {
        let file = program.files.get(e.span.file as usize).map(String::as_str).unwrap_or_default();
        // The entry itself is the caller's lookup key, even for an absolute path.
        let file = if file == entry { entry } else { graph_path(repo, file) };
        out.push(json!([file, e.span.lo, e.span.hi, program.show(e.ty)]));
    };
    for f in &program.fns {
        f.body.visit(&mut record);
    }
    for a in &program.actions {
        a.body.visit(&mut record, &mut |_| {});
    }
    for c in &program.consts {
        if let Some(v) = &c.value {
            v.visit(&mut record);
        }
    }
    out
}

fn dump(
    entry: &str,
    types: bool,
    rewritten: bool,
    inventory: bool,
    repo: Option<&Path>,
) -> serde_json::Value {
    let source = match std::fs::read_to_string(entry) {
        Ok(s) => s,
        Err(e) => return json!({"entry": entry, "error": e.to_string()}),
    };
    let file = match spock_syntax::parse(&source) {
        Ok(f) => f,
        Err(d) => return json!({"entry": entry, "error": d.message}),
    };
    // The tree is the parser's: the Lean mirror runs its own rewrites. Only the model list
    // reads the rewritten file, for the models the pure-trait desugar adds (`M_laws`).
    let lifted = spock_types::lift_effect_traits(&file);
    let file = &file;
    let root = match SourceRoot::infer_on_disk(entry) {
        Ok(r) => r,
        Err(e) => return json!({"entry": entry, "error": e.to_string()}),
    };
    #[cfg(feature = "experimental-certified-run")]
    let root = if std::env::var_os("VRAI_CAPTURE").is_some() { SourceRoot::new(".") } else { root };
    let used = match spock_types::used_files(file, entry, &root, &Disk) {
        Ok(u) => u,
        Err(d) => return json!({"entry": entry, "error": d.message}),
    };
    let module = |p: &str| root.module_of(p);
    let mut files = vec![json!({"path": entry, "module": module(entry), "ast": file})];
    for (path, ast) in &used {
        files.push(json!({"path": graph_path(repo, path), "module": module(path), "ast": ast}));
    }
    let models = spock_types::models(lifted.as_ref().unwrap_or(file));
    let mut lowered = serde_json::Map::new();
    let mut requests = Vec::new();
    let mut typed = serde_json::Map::new();
    for model in &models {
        let at = Entry { path: entry, source: &source, root: &root, files: &Disk };
        let verdict = match spock_types::load_entry(at, Some(model), Constants::Bound) {
            Ok(loaded) => {
                if inventory {
                    let program = &loaded.program;
                    let m = &program.model;
                    #[cfg(feature = "experimental-certified-run")]
                    if std::env::var_os("VRAI_CAPTURE").is_some() {
                        let bindings = json!([m.name, program.consts, program.types]);
                        eprintln!("#273 bindings {bindings}");
                    }
                    let names = |ids: &[spock_ir::FnId]| {
                        ids.iter()
                            .map(|id| program.fns.get(id.index()).map(|f| &f.name))
                            .collect::<Vec<_>>()
                    };
                    requests.push(json!({
                        "model": m.name,
                        "invariant": names(&m.invariants),
                        "step_property": names(&m.step_properties),
                        "temporal": m.properties.iter().map(|p| &p.name).collect::<Vec<_>>(),
                        "refinement": m.refinements.iter().map(|r| &r.name).collect::<Vec<_>>(),
                        "fairness": m.fairness.len(),
                    }));
                }
                if types {
                    typed.insert(model.clone(), json!(ir_types(&loaded.program, entry, repo)));
                }
                serde_json::Value::Null
            }
            Err(errors) => json!(errors[0].message),
        };
        lowered.insert(model.clone(), verdict);
    }
    let mut out = json!({
        "entry": entry,
        "root": graph_path(repo, &root.dir_path()),
        "models": models,
        "lowered": lowered,
        "files": files,
    });
    if types {
        out["types"] = json!(typed);
    }
    if inventory {
        out["inventory"] = json!(requests);
    }
    if rewritten {
        out["rewritten"] = json!(lifted);
        graph::add_closure_names(&mut out["rewritten"]);
    }
    graph::add_closure_names(&mut out["files"]);
    out
}
