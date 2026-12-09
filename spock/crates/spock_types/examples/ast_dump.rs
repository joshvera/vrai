//! Dumps each entry file's syntax tree, and those of the modules it uses, as JSON, for the Lean
//! surface semantics (F0019). One JSON object per line:
//! `{"entry", "root", "models", "files": [{"path", "module", "ast"}]}`, the entry first.
//! A file that doesn't parse, or whose uses can't be read, gives `{"entry", "error"}`.
use serde_json::json;
use spock_types::{Disk, SourceRoot};

fn main() {
    for entry in std::env::args().skip(1) {
        println!("{}", dump(&entry));
    }
}

fn dump(entry: &str) -> serde_json::Value {
    let source = match std::fs::read_to_string(entry) {
        Ok(s) => s,
        Err(e) => return json!({"entry": entry, "error": e.to_string()}),
    };
    let file = match spock_syntax::parse(&source) {
        Ok(f) => f,
        Err(d) => return json!({"entry": entry, "error": d.message}),
    };
    let root = match SourceRoot::infer_on_disk(entry) {
        Ok(r) => r,
        Err(e) => return json!({"entry": entry, "error": e.to_string()}),
    };
    let used = match spock_types::used_files(&file, entry, &root, &Disk) {
        Ok(u) => u,
        Err(d) => return json!({"entry": entry, "error": d.message}),
    };
    let module = |p: &str| root.module_of(p);
    let mut files = vec![json!({"path": entry, "module": module(entry), "ast": file})];
    for (path, ast) in &used {
        files.push(json!({"path": path, "module": module(path), "ast": ast}));
    }
    json!({
        "entry": entry,
        "root": root.dir_path(),
        "models": spock_types::models(&file),
        "files": files,
    })
}
