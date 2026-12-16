//! F0026 corpus observer. Use the suite's import-aware selectors independently
//! of ast_dump's rewritten list. Export the IR before contract enumeration.
use serde_json::json;
use spock_types::{Disk, Entry, SourceRoot, load_contracts, models_in_entry};
use std::{env, error::Error, fs};

fn main() -> Result<(), Box<dyn Error>> {
    for path in env::args().skip(1) {
        let source = fs::read_to_string(&path)?;
        let file = spock_syntax::parse(&source).map_err(|d| format!("{path}: {}", d.message))?;
        let root = SourceRoot::infer_on_disk(&path)?;
        let entry = Entry { path: &path, source: &source, root: &root, files: &Disk };
        let mut rows = Vec::new();
        for model in models_in_entry(&file, entry) {
            let row = match load_contracts(entry, Some(&model)) {
                Ok((loaded, requests)) => json!({
                    "model": model,
                    "requests": requests.len(),
                    "ir": serde_json::to_string(&loaded.program)?,
                }),
                Err(errors) => json!({
                    "model": model,
                    "errors": errors.iter().map(|d| &d.message).collect::<Vec<_>>(),
                }),
            };
            rows.push(row);
        }
        println!("{}", json!({"entry": path, "rows": rows}));
    }
    Ok(())
}
