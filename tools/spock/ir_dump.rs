//! Scratch (not for upstream): dump each model's spock_ir::Program as JSON, one file per model,
//! and print a census line of the enum variants it uses.
use std::collections::BTreeMap;
use serde_json::Value;

fn walk(v: &Value, ctx: &str, tags: &mut BTreeMap<String, u64>) {
    match v {
        Value::Object(m) => {
            if m.len() == 1 {
                let (k, inner) = m.iter().next().unwrap();
                if k.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    *tags.entry(format!("{ctx}::{k}")).or_default() += 1;
                }
                walk(inner, k, tags);
                return;
            }
            for (k, inner) in m { walk(inner, k, tags); }
        }
        Value::Array(a) => for x in a { walk(x, ctx, tags) },
        Value::String(s) => {
            if s.chars().next().is_some_and(|c| c.is_ascii_uppercase()) && !s.contains(' ') && s.len() < 20 {
                *tags.entry(format!("{ctx}::{s}")).or_default() += 1;
            }
        }
        _ => {}
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out_dir = &args[1];
    for spec in &args[2..] {
        let source = match std::fs::read_to_string(spec) { Ok(s) => s, Err(_) => continue };
        let file = match spock_syntax::parse(&source) { Ok(f) => f, Err(_) => { println!("{}", serde_json::json!({"spec": spec, "error": "parse"})); continue } };
        let models = spock_types::models(&file);
        let root = match spock_types::SourceRoot::infer_on_disk(spec) { Ok(r) => r, Err(_) => continue };
        for model in models {
            let entry = spock_types::Entry { path: spec, source: &source, root: &root, files: &spock_types::Disk };
            match spock_types::load_entry(entry, Some(&model), spock_types::Constants::Bound) {
                Ok(loaded) => {
                    let p = &loaded.program;
                    let v = serde_json::to_value(p).unwrap();
                    let text = serde_json::to_string(&v).unwrap();
                    let name = format!("{}__{}.json", spec.replace('/', "_").trim_end_matches(".spock"), model);
                    std::fs::write(format!("{out_dir}/{name}"), &text).unwrap();
                    let mut tags = BTreeMap::new();
                    walk(&v["fns"], "fns", &mut tags);
                    walk(&v["actions"], "actions", &mut tags);
                    walk(&v["consts"], "consts", &mut tags);
                    walk(&v["model"], "model", &mut tags);
                    walk(&v["tys"], "tys", &mut tags);
                    let rec = v["fns"].as_array().map(|a| a.iter().filter(|f| f["recursive"] == Value::Bool(true)).count()).unwrap_or(0);
                    println!("{}", serde_json::json!({"spec": spec, "model": model, "bytes": text.len(),
                        "fns": p.fns.len(), "recursive_fns": rec, "actions": p.actions.len(), "tags": tags}));
                }
                Err(d) => println!("{}", serde_json::json!({"spec": spec, "model": model, "error": d[0].message})),
            }
        }
    }
}
