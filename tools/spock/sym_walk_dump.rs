//! Dev-only (lives in joshvera/spock-composed-semantics tools/spock, copied in by CI): random
//! walks of the models that declare a symmetry, run by the engine's code compiled for that
//! symmetry, for `ci/symdiff.py`. The engine refuses to walk such a model (`Refused::Symmetry`:
//! a walk would not visit the states a check keeps), so CI deletes that refusal in its copy of
//! the engine before building this; nothing else changes. Each step is then a concrete step of
//! the symmetric evaluator (no state is renamed), which is what the diff compares: where the
//! engine answers, the Lean evaluator under the symmetry must answer the same.
//!
//! usage: sym_walk_dump OUT_DIR WALKS STEPS SPEC...
use serde_json::{Value as J, json};
use spock_engine::walk::{Walk, Walks};
use std::sync::Mutex;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (out_dir, nwalks, steps) = (&args[1], args[2].parse::<u64>().unwrap(), args[3].parse::<u32>().unwrap());
    for spec in &args[4..] {
        let Ok(source) = std::fs::read_to_string(spec) else { continue };
        let Ok(file) = spock_syntax::parse(&source) else { continue };
        let Ok(root) = spock_types::SourceRoot::infer_on_disk(spec) else { continue };
        for model in spock_types::models(&file) {
            let entry = spock_types::Entry { path: spec, source: &source, root: &root, files: &spock_types::Disk };
            let Ok(loaded) = spock_types::load_entry(entry, Some(&model), spock_types::Constants::Bound) else { continue };
            let program = loaded.program;
            if program.model.symmetry.is_empty() {
                continue;
            }
            let options = spock_engine::report::Options { workers: 1, progress: false, max_distinct: Some(2_000_000), expected_distinct: None };
            let walks: Vec<Walk> = (0..nwalks).map(|seed| Walk { seed, steps, ..Default::default() }).collect();
            let out = Mutex::new(Vec::new());
            let each = |_i: usize, report: spock_engine::report::Report, walked: spock_engine::walk::Walked| {
                let states: Vec<J> = walked.trace.iter().map(|s| json!({
                    "action": s.action.map(|a| a.0), "args": s.args, "fields": s.fields })).collect();
                let offered: Vec<J> = walked.offered.iter().map(|o| J::from(o.iter().map(|(a, n)| json!([a.0, n])).collect::<Vec<_>>())).collect();
                out.lock().unwrap().push(json!({ "states": states, "offered": offered,
                    "stopped": walked.stopped.name(), "refused": walked.refused.map(|r| r.kind()),
                    "outcome": serde_json::to_value(&report.outcome).unwrap_or(J::Null) }));
            };
            let started = std::time::Instant::now();
            let report = spock_engine::walks(&program, &options, &Walks { walks: &walks, each: &each });
            let name = format!("{}__{}.json", spec.replace('/', "_").trim_end_matches(".spock"), model);
            let doc = json!({ "spec": spec, "model": model, "ms": started.elapsed().as_millis() as u64,
                "run_outcome": serde_json::to_value(&report.outcome).unwrap_or(J::Null),
                "walks": out.into_inner().unwrap() });
            std::fs::write(format!("{out_dir}/{name}"), doc.to_string()).unwrap();
            println!("{name} {} walks {} ms", nwalks, started.elapsed().as_millis());
        }
    }
}
