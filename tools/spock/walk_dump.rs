//! Dev-only (lives in joshvera/spock-composed-semantics tools/spock, copied in by CI): for each
//! model, a few random walks with the public walk API, written as JSON for the Lean diff. Each
//! walk lists its states (fields as spock_ir Values), the action of each step, what each step
//! was offered (action, moves that change the state) and why it stopped.
//!
//! Each walk also carries the engine's probe (`spock_engine::walk::Probe`), what a certificate
//! reads at each state: under `probe`, per refinement (`spec`) and for the model (`helpers`)
//! the fairness instances `{fairness, strong, binders, args}`, and under `at`, per state,
//! `succs` (every successor `next` emits, `[action, fields]`), per refinement `image` and per
//! instance `{enabled, taken (per successor), view}`. A failed evaluation is `{"error": ..}`.
//! Sets and maps are written in the order the engine holds them: nothing here sorts.
//!
//! usage: walk_dump OUT_DIR WALKS STEPS SPEC...
use serde_json::{Value as J, json};
use spock_engine::walk::{Instance, InstanceAt, Probe, Walk, Walks};
use std::sync::Mutex;

fn or_error<T>(r: &Result<T, String>, ok: impl Fn(&T) -> J) -> J {
    match r {
        Ok(v) => ok(v),
        Err(message) => json!({ "error": message }),
    }
}

fn instances(all: &Result<Vec<Instance>, String>) -> J {
    or_error(all, |all| {
        J::from(
            all.iter()
                .map(|i| {
                    json!({ "fairness": i.fairness, "strong": i.strong, "binders": i.binders,
                    "args": or_error(&i.args, |a| json!(a)) })
                })
                .collect::<Vec<_>>(),
        )
    })
}

fn instances_at(all: &[InstanceAt]) -> J {
    J::from(
        all.iter()
            .map(|i| {
                let taken: Vec<J> = i.taken.iter().map(|t| or_error(t, |b| json!(b))).collect();
                json!({ "enabled": or_error(&i.enabled, |b| json!(b)), "taken": taken,
                "view": i.view.as_ref().map(|v| or_error(v, |v| json!(v))) })
            })
            .collect::<Vec<_>>(),
    )
}

fn probe(p: &Probe) -> J {
    let at: Vec<J> = (p.at.iter())
        .map(|s| {
            let succs = or_error(&s.successors, |succs| {
                J::from(
                    succs
                        .iter()
                        .map(|(a, fields)| json!([a.0, fields]))
                        .collect::<Vec<_>>(),
                )
            });
            let refs: Vec<J> = (s.refinements.iter())
                .map(|(image, insts)| {
                    json!({ "image": or_error(image, |v| json!(v)), "insts": instances_at(insts) })
                })
                .collect();
            json!({ "succs": succs, "refs": refs, "helpers": instances_at(&s.helpers) })
        })
        .collect();
    json!({ "spec": p.spec.iter().map(instances).collect::<Vec<_>>(),
        "helpers": instances(&p.helpers), "at": at })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (out_dir, nwalks, steps) = (
        &args[1],
        args[2].parse::<u64>().unwrap(),
        args[3].parse::<u32>().unwrap(),
    );
    for spec in &args[4..] {
        let Ok(source) = std::fs::read_to_string(spec) else {
            continue;
        };
        let Ok(file) = spock_syntax::parse(&source) else {
            continue;
        };
        let Ok(root) = spock_types::SourceRoot::infer_on_disk(spec) else {
            continue;
        };
        for model in spock_types::models(&file) {
            let entry = spock_types::Entry {
                path: spec,
                source: &source,
                root: &root,
                files: &spock_types::Disk,
            };
            let Ok(loaded) =
                spock_types::load_entry(entry, Some(&model), spock_types::Constants::Bound)
            else {
                continue;
            };
            let program = loaded.program;
            let options = spock_engine::report::Options {
                workers: 1,
                progress: false,
                max_distinct: Some(2_000_000),
                ..Default::default()
            };
            let walks: Vec<Walk> = (0..nwalks)
                .map(|seed| Walk {
                    seed,
                    steps,
                    ..Default::default()
                })
                .collect();
            let out = Mutex::new(Vec::new());
            let each = |_i: usize,
                        report: spock_engine::report::Report,
                        walked: spock_engine::walk::Walked| {
                let states: Vec<J> = walked
                    .trace
                    .iter()
                    .map(|s| {
                        json!({
                    "action": s.action.map(|a| a.0), "args": s.args, "fields": s.fields })
                    })
                    .collect();
                let offered: Vec<J> = walked
                    .offered
                    .iter()
                    .map(|o| J::from(o.iter().map(|(a, n)| json!([a.0, n])).collect::<Vec<_>>()))
                    .collect();
                let outcome = serde_json::to_value(&report.outcome).unwrap_or(J::Null);
                out.lock()
                    .unwrap()
                    .push(json!({ "states": states, "offered": offered,
                    "stopped": walked.stopped.name(), "refused": walked.refused.map(|r| r.kind()),
                    "outcome": outcome, "probe": walked.probe.as_ref().map(probe) }));
            };
            let started = std::time::Instant::now();
            let report = spock_engine::walks(
                &program,
                &options,
                &Walks {
                    walks: &walks,
                    each: &each,
                    probe: true,
                },
            );
            let name = format!(
                "{}__{}.json",
                spec.replace('/', "_").trim_end_matches(".spock"),
                model
            );
            let doc = json!({ "spec": spec, "model": model, "ms": started.elapsed().as_millis() as u64,
                "run_outcome": serde_json::to_value(&report.outcome).unwrap_or(J::Null),
                "walks": out.into_inner().unwrap() });
            std::fs::write(format!("{out_dir}/{name}"), doc.to_string()).unwrap();
            println!(
                "{name} {} walks {} ms",
                nwalks,
                started.elapsed().as_millis()
            );
        }
    }
}
