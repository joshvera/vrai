//! Experimental F0019 search proxy. Never writes the model or touches the CLI cache.
mod guards;
#[cfg(test)]
mod placement;
use guards::Sites;
use serde::Serialize;
use spock_engine::{ErrorKind, Options, Outcome};
use spock_ir::{Builtin, ExprKind, Program};
use std::{io::Read, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn load(path: &str, model: &str, source: &str) -> Result<Program> {
    let root = spock_types::SourceRoot::infer_on_disk(path)?;
    let entry = spock_types::Entry { path, source, root: &root, files: &spock_types::Disk };
    let loaded = spock_types::load_entry(entry, Some(model), spock_types::Constants::Bound)
        .map_err(|ds| format!("{path}: {ds:?}"))?;
    loaded.program.validate()?;
    Ok(loaded.program)
}

#[derive(Serialize, Debug, PartialEq, Eq)]
struct Answer {
    verdict: Outcome,
    distinct: u64,
    generated: u64,
    depth: u32,
    unchecked: Vec<String>,
}

#[derive(Serialize, Debug)]
struct Run {
    seconds: f64,
    answer: Answer,
}

fn search(p: &Program, workers: usize) -> Run {
    let options = Options { workers, ..Default::default() };
    let start = Instant::now();
    let r = spock_engine::check(p, &options);
    Run {
        seconds: start.elapsed().as_secs_f64(),
        answer: Answer {
            verdict: r.outcome,
            distinct: r.distinct,
            generated: r.generated,
            depth: r.depth,
            unchecked: r.unchecked,
        },
    }
}

fn live() -> Result<()> {
    let mut p = load("live.spock", "live", include_str!("../live.spock"))?;
    let size = p.fns.iter_mut().find(|f| f.name == "size").ok_or("missing size")?;
    let ExprKind::Builtin(Builtin::Len, args) = &mut size.body.kind else {
        return Err("expected len".into());
    };
    let [arg] = args.as_mut_slice() else { return Err("len arity".into()) };
    let ExprKind::Seq(items) = &arg.kind else { return Err("expected seq".into()) };
    let [one] = items.as_slice() else { return Err("expected singleton".into()) };
    // Deliberately keep Seq<Int> on the map. Native len counts one key, but
    // concat materializes both words of the entry, making index 2 undefined.
    arg.kind = ExprKind::Map(vec![(one.clone(), one.clone())]);
    let (p, g, sites) = guards::programs(&p)?;
    let plain = search(&p, 1);
    let guarded = search(&g, 1);
    if plain.answer.verdict != Outcome::Ok
        || plain.answer.distinct != 1
        || !matches!(&guarded.answer.verdict, Outcome::Error { kind: ErrorKind::Undefined, message, .. }
            if message == "computing the initial states: index 2 is out of range for a sequence of length 2")
    {
        return Err(format!("live guard failed: {plain:?} vs {guarded:?}").into());
    }
    if sites != (Sites { seq_len: 1, seq_index: 1, ..Sites::default() }) {
        return Err(format!("{sites:?}").into());
    }
    println!("live: Ok -> Undefined (index 2 is out of range for a sequence of length 2), {sites:?}");
    Ok(())
}

#[derive(Serialize)]
struct Sample {
    sites: Sites,
    native_reference: Option<Run>,
    plain: Option<Run>,
    guarded: Option<Run>,
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    if args.next().as_deref() != Some("--experimental") {
        return Err("requires --experimental".into());
    }
    let mode = args.next().ok_or("expected live, census, diff, plain or guarded")?;
    if mode == "live" {
        return live();
    }
    let workers = args.next().ok_or("workers")?.parse()?;
    let path = args.next().ok_or("path")?;
    let model = args.next().ok_or("model")?;
    let mut source = String::new();
    std::io::stdin().read_to_string(&mut source)?;
    let native = load(&path, &model, &source)?;
    let (p, g, sites) = guards::programs(&native)?;
    if (sites == Sites::default()) != (p == g) {
        return Err("census disagrees with IR equality".into());
    }
    let mut sample = Sample { sites, native_reference: None, plain: None, guarded: None };
    match mode.as_str() {
        "census" => {}
        "diff" => {
            if native != p {
                sample.native_reference = Some(search(&native, workers));
            }
            let a = search(&p, workers);
            if let Some(reference) = &sample.native_reference
                && reference.answer != a.answer
            {
                return Err(format!("{model}: native {reference:?} != recovered {a:?}").into());
            }
            let b = search(&g, workers);
            if a.answer != b.answer {
                return Err(format!("{model}: {a:?} != {b:?}").into());
            }
            sample.plain = Some(a);
            sample.guarded = Some(b);
        }
        "plain" => sample.plain = Some(search(&p, workers)),
        "guarded" => sample.guarded = Some(search(&g, workers)),
        _ => return Err("unknown mode".into()),
    }
    for run in sample.plain.iter().chain(&sample.guarded) {
        if run.answer.verdict != Outcome::Ok || run.answer.distinct == 0 || !run.answer.unchecked.is_empty() {
            return Err(format!("expected complete successful search: {model}: {run:?}").into());
        }
    }
    println!("{}", serde_json::to_string(&sample)?);
    Ok(())
}
