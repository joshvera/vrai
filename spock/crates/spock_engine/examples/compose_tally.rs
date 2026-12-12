//! F0024 §3. Experimental offline, bounded system → server check for one pinned Tally model.
//! From the adjacent `compose_tally/` directory, use `just run --experimental-compose-tally`
//! for `original` or append a fixture name (`stale`, `drop`, `start`, `successor`).
//! `just test-cli` checks the gate and verdicts. `just test` also runs the model regressions.
//!
//! The only inputs are the embedded fixture and the controls in fixtures.rs.
//! Exit 0 is bounded evidence for the fixed map. Exit 1 gives a shortest
//! mismatching prefix. Exit 2 means no verdict (including empty, observation,
//! overflow, limit, constrained and fair). Git hashes the bytes locally.
//!
//! The VM and its emission sites are crate-private. Reuse the engine source in
//! this example alone, without exporting internals or changing ordinary search.
//! bitvec is private even to the parent of engine, but used as crate::bitvec.
#[rustfmt::skip]
#[allow(dead_code, unused_imports, clippy::enum_variant_names)]
#[path = "../src/lib.rs"]
mod engine;
use engine::*;
#[rustfmt::skip]
#[allow(clippy::duplicate_mod, reason="engine::bitvec is private to engine")]
#[path = "../src/bitvec.rs"]
mod bitvec;

#[path = "compose_tally/compare.rs"]
mod compare;
#[path = "compose_tally/fixtures.rs"]
mod fixtures;
#[path = "compose_tally/graph.rs"]
mod graph;
#[cfg(test)]
#[path = "compose_tally/regressions.rs"]
mod regressions;
#[path = "compose_tally/tally.rs"]
mod tally;

use fixtures::{blob, fixture};
use std::process::ExitCode;

fn run(name: &str) -> Result<(ExitCode, String), String> {
    let case = fixture(name)?;
    if blob(fixtures::ORIGINAL)? != fixtures::BLOB {
        return Err("unsupported fixture: sync.spock differs from the pinned demo".into());
    }
    let context = format!(
        "system → server v1 | {name} | model/sync.spock | system={} server={}\n\
        Store=Tally Net=Lossy Device=0..=1 Count=0..=3 Update=1..=3 checked-i64 limit={} states/model\n\
        State::init | State::next → State::submissions | deliver(d,c) → submit(d,c), other inputs silent\n\
        observe store.counts,store.total | preserve store,delivered | reset other fields",
        blob(&case.system)?,
        blob(&case.server)?,
        case.limit
    );
    let (status, report) = evaluate(&case).map_err(|error| format!("{context}\n{error}"))?;
    Ok((status, format!("{context}\n{report}")))
}

fn evaluate(case: &fixtures::Case) -> Result<(ExitCode, String), String> {
    let system = tally::load("system", &case.system)?;
    let server = tally::load("server", &case.server)?;
    let target = graph::collect(&server, case.limit)?;
    let source = graph::collect(&system, case.limit)?;
    let checks = format!(
        "{}\n{}",
        source.verdict(&system, case.limit)?,
        target.verdict(&server, case.limit)?
    );
    match compare::compare(&source, &target) {
        Ok(()) => Ok((
            ExitCode::SUCCESS,
            format!(
                "{checks}\nbounded only: successful prefix inclusion and State::exact_tally pullback"
            ),
        )),
        Err(reason) => Ok((ExitCode::FAILURE, format!("{checks}\nmap failed: {reason}"))),
    }
}

fn main() -> ExitCode {
    const FLAG: &str = "--experimental-compose-tally";
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let name = match args.as_slice() {
        [flag] if flag == FLAG => Some("original"),
        [flag, name] if flag == FLAG => name.to_str(),
        _ => None,
    };
    let Some(name) = name else {
        eprintln!("Experimental usage: compose_tally {FLAG} [fixture]");
        return ExitCode::from(2);
    };
    match run(name) {
        Ok((status, report)) => {
            println!("{report}");
            status
        }
        Err(error) => {
            eprintln!("{name}: {error}");
            ExitCode::from(2)
        }
    }
}
