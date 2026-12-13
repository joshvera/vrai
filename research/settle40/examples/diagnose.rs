//! One experimental ordinary check. Emit the entire report before returning
//! failure, even for an unchecked property or an engine error with a trace.
#[path = "../src/guards.rs"]
mod guards;

use spock_engine::{Options, Outcome};
use std::fs::File;
use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn main() -> Result<ExitCode> {
    let mut args = std::env::args().skip(1);
    if args.next().as_deref() != Some("--experimental") {
        return Err("requires --experimental".into());
    }
    let arm = args.next().ok_or("missing arm")?;
    let out = PathBuf::from(args.next().ok_or("missing evidence directory")?);
    let path = "../../spock/specs/multi_paxos.spock";
    let mut source = String::new();
    io::stdin().read_to_string(&mut source)?;
    let root = spock_types::SourceRoot::infer_on_disk(path)?;
    let entry = spock_types::Entry {
        path,
        source: &source,
        root: &root,
        files: &spock_types::Disk,
    };
    let native = spock_types::load_entry(entry, Some("small"), spock_types::Constants::Bound)
        .map_err(|ds| format!("{path}: {ds:?}"))?
        .program;
    native.validate()?;
    // The trace comparator renames exactly the three atoms of TypeId(0).
    if !matches!(native.types.first(), Some(t) if t.name == "Replica"
        && matches!(&t.kind, spock_ir::TypeDefKind::Atoms(atoms) if atoms.len() == 3))
    {
        return Err("unexpected replica type".into());
    }
    let program = match arm.as_str() {
        "native" => native,
        "plain" | "guarded" => {
            let (plain, guarded, sites) = guards::programs(&native)?;
            eprintln!("{sites:?}");
            if plain.model != native.model || guarded.model != native.model {
                return Err("proxy changed model settings".into());
            }
            if plain == native || guarded == plain {
                return Err("missing proxy transformation".into());
            }
            if arm == "plain" { plain } else { guarded }
        }
        _ => return Err("unknown arm".into()),
    };
    let options = Options {
        workers: 1,
        ..Default::default()
    };
    eprintln!("{options:?}");
    serde_json::to_writer(File::create(out.join(format!("{arm}.ir.json")))?, &program)?;
    let report = spock_engine::check(&program, &options);
    let mut stdout = io::stdout().lock();
    serde_json::to_writer(&mut stdout, &report)?;
    stdout.flush()?;
    // Same Debug representation as the original failure, without the log envelope.
    std::fs::write(
        out.join(format!("{arm}.trace")),
        format!("{:?}", report.outcome.trace()),
    )?;
    if report.outcome != Outcome::Ok || report.distinct == 0 || !report.unchecked.is_empty() {
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}
