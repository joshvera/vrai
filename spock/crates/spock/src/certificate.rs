//! `spock check --certificate FILE` (F0014): check the model, and if it passes, write a
//! certificate that it refines one of its `refines` specs, with the model's IR, for the Lean
//! checker `spockcert` (`formal/Cert`).

use std::{
    fs::File,
    io::{BufWriter, Write},
    path::Path,
    process::ExitCode,
};

use serde::Serialize;
use spock_engine::{
    Options, Outcome,
    cert::{Certificate, Request},
};
use spock_ir::Program;
use spock_report::{Disk, Sources};

use crate::{SPEC_ERROR, in_color};

/// The certificate file's own exit code, after the check's: the check passed but no
/// certificate was made.
const NO_CERTIFICATE: u8 = 22;

pub(crate) fn run(
    spec: &str,
    source: &str,
    program: &Program,
    options: &Options,
    refinement: usize,
    path: &Path,
) -> ExitCode {
    if program.model.refinements.get(refinement).is_none() {
        eprintln!(
            "spock check: the model has {} refinements, so there is no refinement {refinement} \
             to certify",
            program.model.refinements.len()
        );
        return ExitCode::from(SPEC_ERROR);
    }
    let request = Request::new(refinement);
    let report = spock_engine::certify(program, options, &request);
    let color = in_color(&std::io::stdout());
    let sources = Sources { spec, source, program, files: &Disk, color };
    print!("{}", spock_report::check(&sources, &report));
    if report.outcome != Outcome::Ok {
        return ExitCode::from(u8::try_from(report.outcome.exit_code()).unwrap_or(SPEC_ERROR));
    }
    let found = request.found.into_inner().expect("the certificate");
    let certificate = match found {
        Some(Ok(certificate)) => certificate,
        Some(Err(why)) => {
            eprintln!("spock check: no certificate: {why}");
            return ExitCode::from(NO_CERTIFICATE);
        }
        None => {
            eprintln!("spock check: no certificate: the check reached no graph");
            return ExitCode::from(NO_CERTIFICATE);
        }
    };
    let extra = Extra { spec, model: &program.model.name, program };
    if let Err(err) = write(&certificate, &extra, path) {
        eprintln!("spock check: can't write {}: {err}", path.display());
        return ExitCode::from(SPEC_ERROR);
    }
    let edges = certificate.edges.count();
    println!(
        "certificate: {} states, {edges} steps, {} fairness instances, {} helpers -> {}",
        certificate.nodes.len(),
        certificate.fairness.len(),
        certificate.helpers.len(),
        path.display()
    );
    ExitCode::SUCCESS
}

/// What a certificate file carries besides the certificate.
#[derive(Serialize)]
struct Extra<'p> {
    spec: &'p str,
    model: &'p str,
    program: &'p Program,
}

/// A path ending `.bin` gets the binary layout ([`Certificate::write_binary`]); any other gets
/// JSON. Both are written as they are serialized, never held whole.
fn write(certificate: &Certificate, extra: &Extra, path: &Path) -> std::io::Result<()> {
    let mut w = BufWriter::new(File::create(path)?);
    if path.extension().is_some_and(|e| e == "bin") {
        certificate.write_binary(extra, &mut w)?;
    } else {
        #[derive(Serialize)]
        struct Whole<'c> {
            #[serde(flatten)]
            extra: &'c Extra<'c>,
            certificate: &'c Certificate,
        }
        serde_json::to_writer(&mut w, &Whole { extra, certificate })?;
    }
    w.flush()
}

/// `spock check --ir-json FILE`: the model's IR as JSON, the program a certificate embeds.
pub(crate) fn ir_json(program: &Program, path: &Path) -> ExitCode {
    match std::fs::write(path, serde_json::to_string(program).expect("a program is JSON")) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("spock check: can't write {}: {err}", path.display());
            ExitCode::from(SPEC_ERROR)
        }
    }
}
