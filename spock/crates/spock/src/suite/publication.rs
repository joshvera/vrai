//! Match the receipt from this process to the complete diagnostics stream.
//! Keep publication errors separate from the frozen model reports and grades.
use std::{
    io::{self, Write},
    path::Path,
};

use rand_core::{OsRng, RngCore};
use serde::Serialize;
use sha2::{Digest, Sha256};
use tempfile::NamedTempFile;

use crate::suite::{
    assess::{Assessment, Verdict},
    select::Case,
    snapshot::Digests,
};

#[derive(Serialize)]
struct Receipt<'a> {
    schema: &'static str,
    invocation: &'a str,
    path: &'a str,
    suite_exit: u8,
    #[serde(flatten)]
    outcome: Outcome,
}

#[derive(Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
enum Outcome {
    Published { sha256: String, findings: usize, reports: Vec<Report> },
    Failed { error: String },
}

#[derive(Serialize)]
struct Report {
    spec: String,
    model: Option<String>,
    raw_exit: u8,
    sha256: String,
    status: Status,
    #[serde(flatten)]
    sources: Option<Digests>,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Findings,
    Success,
    Unsupported,
    ExecutionFailed,
    Incomplete,
}

#[derive(Serialize)]
struct Record<'a> {
    invocation: &'a str,
    report_index: usize,
    #[serde(flatten)]
    diagnostic: &'a spock_report::diagnostics::Diagnostic,
}

pub(crate) struct Artifact<'a> {
    invocation: &'a str,
    file: NamedTempFile,
    hash: Sha256,
    findings: usize,
    reports: Vec<Report>,
}

impl Artifact<'_> {
    pub(crate) fn report(
        &mut self,
        case: &Case,
        grade: Assessment,
        sha256: String,
        has_findings: bool,
        identity: Option<&Digests>,
    ) {
        let status = if has_findings {
            Status::Findings
        } else {
            match grade.verdict {
                Verdict::Error => Status::ExecutionFailed,
                Verdict::Incomplete => Status::Incomplete,
                _ if grade.raw_exit == 0 => Status::Success,
                _ => Status::Unsupported,
            }
        };
        self.reports.push(Report {
            spec: case.spec.clone(),
            model: case.model().map(str::to_owned),
            raw_exit: grade.raw_exit,
            sha256,
            status,
            sources: identity.cloned(),
        });
    }

    pub(crate) fn finding(
        &mut self,
        report_index: usize,
        diagnostic: &spock_report::diagnostics::Diagnostic,
    ) -> io::Result<()> {
        let mut bytes =
            serde_json::to_vec(&Record { invocation: self.invocation, report_index, diagnostic })?;
        bytes.push(b'\n');
        self.file.write_all(&bytes)?;
        self.hash.update(&bytes);
        self.findings += 1;
        Ok(())
    }
}

fn receipt(path: &Path, invocation: &str, suite_exit: u8, outcome: Outcome) -> io::Result<()> {
    let receipt = Receipt {
        schema: "vrai.diagnostics-publication/1",
        invocation,
        path: &path.to_string_lossy(),
        suite_exit,
        outcome,
    };
    let line = serde_json::to_string(&receipt)?;
    writeln!(io::stderr().lock(), "{line}")
}

fn invocation() -> io::Result<String> {
    let mut bytes = [0; 32];
    OsRng.try_fill_bytes(&mut bytes).map_err(io::Error::other)?;
    Ok(format!("{:x}", Sha256::digest(bytes)))
}

pub(crate) fn aborted(path: &Path, error: String) -> io::Result<()> {
    receipt(path, &invocation()?, crate::SPEC_ERROR, Outcome::Failed { error })
}

pub(crate) fn publish(
    path: &Path,
    suite_exit: u8,
    render: impl FnOnce(&mut Artifact<'_>) -> io::Result<()>,
) -> io::Result<bool> {
    let id = invocation()?;
    let stage = || -> io::Result<Outcome> {
        // Stage beside the requested path. Never open the destination for
        // writing, even when another publisher races us or a write is short.
        let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut artifact = Artifact {
            invocation: &id,
            file: NamedTempFile::new_in(dir)?,
            hash: Sha256::new(),
            findings: 0,
            reports: Vec::new(),
        };
        render(&mut artifact)?;
        artifact.file.as_file().sync_all()?;
        artifact.file.persist_noclobber(path).map_err(|e| e.error)?;
        Ok(Outcome::Published {
            sha256: format!("{:x}", artifact.hash.finalize()),
            findings: artifact.findings,
            reports: artifact.reports,
        })
    };
    let outcome = stage().unwrap_or_else(|e| Outcome::Failed { error: e.to_string() });
    let published = matches!(outcome, Outcome::Published { .. });
    receipt(path, &id, suite_exit, outcome)?;
    Ok(published)
}
