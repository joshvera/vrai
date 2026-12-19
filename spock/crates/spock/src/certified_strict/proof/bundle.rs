//! Trusted installation next to the CLI, independent of the user's source root.
//! Only the verifier subprocess can provide the bytes passed to assess.
use crate::certified_strict::proof::decode_error;
use crate::certified_strict::{
    Failure, Local, Selection, fail, malformed, sha256, text, tool_directory,
};
use serde::Deserialize;
use serde_json::{Value, json};
use spock_report::evidence::{Digest, EvidenceError, ToolIdentity, proof_only::Conclusion};
use std::{
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

#[derive(Debug, PartialEq)]
pub(super) struct Bundle {
    directory: PathBuf,
    pub(super) tools: ToolIdentity,
    pub(super) surface: Value,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Proposal {
    pub(super) conclusion: Conclusion,
    pub(super) artifact: Value,
}

fn io_error(e: std::io::Error) -> Failure {
    Failure { error: EvidenceError::Missing, detail: e.to_string() }
}

fn digest(file: &Path) -> Result<Digest, Failure> {
    sha256(
        &std::fs::read(file)
            .or_else(|e| fail(EvidenceError::Missing, format!("{}: {e}", file.display())))?,
    )
}

fn invoke(directory: &Path, phase: &str, input: &[u8]) -> Result<Output, Failure> {
    let mut child = Command::new(directory.join("python"))
        .args(["-I", "-B", "driver.py", phase])
        .current_dir(directory)
        .env_remove("LEAN_PATH")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(io_error)?;
    let write = match child.stdin.take() {
        Some(mut pipe) => pipe.write_all(input).map_err(io_error),
        None => malformed("no stdin for proof process"),
    };
    let output = child.wait_with_output().map_err(io_error)?;
    write?;
    if !output.status.success() {
        return fail(
            EvidenceError::ToolFailure { exit: output.status.code() },
            format!("{phase}: {}", String::from_utf8_lossy(&output.stderr)),
        );
    }
    Ok(output)
}

impl Bundle {
    pub(super) fn load(selection: &Selection, local: &Local) -> Result<Self, Failure> {
        let directory = tool_directory()?.join("proof-only");
        let exporter = directory.join("surface_ast_dump");
        let exporter_pin = digest(&exporter)?;
        let driver = digest(&directory.join("driver.py"))?;
        let python = digest(&directory.join("python"))?;
        let pins: Digest = serde_json::from_slice(&invoke(&directory, "pins", &[])?.stdout)
            .map_err(decode_error)?;
        let checker = sha256(&serde_json::to_vec(&(driver, python, pins)).map_err(decode_error)?)?;
        let tools = ToolIdentity {
            spock: text(digest(&std::env::current_exe().map_err(io_error)?)?.as_str())?,
            exporter: text(exporter_pin.as_str())?,
            checker: Some(text(checker.as_str())?),
        };
        let export = Command::new(exporter)
            .current_dir(&selection.root)
            .env("VRAI_CAPTURE", "1")
            .arg(&selection.entry)
            .output()
            .map_err(io_error)?;
        if !export.status.success() {
            return fail(
                EvidenceError::ToolFailure { exit: export.status.code() },
                "Surface export",
            );
        }
        let surface: Value = serde_json::from_slice(&export.stdout).map_err(decode_error)?;
        let Some(files) = surface["files"].as_array() else {
            return malformed("missing export files");
        };
        let paths = files
            .iter()
            .filter_map(|f| f["path"].as_str())
            .collect::<std::collections::BTreeSet<_>>();
        if surface["entry"] != selection.entry
            || surface["lowered"].get(&selection.model) != Some(&Value::Null)
            || paths.len() != files.len()
            || !paths.into_iter().eq(local.files.keys().map(String::as_str))
        {
            return malformed("Surface export and selected model disagree");
        }
        Ok(Self { directory, tools, surface })
    }

    pub(super) fn propose(
        &self,
        request: &Value,
        witness: Option<&str>,
    ) -> Result<Proposal, Failure> {
        let input = serde_json::to_vec(&json!({"request":request,"witness":witness}))
            .map_err(decode_error)?;
        serde_json::from_slice(&invoke(&self.directory, "propose", &input)?.stdout)
            .map_err(decode_error)
    }

    pub(super) fn verify(&self, packet: &[u8]) -> Result<Output, Failure> {
        invoke(&self.directory, "verify", packet)
    }
}
