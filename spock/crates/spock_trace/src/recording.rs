//! Experimental, and hidden from the docs as [`Drive::experimental_run_recorded`] is (F0024,
//! #562): a drive's failure saved as a file, to replay later against a fresh build of the
//! system, in a fresh process.
//!
//! A [`Recording`] holds the spec and model the run was checked against, where its inputs came
//! from ([`Origin`]), the inputs in order, and the failure they led to ([`Outcome`]): its class,
//! its step and the trace the drive checked. [`Recording::replay`] gives the same inputs, one
//! by one, to a fresh system through [`Drive::experimental_run_recorded`] and says whether the
//! failure came back exactly ([`Verdict::Reproduced`]), whether every input now conforms
//! ([`Verdict::Passed`]), or whether the run failed some other way ([`Verdict::Differs`]).
//! [`replay_command`] is that as a command for an adapter's own binary.
//!
//! A recording binds what it was made against (format 2): the digest of the spec's files
//! ([`spec_digest`]), the adapter build that made it ([`Build`]), and the digest of its inputs
//! in order ([`inputs_digest`]). [`Recording::replay`] refuses ([`Refused`]) a recording whose
//! bindings the replaying side does not match, rather than give a verdict.
//!
//! This is recorded-input replay, not a sealed package: a recording forged whole, its digests
//! recomputed, still reads, nothing binds the host, and the adapter's `start` is trusted to
//! make a fresh system.

use std::{cell::RefCell, fmt, path::Path, process::ExitCode};

use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::check::resolve_spec_path;
use crate::drive::{Adapter, Drive, DriverError, Failed, Failure, Input};

/// The format of a recording. A reader accepts only the versions it names: format 1 bound no
/// digests, and is not read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Format {
    #[serde(rename = "spock-recording/2")]
    V2,
}

/// The adapter build a recording was made with, or a replay runs on, as the adapter reports it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Build {
    /// The adapter: its crate, version and whatever else pins the code that drives the system.
    pub adapter: String,
    /// The digest of the system source this build compiled.
    pub source: String,
}

/// What an adapter binary replays against: the spec and model it drives, its own build, and
/// every system source digest it can compile and drive (its own among them).
#[derive(Debug, Clone)]
pub struct Replaying<'a> {
    pub spec: &'a str,
    pub model: Option<&'a str>,
    pub build: Build,
    pub sources: &'a [&'a str],
}

/// Why a recording was not replayed: one of its bindings is not the replaying side's.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused(pub String);

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "refused: {}", self.0)
    }
}

impl std::error::Error for Refused {}

/// SHA-256, in lower-case hex, of `tag` then each of `parts`, every one prefixed by its length.
fn digest<'a>(tag: &'a str, parts: impl IntoIterator<Item = &'a [u8]>) -> String {
    let mut hasher = Sha256::new();
    for part in std::iter::once(tag.as_bytes()).chain(parts) {
        hasher.update((part.len() as u64).to_be_bytes());
        hasher.update(part);
    }
    hasher.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// `value` as JSON with object keys sorted and no whitespace, whatever order it was read in.
fn canonical(value: &Value, out: &mut String) {
    match value {
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push('{');
            for (k, key) in keys.into_iter().enumerate() {
                if k > 0 {
                    out.push(',');
                }
                out.push_str(&Value::String(key.clone()).to_string());
                out.push(':');
                if let Some(item) = map.get(key) {
                    canonical(item, out);
                }
            }
            out.push('}');
        }
        Value::Array(items) => {
            out.push('[');
            for (k, item) in items.iter().enumerate() {
                if k > 0 {
                    out.push(',');
                }
                canonical(item, out);
            }
            out.push(']');
        }
        other => out.push_str(&other.to_string()),
    }
}

/// The digest of `inputs` in order: their count, then each one's action and its arguments as
/// canonical JSON.
pub fn inputs_digest(inputs: &[Input]) -> String {
    let mut parts = vec![(inputs.len() as u64).to_be_bytes().to_vec()];
    for input in inputs {
        let mut args = String::new();
        canonical(&input.args, &mut args);
        parts.push(input.action.as_bytes().to_vec());
        parts.push(args.into_bytes());
    }
    digest("spock-recording/2 inputs", parts.iter().map(Vec::as_slice))
}

/// Reads modules from disk as a drive does, and keeps what it read.
struct Reading(RefCell<Vec<(String, String)>>);

impl spock_types::Files for Reading {
    fn read(&self, path: &str) -> Result<String, String> {
        let text = spock_types::Files::read(&spock_types::Disk, path)?;
        self.0.borrow_mut().push((path.to_string(), text.clone()));
        Ok(text)
    }

    fn identity(
        &self,
        path: &str,
    ) -> Result<spock_types::FileIdentity, spock_types::FileIdentityError> {
        spock_types::Files::identity(&spock_types::Disk, path)
    }
}

/// The digest of the spec at `spec` with `model` as it is on disk now: the spec's bytes and
/// every module it uses, each named by its path from the spec's folder, or by the loader's own
/// spelling of it (which may be absolute) for a module outside that folder. A drive computes
/// it from the very bytes it loads, once ([`crate::drive::Failed::spec_digest`]).
pub fn spec_digest(spec: &str, model: Option<&str>) -> Result<String, String> {
    load(spec, model).map(|loaded| loaded.digest)
}

/// A spec's model as a drive loaded it: everything the drive checks against comes from here,
/// so nothing it decides reads the spec from disk a second time.
pub(crate) struct Loaded {
    pub(crate) program: spock_ir::Program,
    /// The [`spec_digest`] of the bytes `program` was built from.
    pub(crate) digest: String,
    /// The entry file's path and text, for rendering a check against `program`.
    pub(crate) path: String,
    pub(crate) source: String,
}

/// Loads `spec`'s `model` as a drive does, and the [`spec_digest`] of the bytes it read.
pub(crate) fn load(spec: &str, model: Option<&str>) -> Result<Loaded, String> {
    let resolved = resolve_spec_path(Path::new(spec));
    let path = resolved.display().to_string();
    let source =
        std::fs::read_to_string(&resolved).map_err(|e| format!("can't read {path}: {e}"))?;
    let reading = Reading(RefCell::new(Vec::new()));
    let program = spock_types::load_all_with(&path, &source, model, &reading)
        .map_err(|errors| spock_report::diagnostics(&errors, &path, &source, false))?;
    let folder = resolved.parent().unwrap_or(Path::new(""));
    let mut files: Vec<(String, String)> = reading
        .0
        .into_inner()
        .into_iter()
        .map(|(module, text)| {
            let name = Path::new(&module)
                .strip_prefix(folder)
                .map_or(module.clone(), |p| p.display().to_string());
            (name, text)
        })
        .collect();
    files.sort();
    files.dedup();
    let entry = [b"".as_slice(), source.as_bytes()];
    let modules = files.iter().flat_map(|(name, text)| [name.as_bytes(), text.as_bytes()]);
    let digest = digest("spock-recording/2 spec", entry.into_iter().chain(modules));
    Ok(Loaded { program, digest, path, source })
}

/// Where a recording's inputs came from.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Origin {
    /// A drive chose them, running this seed: `SPOCK_DRIVE_SEED` selects that run again.
    Sampled { seed: u64 },
    /// The caller chose them (a model walk, a schedule written by hand), as `source` says.
    Directed { source: String },
}

/// How a run failed: what a drive's [`Failed`] says, less what depends on the process.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Outcome {
    pub failure: Failure,
    /// The step it failed at, from 1.
    pub step: u32,
    /// The run as the JSON-lines trace the drive checked, the failing line last.
    pub trace: String,
}

impl Outcome {
    fn of(failed: &Failed) -> Outcome {
        Outcome { failure: failed.failure.clone(), step: failed.step, trace: failed.trace.clone() }
    }
}

/// Why a recording can't be made or read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordingError {
    /// The text is not a recording in a format this build reads.
    Json(String),
    /// The fields disagree with each other.
    Invalid(String),
}

impl fmt::Display for RecordingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecordingError::Json(why) => write!(f, "not a recording: {why}"),
            RecordingError::Invalid(why) => write!(f, "invalid recording: {why}"),
        }
    }
}

impl std::error::Error for RecordingError {}

/// A conformance failure and the inputs that led to it, as [`Recording::of`] checked them.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Unchecked")]
pub struct Recording {
    format: Format,
    spec: String,
    model: Option<String>,
    spec_digest: String,
    build: Build,
    origin: Origin,
    inputs_digest: String,
    inputs: Vec<Input>,
    failed: Outcome,
}

/// A recording as read, before [`Recording::of`]'s checks.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Unchecked {
    format: Format,
    spec: String,
    model: Option<String>,
    spec_digest: String,
    build: Build,
    origin: Origin,
    inputs_digest: String,
    inputs: Vec<Input>,
    failed: Outcome,
}

impl TryFrom<Unchecked> for Recording {
    type Error = RecordingError;

    fn try_from(u: Unchecked) -> Result<Recording, RecordingError> {
        // The only version there is: serde already refused any other.
        let Format::V2 = u.format;
        let recording = Recording {
            format: u.format,
            spec: u.spec,
            model: u.model,
            spec_digest: u.spec_digest,
            build: u.build,
            origin: u.origin,
            inputs_digest: u.inputs_digest,
            inputs: u.inputs,
            failed: u.failed,
        };
        recording.checked()
    }
}

impl Recording {
    /// The recording of `failed`, a drive's conformance failure against `spec`'s `model` with
    /// the adapter `build`. Fails for any other failure: an adapter error or a missed coverage
    /// says nothing about the system that a replay could reproduce.
    pub fn of(
        spec: &str,
        model: Option<&str>,
        build: Build,
        origin: Origin,
        failed: &Failed,
    ) -> Result<Recording, RecordingError> {
        // The spec the drive checked the run against, not the file as it is now.
        let spec_digest = failed
            .spec_digest
            .clone()
            .ok_or_else(|| RecordingError::Invalid("the drive loaded no spec to bind".into()))?;
        Recording {
            format: Format::V2,
            spec: spec.to_string(),
            model: model.map(str::to_string),
            spec_digest,
            build,
            origin,
            inputs_digest: inputs_digest(&failed.inputs),
            inputs: failed.inputs.clone(),
            failed: Outcome::of(failed),
        }
        .checked()
    }

    fn checked(self) -> Result<Recording, RecordingError> {
        let Recording { inputs, failed, .. } = &self;
        let invalid = |why: String| Err(RecordingError::Invalid(why));
        // Kept apart from the caller: computed here, from the inputs as read.
        if self.inputs_digest != inputs_digest(inputs) {
            return invalid("the inputs digest is not the digest of the inputs in order".into());
        }
        if failed.failure != Failure::Conformance {
            return invalid(format!("records only conformance failures, not {:?}", failed.failure));
        }
        if inputs.is_empty() || failed.step as usize != inputs.len() {
            return invalid(format!(
                "a failure at step {} needs that many inputs, the last the failing one; got {}",
                failed.step,
                inputs.len()
            ));
        }
        // The initial state, then a line per input: a failing line is the last one.
        if failed.trace.lines().count() != inputs.len() + 1 {
            return invalid(format!(
                "{} inputs need a trace of {} lines, got {}",
                inputs.len(),
                inputs.len() + 1,
                failed.trace.lines().count()
            ));
        }
        // Each line after the first names the input it took, the failing one last: a schedule
        // changed after the recording was made must not replay against the old failure.
        for (number, line) in failed.trace.lines().enumerate() {
            let line: serde_json::Value = serde_json::from_str(line)
                .map_err(|e| RecordingError::Invalid(format!("trace line {}: {e}", number + 1)))?;
            let named = (line.get("action"), line.get("args"));
            let expected = number.checked_sub(1).and_then(|k| inputs.get(k));
            let agrees = match (expected, named) {
                (None, (None, None)) => true,
                (Some(input), (Some(serde_json::Value::String(action)), Some(args))) => {
                    *action == input.action && *args == input.args
                }
                _ => false,
            };
            if !agrees {
                let wanted = expected.map_or("no input".to_string(), |input| input.to_string());
                return invalid(format!("trace line {} does not name {wanted}", number + 1));
            }
        }
        Ok(self)
    }

    /// Drives `spec`'s `model` with `inputs`, a schedule the caller chose (`source` says how),
    /// on the fresh system `start` makes, and records the conformance failure they lead to.
    /// A schedule that conforms, or a run that fails any other way, records nothing.
    pub fn capture<A: Adapter>(
        spec: &str,
        model: Option<&str>,
        build: Build,
        source: &str,
        inputs: &[Input],
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> Result<Recording, Captured> {
        let steps = u32::try_from(inputs.len())
            .map_err(|_| Captured::Invalid(RecordingError::Invalid("too many inputs".into())))?;
        let result =
            Drive::new(spec, model).steps(steps).experimental_run_recorded(0, inputs, start);
        match result {
            Ok(report) => Err(Captured::Conforms { steps: report.steps }),
            Err(failed) if failed.failure == Failure::Conformance => {
                let origin = Origin::Directed { source: source.to_string() };
                Recording::of(spec, model, build, origin, &failed).map_err(Captured::Invalid)
            }
            Err(failed) => Err(Captured::Other(failed)),
        }
    }

    /// Reads a recording written by [`Recording::to_json`]. Format 1 binds no digests: it is
    /// refused, to be recorded again.
    pub fn from_json(text: &str) -> Result<Recording, RecordingError> {
        let format =
            serde_json::from_str::<Value>(text).ok().and_then(|v| v.get("format").cloned());
        if format == Some(Value::String("spock-recording/1".into())) {
            return Err(RecordingError::Invalid(
                "spock-recording/1 binds no spec, build or inputs digest: record it again".into(),
            ));
        }
        serde_json::from_str(text).map_err(|e| match e.classify() {
            // `try_from`'s checks come back as data errors carrying their own message.
            serde_json::error::Category::Data if e.to_string().starts_with("invalid recording") => {
                RecordingError::Invalid(e.to_string())
            }
            _ => RecordingError::Json(e.to_string()),
        })
    }

    pub fn to_json(&self) -> Result<String, RecordingError> {
        serde_json::to_string_pretty(self)
            .map(|text| text + "\n")
            .map_err(|e| RecordingError::Json(e.to_string()))
    }

    pub fn spec(&self) -> &str {
        &self.spec
    }

    pub fn model(&self) -> Option<&str> {
        self.model.as_deref()
    }

    pub fn spec_digest(&self) -> &str {
        &self.spec_digest
    }

    pub fn build(&self) -> &Build {
        &self.build
    }

    pub fn inputs_digest(&self) -> &str {
        &self.inputs_digest
    }

    pub fn origin(&self) -> &Origin {
        &self.origin
    }

    pub fn inputs(&self) -> &[Input] {
        &self.inputs
    }

    pub fn failed(&self) -> &Outcome {
        &self.failed
    }

    /// Gives the recorded inputs, in order, to the fresh system `start` makes, and compares
    /// the run with the recorded failure.
    /// Refuses unless `under` replays what this recording binds: the same spec path and model,
    /// the recorded adapter, and system sources the adapter supports, the recorded one and its
    /// own. [`Recording::replay`] also checks the spec digest, of the files the drive loads.
    pub fn bound(&self, under: &Replaying<'_>) -> Result<(), Refused> {
        let refuse = |why: String| Err(Refused(why));
        if self.spec != under.spec || self.model() != under.model {
            return refuse(format!(
                "a recording of {} model {}; this adapter drives {} model {}",
                self.spec,
                self.model().unwrap_or("(default)"),
                under.spec,
                under.model.unwrap_or("(default)")
            ));
        }
        if self.build.adapter != under.build.adapter {
            return refuse(format!(
                "recorded with the adapter {:?}; this is {:?}",
                self.build.adapter, under.build.adapter
            ));
        }
        for (whose, source) in
            [("recorded", &self.build.source), ("this build's", &under.build.source)]
        {
            if !under.sources.contains(&source.as_str()) {
                return refuse(format!(
                    "the {whose} source {source} is not one this adapter supports"
                ));
            }
        }
        Ok(())
    }

    /// [`Recording::bound`], then the recorded inputs, in order, given to the fresh system
    /// `start` makes, the run compared with the recorded failure. The verdict stands only if
    /// the drive checked the run against spec files with the recorded digest, the digest of
    /// the bytes that drive loaded, once.
    pub fn replay<A: Adapter>(
        &self,
        under: &Replaying<'_>,
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> Result<Verdict, Refused> {
        self.bound(under)?;
        let (loaded, verdict) = self.run(start);
        match loaded {
            Some(digest) if digest == self.spec_digest => Ok(verdict),
            Some(digest) => Err(Refused(format!(
                "the spec digest is {digest}, not the recorded {}: the spec's files changed",
                self.spec_digest
            ))),
            None => Err(Refused(format!("the drive loaded no spec: {verdict:?}"))),
        }
    }

    /// The verdict, and the digest of the spec files the drive loaded, if it loaded any.
    fn run<A: Adapter>(
        &self,
        start: impl FnMut() -> Result<A, DriverError>,
    ) -> (Option<String>, Verdict) {
        let seed = match self.origin {
            Origin::Sampled { seed } => seed,
            Origin::Directed { .. } => 0,
        };
        let Ok(steps) = u32::try_from(self.inputs.len()) else {
            let why = "too many inputs".to_string();
            let got = Outcome {
                failure: Failure::Runtime(DriverError::Broken(why.clone())),
                step: 0,
                trace: String::new(),
            };
            return (None, Verdict::Differs { got, why });
        };
        let result = Drive::new(&self.spec, self.model.as_deref())
            .steps(steps)
            .experimental_run_recorded(seed, &self.inputs, start);
        match result {
            Ok(report) if report.steps == self.inputs.len() as u64 => {
                (report.spec_digest, Verdict::Passed { steps: report.steps })
            }
            Ok(report) => {
                let why = format!(
                    "the run took {} of {} recorded inputs",
                    report.steps,
                    self.inputs.len()
                );
                let got = Outcome {
                    failure: Failure::Runtime(DriverError::Broken(why.clone())),
                    step: u32::try_from(report.steps).unwrap_or(u32::MAX),
                    trace: String::new(),
                };
                (report.spec_digest, Verdict::Differs { got, why })
            }
            Err(failed) => {
                let got = Outcome::of(&failed);
                let verdict = if got == self.failed && failed.inputs == self.inputs {
                    Verdict::Reproduced
                } else {
                    Verdict::Differs { got, why: failed.message.clone() }
                };
                (failed.spec_digest, verdict)
            }
        }
    }
}

/// Why [`Recording::capture`] recorded nothing.
#[derive(Debug)]
pub enum Captured {
    /// Every input conformed.
    Conforms { steps: u64 },
    /// The run failed, but not by conformance: an adapter or spec error.
    Other(Box<Failed>),
    /// The failure could not be recorded.
    Invalid(RecordingError),
}

impl fmt::Display for Captured {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Captured::Conforms { steps } => {
                write!(f, "all {steps} inputs conform: nothing to record")
            }
            Captured::Other(failed) => write!(f, "not a conformance failure: {failed}"),
            Captured::Invalid(e) => write!(f, "{e}"),
        }
    }
}

/// What replaying a [`Recording`] found.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Verdict {
    /// The same failure, at the same step, with the same trace byte for byte.
    Reproduced,
    /// The system took every recorded input, and each step conforms.
    Passed { steps: u64 },
    /// The run failed some other way: another class, step or trace, or the adapter broke.
    /// `why` is the drive's own message.
    Differs { got: Outcome, why: String },
}

impl Verdict {
    /// The exit code [`replay_command`] gives it.
    pub fn exit_code(&self) -> u8 {
        match self {
            Verdict::Reproduced => 0,
            Verdict::Passed { .. } => 1,
            Verdict::Differs { .. } => 2,
        }
    }
}

/// The exit code for a command line, file or recording that can't be read, or a recording
/// whose spec, model, build or digests the replaying side does not match ([`Refused`]).
pub const UNREADABLE: u8 = 3;

/// An adapter binary's replay command: `replay FILE` reads the recording in FILE, replays it
/// against a fresh system from `start` (given the recorded inputs, for an adapter whose input
/// alphabet depends on them), prints the [`Verdict`] as JSON and exits with its
/// [`Verdict::exit_code`], or [`UNREADABLE`] when it can't be read or [`Recording::bound`]
/// refuses it.
pub fn replay_command<A: Adapter>(
    args: &[String],
    under: &Replaying<'_>,
    mut start: impl FnMut(&[Input]) -> Result<A, DriverError>,
) -> ExitCode {
    let [command, path] = args else {
        eprintln!("usage: replay FILE");
        return ExitCode::from(UNREADABLE);
    };
    if command != "replay" {
        eprintln!("usage: replay FILE");
        return ExitCode::from(UNREADABLE);
    }
    let recording = match std::fs::read_to_string(path)
        .map_err(|e| e.to_string())
        .and_then(|text| Recording::from_json(&text).map_err(|e| e.to_string()))
    {
        Ok(recording) => recording,
        Err(why) => {
            eprintln!("{path}: {why}");
            return ExitCode::from(UNREADABLE);
        }
    };
    let verdict = match recording.replay(under, || start(recording.inputs())) {
        Ok(verdict) => verdict,
        Err(refused) => {
            eprintln!("{path}: {refused}");
            return ExitCode::from(UNREADABLE);
        }
    };
    match serde_json::to_string(&verdict) {
        Ok(json) => println!("{json}"),
        Err(e) => {
            eprintln!("can't print the verdict: {e}");
            return ExitCode::from(UNREADABLE);
        }
    }
    ExitCode::from(verdict.exit_code())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    const SPEC: &str = "tests/drive/cache.spock";

    fn build() -> Build {
        Build { adapter: "cache 1".into(), source: "a".repeat(64) }
    }

    fn input(action: &str, args: serde_json::Value) -> Input {
        Input { action: action.into(), args }
    }

    fn failed() -> Failed {
        Failed {
            seed: 3,
            step: 2,
            failure: Failure::Conformance,
            inputs: vec![input("State::put", json!(["b", "x"])), input("State::flush", json!([]))],
            trace: [
                json!({ "state": {} }),
                json!({ "action": "State::put", "args": ["b", "x"], "state": {} }),
                json!({ "action": "State::flush", "args": [], "state": {} }),
            ]
            .map(|line| line.to_string())
            .join("\n"),
            rejected: None,
            message: "line 3".into(),
            spec_digest: Some("b".repeat(64)),
        }
    }

    fn recording() -> Recording {
        Recording::of(SPEC, Some("hook"), build(), Origin::Sampled { seed: 3 }, &failed()).unwrap()
    }

    #[test]
    fn a_recording_round_trips_through_its_json() {
        let original = recording();
        let read = Recording::from_json(&original.to_json().unwrap()).unwrap();
        assert_eq!(read, original);
        assert_eq!(read.inputs(), failed().inputs.as_slice());
        assert_eq!(read.failed().failure, Failure::Conformance);
        let directed = Recording::of(
            SPEC,
            Some("hook"),
            build(),
            Origin::Directed { source: "spock walk s.spock --seed 6".into() },
            &failed(),
        )
        .unwrap();
        assert_eq!(Recording::from_json(&directed.to_json().unwrap()).unwrap(), directed);
    }

    #[test]
    fn verdicts_round_trip_and_keep_the_failure_class() {
        let got = Outcome {
            failure: Failure::Runtime(DriverError::Unmodelled("kind 9".into())),
            step: 4,
            trace: String::new(),
        };
        let differs = Verdict::Differs { got, why: "line 5".into() };
        for verdict in [Verdict::Reproduced, Verdict::Passed { steps: 2 }, differs] {
            let text = serde_json::to_string(&verdict).unwrap();
            assert_eq!(serde_json::from_str::<Verdict>(&text).unwrap(), verdict);
        }
    }

    #[test]
    fn only_a_conformance_failure_is_recorded() {
        let mut broken = failed();
        broken.failure = Failure::Runtime(DriverError::Broken("adapter".into()));
        let made = Recording::of(SPEC, Some("hook"), build(), Origin::Sampled { seed: 3 }, &broken);
        assert!(matches!(made, Err(RecordingError::Invalid(_))), "{made:?}");
    }

    #[test]
    fn a_step_count_or_trace_that_disagrees_with_the_inputs_is_rejected() {
        let mut short = failed();
        short.inputs.pop();
        assert!(
            Recording::of(SPEC, Some("hook"), build(), Origin::Sampled { seed: 3 }, &short)
                .is_err()
        );
        let mut lines = failed();
        lines.trace = "{\"state\":{}}\n".into();
        assert!(
            Recording::of(SPEC, Some("hook"), build(), Origin::Sampled { seed: 3 }, &lines)
                .is_err()
        );
    }

    /// #562 R1 review: an input changed after the recording was made, the trace left as it
    /// was, must not replay the changed schedule against the old failure.
    #[test]
    fn inputs_that_disagree_with_the_trace_are_rejected() {
        for (k, changed) in [
            (1, json!({ "action": "State::put", "args": ["a", "y"] })),
            (0, json!({ "action": "State::put", "args": ["b", "z"] })),
            (0, json!({ "action": "State::flush", "args": [] })),
        ] {
            let mut value = serde_json::to_value(recording()).unwrap();
            value["inputs"][k] = changed.clone();
            let err = Recording::from_json(&value.to_string()).unwrap_err();
            assert!(matches!(err, RecordingError::Invalid(_)), "input {k} as {changed}: {err}");
        }
        // The initial state names no action.
        let mut value = serde_json::to_value(recording()).unwrap();
        let trace = value["failed"]["trace"].as_str().unwrap().replacen(
            "{\"state\"",
            "{\"action\":\"State::put\",\"args\":[\"b\",\"x\"],\"state\"",
            1,
        );
        value["failed"]["trace"] = json!(trace);
        let err = Recording::from_json(&value.to_string()).unwrap_err();
        assert!(matches!(err, RecordingError::Invalid(_)), "{err}");
    }

    #[test]
    fn the_inputs_digest_binds_order_not_key_order_and_is_checked_on_reading() {
        let a = input("State::put", json!({ "k": "b", "v": "x" }));
        let b = input("State::put", json!({ "v": "x", "k": "b" }));
        let flush = input("State::flush", json!([]));
        assert_eq!(inputs_digest(&[a.clone(), flush.clone()]), inputs_digest(&[b, flush.clone()]));
        assert_ne!(inputs_digest(&[a.clone(), flush.clone()]), inputs_digest(&[flush, a]));

        let mut value = serde_json::to_value(recording()).unwrap();
        value["inputs_digest"] = json!("0".repeat(64));
        let err = Recording::from_json(&value.to_string()).unwrap_err();
        assert!(matches!(err, RecordingError::Invalid(_)), "{err}");
        let mut value = serde_json::to_value(recording()).unwrap();
        value["format"] = json!("spock-recording/1");
        let err = Recording::from_json(&value.to_string()).unwrap_err();
        assert!(err.to_string().contains("record it again"), "{err}");
    }

    #[test]
    fn reading_rejects_another_version_unknown_fields_and_inconsistent_fields() {
        let mut value = serde_json::to_value(recording()).unwrap();
        value["format"] = json!("spock-recording/3");
        let err = Recording::from_json(&value.to_string()).unwrap_err();
        assert!(matches!(err, RecordingError::Json(_)), "{err}");

        let mut value = serde_json::to_value(recording()).unwrap();
        value["seed"] = json!(3);
        assert!(matches!(Recording::from_json(&value.to_string()), Err(RecordingError::Json(_))));

        let mut value = serde_json::to_value(recording()).unwrap();
        value["failed"]["step"] = json!(1);
        let err = Recording::from_json(&value.to_string()).unwrap_err();
        assert!(matches!(err, RecordingError::Invalid(_)), "{err}");
    }
}
