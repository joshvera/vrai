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
//! This is recorded-input replay, not a sealed package: it does not bind the spec's bytes,
//! the build or the host, and the adapter's `start` is trusted to make a fresh system.

use std::{fmt, process::ExitCode};

use serde::{Deserialize, Serialize};

use crate::drive::{Adapter, Drive, DriverError, Failed, Failure, Input};

/// The format of a recording. A reader accepts only the versions it names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Format {
    #[serde(rename = "spock-recording/1")]
    V1,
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
    origin: Origin,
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
    origin: Origin,
    inputs: Vec<Input>,
    failed: Outcome,
}

impl TryFrom<Unchecked> for Recording {
    type Error = RecordingError;

    fn try_from(u: Unchecked) -> Result<Recording, RecordingError> {
        // The only version there is: serde already refused any other.
        let Format::V1 = u.format;
        Recording::checked(u.spec, u.model, u.origin, u.inputs, u.failed)
    }
}

impl Recording {
    /// The recording of `failed`, a drive's conformance failure against `spec`'s `model`.
    /// Fails for any other failure: an adapter error or a missed coverage says nothing about
    /// the system that a replay could reproduce.
    pub fn of(
        spec: &str,
        model: Option<&str>,
        origin: Origin,
        failed: &Failed,
    ) -> Result<Recording, RecordingError> {
        Recording::checked(
            spec.to_string(),
            model.map(str::to_string),
            origin,
            failed.inputs.clone(),
            Outcome::of(failed),
        )
    }

    fn checked(
        spec: String,
        model: Option<String>,
        origin: Origin,
        inputs: Vec<Input>,
        failed: Outcome,
    ) -> Result<Recording, RecordingError> {
        let invalid = |why: String| Err(RecordingError::Invalid(why));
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
        Ok(Recording { format: Format::V1, spec, model, origin, inputs, failed })
    }

    /// Drives `spec`'s `model` with `inputs`, a schedule the caller chose (`source` says how),
    /// on the fresh system `start` makes, and records the conformance failure they lead to.
    /// A schedule that conforms, or a run that fails any other way, records nothing.
    pub fn capture<A: Adapter>(
        spec: &str,
        model: Option<&str>,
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
                Recording::of(spec, model, origin, &failed).map_err(Captured::Invalid)
            }
            Err(failed) => Err(Captured::Other(failed)),
        }
    }

    /// Reads a recording written by [`Recording::to_json`].
    pub fn from_json(text: &str) -> Result<Recording, RecordingError> {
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
    pub fn replay<A: Adapter>(&self, start: impl FnMut() -> Result<A, DriverError>) -> Verdict {
        let seed = match self.origin {
            Origin::Sampled { seed } => seed,
            Origin::Directed { .. } => 0,
        };
        let Ok(steps) = u32::try_from(self.inputs.len()) else {
            let why = "too many inputs".to_string();
            return Verdict::Differs {
                got: Outcome {
                    failure: Failure::Runtime(DriverError::Broken(why.clone())),
                    step: 0,
                    trace: String::new(),
                },
                why,
            };
        };
        let result = Drive::new(&self.spec, self.model.as_deref())
            .steps(steps)
            .experimental_run_recorded(seed, &self.inputs, start);
        match result {
            Ok(report) if report.steps == self.inputs.len() as u64 => {
                Verdict::Passed { steps: report.steps }
            }
            Ok(report) => {
                let why = format!(
                    "the run took {} of {} recorded inputs",
                    report.steps,
                    self.inputs.len()
                );
                Verdict::Differs {
                    got: Outcome {
                        failure: Failure::Runtime(DriverError::Broken(why.clone())),
                        step: u32::try_from(report.steps).unwrap_or(u32::MAX),
                        trace: String::new(),
                    },
                    why,
                }
            }
            Err(failed) => {
                let got = Outcome::of(&failed);
                if got == self.failed && failed.inputs == self.inputs {
                    Verdict::Reproduced
                } else {
                    Verdict::Differs { got, why: failed.message }
                }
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

/// The exit code for a command line, file or recording that can't be read, or a recording of a
/// spec or model the adapter does not drive.
pub const UNREADABLE: u8 = 3;

/// An adapter binary's replay command: `replay FILE` reads the recording in FILE, replays it
/// against a fresh system from `start` (given the recorded inputs, for an adapter whose input
/// alphabet depends on them), prints the [`Verdict`] as JSON and exits with its
/// [`Verdict::exit_code`], or [`UNREADABLE`]. The adapter drives `spec`'s `model` only: a
/// recording of anything else is not one it can replay.
pub fn replay_command<A: Adapter>(
    args: &[String],
    spec: &str,
    model: Option<&str>,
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
    if recording.spec() != spec || recording.model() != model {
        eprintln!(
            "{path}: a recording of {} model {}; this adapter drives {spec} model {}",
            recording.spec(),
            recording.model().unwrap_or("(default)"),
            model.unwrap_or("(default)")
        );
        return ExitCode::from(UNREADABLE);
    }
    let verdict = recording.replay(|| start(recording.inputs()));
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
        }
    }

    fn recording() -> Recording {
        Recording::of(
            "tests/drive/cache.spock",
            Some("hook"),
            Origin::Sampled { seed: 3 },
            &failed(),
        )
        .unwrap()
    }

    #[test]
    fn a_recording_round_trips_through_its_json() {
        let original = recording();
        let read = Recording::from_json(&original.to_json().unwrap()).unwrap();
        assert_eq!(read, original);
        assert_eq!(read.inputs(), failed().inputs.as_slice());
        assert_eq!(read.failed().failure, Failure::Conformance);
        let directed = Recording::of(
            "s.spock",
            None,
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
        let made = Recording::of("s.spock", None, Origin::Sampled { seed: 3 }, &broken);
        assert!(matches!(made, Err(RecordingError::Invalid(_))), "{made:?}");
    }

    #[test]
    fn a_step_count_or_trace_that_disagrees_with_the_inputs_is_rejected() {
        let mut short = failed();
        short.inputs.pop();
        assert!(Recording::of("s.spock", None, Origin::Sampled { seed: 3 }, &short).is_err());
        let mut lines = failed();
        lines.trace = "{\"state\":{}}\n".into();
        assert!(Recording::of("s.spock", None, Origin::Sampled { seed: 3 }, &lines).is_err());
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
    fn reading_rejects_another_version_unknown_fields_and_inconsistent_fields() {
        let mut value = serde_json::to_value(recording()).unwrap();
        value["format"] = json!("spock-recording/2");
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
