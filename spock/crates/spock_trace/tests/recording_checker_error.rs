//! #562 R1 review: a model whose invariant fails to evaluate gives a checker error, which says
//! nothing about the system. Capture must not record it as a conformance failure, and replay
//! must not call it reproduced.
#![cfg(feature = "check")]

use serde_json::{Value, json};
use spock_trace::Coverage;
use spock_trace::drive::{Adapter, Applied, Drive, DriverError, Failure, Input};
use spock_trace::recording::{Build, Captured, Recording, Replaying, Verdict};

const SPEC: &str = "tests/drive/divides.spock";

fn build() -> Build {
    Build { adapter: "counter test".into(), source: "counter".into() }
}

/// A counter that conforms: the model's invariant is what fails, at x == 2.
struct Counter(i64);

impl Adapter for Counter {
    fn inputs(&self) -> Vec<Input> {
        vec![inc()]
    }

    fn apply(&mut self, _: &Input) -> Result<Applied, DriverError> {
        self.0 += 1;
        Ok(Applied::Took)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        Ok(json!({ "x": self.0 }))
    }
}

fn inc() -> Input {
    Input { action: "State::inc".into(), args: json!([]) }
}

#[test]
fn a_checker_error_is_not_captured_as_a_conformance_failure() {
    let inputs = [inc(), inc()];
    let captured =
        Recording::capture(SPEC, Some("m"), build(), "two increments", &inputs, || Ok(Counter(0)));
    let Err(Captured::Other(failed)) = captured else { panic!("{captured:?}") };
    assert_eq!(failed.failure, Failure::Spec, "{failed}");
    assert_eq!(failed.step, 2);
    assert!(failed.message.contains("division by zero"), "{}", failed.message);
}

#[test]
fn a_recording_that_calls_a_checker_error_conformance_never_reproduces() {
    let inputs = vec![inc(), inc()];
    let failed = Drive::new(SPEC, Some("m"))
        .steps(2)
        .experimental_run_recorded(0, &inputs, || Ok(Counter(0)))
        .unwrap_err();
    let forged = json!({
        "format": "spock-recording/2",
        "spec": SPEC,
        "model": "m",
        "spec_digest": spock_trace::recording::spec_digest(SPEC, Some("m")).unwrap(),
        "build": build(),
        "origin": { "directed": { "source": "forged" } },
        "inputs_digest": spock_trace::recording::inputs_digest(&inputs),
        "inputs": inputs,
        "failed": { "failure": "conformance", "step": 2, "trace": failed.trace },
    });
    let recording = Recording::from_json(&forged.to_string()).unwrap();
    let under = Replaying { spec: SPEC, model: Some("m"), build: build(), sources: &["counter"] };
    let verdict = recording.replay(&under, || Ok(Counter(0))).unwrap();
    let Verdict::Differs { got, .. } = verdict else { panic!("{verdict:?}") };
    assert_eq!(got.failure, Failure::Spec);
    assert_eq!(got.step, 2);
}

/// Two processes' counter (`tests/counter.spock`), incremented by `a` once.
struct Incremented(bool);

impl Adapter for Incremented {
    fn inputs(&self) -> Vec<Input> {
        vec![Input { action: "State::incr".into(), args: json!(["a"]) }]
    }

    fn apply(&mut self, _: &Input) -> Result<Applied, DriverError> {
        self.0 = true;
        Ok(Applied::Took)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        Ok(if self.0 { json!({"x": 1, "done": ["a"]}) } else { json!({"x": 0, "done": []}) })
    }
}

/// #562 R1 review, then R3: the coverage recheck once reloaded the spec, and a reload that
/// failed was taken for a conformance failure. The recheck now checks against the program the
/// drive loaded, so a spec removed after the load can't change what a conforming run is.
#[test]
fn a_coverage_recheck_does_not_read_the_spec_again() {
    let dir = std::env::temp_dir().join(format!("spock-cover-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("counter.spock");
    let gone = dir.join("counter.spock.gone");
    std::fs::copy("tests/counter.spock", &spec).unwrap();
    let spec_path = spec.to_str().unwrap().to_string();
    let result =
        Drive::new(&spec_path, Some("two")).steps(1).seeds(0..1).coverage(Coverage::default()).run(
            || {
                // The drive loaded the spec already: nothing after this may read it.
                std::fs::rename(&spec, &gone).map_err(|e| DriverError::Broken(e.to_string()))?;
                Ok(Incremented(false))
            },
        );
    std::fs::remove_dir_all(&dir).unwrap();
    let report = result.unwrap_or_else(|failed| panic!("{failed}"));
    assert_eq!(report.steps, 1);
}

/// #562 R3 review: a recording binds the spec the drive was checked against. Here the spec
/// changes between the drive's load and the end of the run, as an adapter's `start` may do:
/// the recording must carry the digest of the program that diverged, so a replay under the
/// restored spec is refused rather than passed.
#[test]
fn a_recording_binds_the_spec_the_drive_loaded() {
    let dir = std::env::temp_dir().join(format!("spock-bound-spec-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("divides.spock");
    let by_one = std::fs::read_to_string(SPEC).unwrap();
    let by_three = by_one.replace("x: self.x + 1", "x: self.x + 3");
    assert_ne!(by_one, by_three);
    std::fs::write(&spec, &by_three).unwrap();
    let spec_path = spec.to_str().unwrap().to_string();

    let inputs = [inc()];
    let recording =
        Recording::capture(&spec_path, Some("m"), build(), "one increment", &inputs, || {
            // The drive already loaded the by-three program: put the by-one spec back.
            std::fs::write(&spec, &by_one).map_err(|e| DriverError::Broken(e.to_string()))?;
            Ok(Counter(0))
        })
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(recording.failed().step, 1);

    let under =
        Replaying { spec: &spec_path, model: Some("m"), build: build(), sources: &["counter"] };
    let replayed = recording.replay(&under, || Ok(Counter(0)));
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(replayed.is_err(), "replayed under another spec than it failed against: {replayed:?}");
}

/// #562 R3 review: the coverage recheck checks the run against the program the drive loaded,
/// not the spec file as it is after the run. Here `start` swaps the by-one spec for a by-three
/// one after the drive loaded it: the by-one counter conforms to what it was driven against.
#[test]
fn the_coverage_recheck_uses_the_program_the_drive_loaded() {
    let dir = std::env::temp_dir().join(format!("spock-cover-loaded-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("divides.spock");
    let by_one = std::fs::read_to_string(SPEC).unwrap();
    let by_three = by_one.replace("x: self.x + 1", "x: self.x + 3");
    std::fs::write(&spec, &by_one).unwrap();
    let spec_path = spec.to_str().unwrap().to_string();
    let result =
        Drive::new(&spec_path, Some("m")).steps(1).seeds(0..1).coverage(Coverage::default()).run(
            || {
                std::fs::write(&spec, &by_three).map_err(|e| DriverError::Broken(e.to_string()))?;
                Ok(Counter(0))
            },
        );
    std::fs::remove_dir_all(&dir).unwrap();
    let report = result.unwrap_or_else(|failed| panic!("{failed}"));
    assert_eq!(report.steps, 1);
}
