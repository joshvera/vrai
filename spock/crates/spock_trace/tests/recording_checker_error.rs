//! #562 R1 review: a model whose invariant fails to evaluate gives a checker error, which says
//! nothing about the system. Capture must not record it as a conformance failure, and replay
//! must not call it reproduced.
#![cfg(feature = "check")]

use serde_json::{Value, json};
use spock_trace::drive::{Adapter, Applied, Drive, DriverError, Failure, Input};
use spock_trace::recording::{Captured, Recording, Verdict};

const SPEC: &str = "tests/drive/divides.spock";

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
        Recording::capture(SPEC, Some("m"), "two increments", &inputs, || Ok(Counter(0)));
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
        "format": "spock-recording/1",
        "spec": SPEC,
        "model": "m",
        "origin": { "directed": { "source": "forged" } },
        "inputs": inputs,
        "failed": { "failure": "conformance", "step": 2, "trace": failed.trace },
    });
    let recording = Recording::from_json(&forged.to_string()).unwrap();
    let verdict = recording.replay(|| Ok(Counter(0)));
    let Verdict::Differs { got, .. } = verdict else { panic!("{verdict:?}") };
    assert_eq!(got.failure, Failure::Spec);
    assert_eq!(got.step, 2);
}
