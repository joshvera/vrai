#![cfg(feature = "check")]

use serde_json::{Value, json};
use spock_trace::drive::{Adapter, Applied, Drive, DriverError, Failure, Input};

struct Counter {
    applied: bool,
}

impl Adapter for Counter {
    fn inputs(&self) -> Vec<Input> {
        vec![Input { action: "State::incr".into(), args: json!(["a"]) }]
    }

    fn apply(&mut self, _: &Input) -> Result<Applied, DriverError> {
        self.applied = true;
        Ok(Applied::Took)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        Ok(if self.applied {
            json!({"x": "wrong", "done": ["a"]})
        } else {
            json!({"x": 0, "done": []})
        })
    }
}

#[test]
fn out_of_type_observation_names_the_input_step() {
    let failed = Drive::new("tests/counter.spock", Some("two"))
        .steps(1)
        .seeds(0..1)
        .run(|| Ok(Counter { applied: false }))
        .unwrap_err();
    assert_eq!(failed.step, 1, "{failed:?}");
    assert!(matches!(failed.failure, Failure::Runtime(DriverError::Unmodelled(_))));
    assert_eq!(failed.trace.lines().count(), 1);
}
