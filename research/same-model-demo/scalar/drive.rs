// Experimental, linked to the existing spock_trace library. The implementation
// knows the capacity and increment, never the model's current or next state.
use spock_trace::drive::{Adapter, Applied, Drive, DriverError, Failure, Input, Value};

const STEP: &str = "S::step";
const SEED: u64 = 273;

#[derive(Default)]
struct Counter {
    n: i64,
}

impl Counter {
    fn advance(&mut self, capacity: i64) -> Result<(), DriverError> {
        let sum = self
            .n
            .checked_add(2)
            .ok_or_else(|| DriverError::Unmodelled("overflow".into()))?;
        self.n = sum.min(capacity);
        Ok(())
    }
}

struct Subject {
    counter: Counter,
    capacity: i64,
}

impl Adapter for Subject {
    fn inputs(&self) -> Vec<Input> {
        vec![Input {
            action: STEP.into(),
            args: Value::Array(vec![]),
        }]
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        if !self.inputs().contains(input) {
            return Ok(Applied::Unsupported(input.to_string()));
        }
        self.counter.advance(self.capacity)?;
        Ok(Applied::Took)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        let state = Value::Object([("n".into(), self.counter.n.into())].into_iter().collect());
        println!("{state}");
        Ok(state)
    }
}

fn main() -> Result<(), String> {
    let (capacity, expected) = match std::env::args().nth(1).as_deref() {
        Some("two") => (2, "invariant S::safe is violated at line 2"),
        Some("off-by-one") => (1, "the spec's S::step gives n = 2, and the line says n = 1"),
        Some("one") => (1, ""),
        _ => return Err("expected two, off-by-one or one".into()),
    };
    let result = Drive::new("capture.spock", Some("demo"))
        .seeds(SEED..SEED + 1)
        .steps(2)
        .run(|| {
            Ok(Subject {
                counter: Counter::default(),
                capacity,
            })
        });
    match result {
        Ok(r)
            if expected.is_empty()
                && r.seeds_run == 1
                && r.steps == 2
                && r.refused == 0
                && r.unsupported == 0
                && r.taken.get(STEP) == Some(&2) =>
        {
            println!("matched")
        }
        Err(e)
            if !expected.is_empty()
                && e.failure == Failure::Conformance
                && e.seed == SEED
                && e.step == 1
                && e.inputs.len() == 1
                && e.message.contains(expected)
                && e.rejected.as_ref().and_then(|r| r.line) == Some(2) =>
        {
            println!("{expected}");
            println!("{}", e.trace);
        }
        other => return Err(format!("unexpected drive result: {other:?}")),
    }
    Ok(())
}
