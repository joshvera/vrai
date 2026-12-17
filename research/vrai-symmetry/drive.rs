//! Built once as an example in the pinned M0 spock_trace checkout. The
//! candidate has no link to this binary. Each request waits for a complete
//! observation from the adapter before the drive picks its next input.
use std::io::{self, Read, Write};

use serde_json::{Value, json};
use spock_engine::{trace, walk::Rng};
use spock_trace::{
    Coverage, check_str,
    drive::{Adapter, Applied, Drive, DriverError, Failure, Input},
};

struct Batch {
    panel: String,
    slots: Vec<&'static str>,
    state: Value,
}

fn exchange(request: Value) -> Value {
    println!("{request}");
    io::stdout().flush().unwrap();
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    serde_json::from_str(&line).expect("full adapter observation")
}

impl Adapter for Batch {
    fn inputs(&self) -> Vec<Input> {
        let input = |name: &str, args| Input { action: format!("State::{name}"), args };
        let mut inputs = vec![input("begin_level", json!([self.panel]))];
        inputs.extend(self.slots.iter().map(|slot| input("discover", json!([slot]))));
        inputs.push(input("finish_level", json!([])));
        inputs.push(input("inspect", json!([])));
        inputs
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        self.state = exchange(json!({"action": input.action, "args": input.args}));
        Ok(Applied::Took)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        Ok(self.state.clone())
    }
}

fn replay(fixture: &str) {
    let source = std::fs::read_to_string(fixture).unwrap();
    let program = spock_types::load(fixture, &source, Some("m")).unwrap();
    let mut session = trace::Session::open(&program, &trace::Options::default()).unwrap();
    assert!(!session.has_hidden());
    let mut text = String::new();
    io::stdin().read_to_string(&mut text).unwrap();
    let events = spock_types::trace(&program, "edge.jsonl", &text).unwrap();
    let initial = text.lines().count() == 1;
    let report = session.validate(&events);
    let verdict = match &report.outcome {
        trace::Outcome::Matches { .. } => "pass",
        trace::Outcome::InvariantViolated { at, name, .. }
            if *at == usize::from(!initial) && name == "State::valid" => "fail",
        trace::Outcome::Diverges { at: 1, .. } => "impossible",
        other => panic!("unexpected edge replay {other:?}"),
    };
    let path = report.outcome.behavior();
    if initial {
        assert_eq!(path.len(), 1);
        assert_eq!(path[0].event, Some(0));
        assert!(path[0].state.action.is_none() && path[0].state.args.is_empty());
    } else if verdict != "impossible" {
        assert_eq!(path.len(), 2);
        assert_eq!((path[0].event, path[1].event), (Some(0), Some(1)));
        let step = &path[1].state;
        assert_eq!(program.actions[step.action.unwrap().index()].name, "State::next");
        assert!(step.args.is_empty());
    }
    println!("{}", json!({"verdict": verdict, "path": path}));
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "expect" {
        return expectation(&args[2], &args[3]);
    }
    if args[1] == "edge" {
        return replay(&args[2]);
    }
    let spec = &args[1];
    let program = spock_types::load(spec, &std::fs::read_to_string(spec).unwrap(), None).unwrap();
    assert!(program.model.hidden.is_empty());
    assert!(std::env::var_os(spock_trace::drive::SEED_ENV).is_none());
    let seed = args.get(4).map(|s| s.parse::<u64>().unwrap());
    let mut slots: Vec<_> = args[3].chars().map(|c| match c {
        '3' => "Three", '5' => "Five", '7' => "Seven", '9' => "Nine",
        _ => panic!("invalid slot"),
    }).collect();
    if seed.is_none() {
        // Invert the drive's draws among remaining enabled slots. Seeded
        // campaigns instead offer canonical order and take the actual draws.
        let mut rng = Rng::new(0);
        rng.below(1);
        let mut live: Vec<_> = (0..slots.len()).collect();
        for slot in slots.clone() {
            let index = live.remove(rng.below(live.len()));
            slots[index] = slot;
        }
    }
    let seed = seed.unwrap_or(0);
    let steps = slots.len() + 3;
    assert!(steps <= 32);
    let coverage = Coverage::new().require_all_fields().require_all_properties().max_stutters(0);
    let result = Drive::new(spec, Some("keep_protocol"))
        .steps(steps as u32)
        .seeds(seed..seed + 1)
        .coverage(coverage)
        .run(|| Ok(Batch {
            panel: args[2].clone(),
            slots: slots.clone(),
            state: exchange(json!({"init": true})),
        }));
    let evidence = match result {
        Ok(r) => {
            assert_eq!((r.seeds_run, r.steps, r.refused, r.unsupported), (1, steps as u64, 0, 0));
            assert_eq!((r.coverage.lines, r.coverage.stutters), (steps + 1, 0));
            json!({"status":"match", "steps":r.steps, "refused":r.refused,
                   "unsupported":r.unsupported, "stutters":r.coverage.stutters,
                   "fields":r.coverage.observed_fields, "actions":r.taken})
        }
        Err(f) => {
            assert_eq!(f.failure, Failure::Conformance, "{f}");
            // The V1 pair finishes on step 4, a four-slot schedule on 6.
            // Require the first divergence to reproduce at its exact input.
            let step = f.step as usize;
            assert!((1..=steps).contains(&step), "{f}");
            assert_eq!(f.rejected.as_ref().unwrap().line, Some(f.step + 1), "{f}");
            let (prefix, _) = f.trace.rsplit_once('\n').unwrap();
            let before = check_str(spec, None, prefix).unwrap();
            assert_eq!((before.lines, before.stutters), (step, 0));
            let again = check_str(spec, None, &f.trace).unwrap_err();
            assert_eq!(again.line, Some(f.step + 1));
            let events = spock_types::trace(&program, "rejected.jsonl", &f.trace).unwrap();
            let replayed = spock_engine::validate(&program, &events, &trace::Options::default());
            assert!(matches!(replayed.outcome, trace::Outcome::Diverges { at, .. } if at == step));
            json!({"status":"rejected", "step":f.step, "message":f.message,
                   "trace":f.trace, "replay":again.to_string()})
        }
    };
    println!("{}", json!({"drive":evidence}));
}

// Reproduce the entire one-worker result on the pinned reference engine.
// Independently validate invariant traces with exact actions, arguments and states.
fn expectation(fixture: &str, model: &str) {
    use spock_engine::{Backend, Options, Outcome};
    use spock_ir::{Event, Seen, Trace};
    let source = std::fs::read_to_string(fixture).unwrap();
    let program = spock_types::load(fixture, &source, Some(model)).unwrap();
    let one = Options { workers: 1, ..Options::exact() };
    let report = spock_engine::check_on(&program, &one, Backend::Vm);
    let mut replay = Value::Null;
    if let Outcome::InvariantViolated { name, trace: states } = &report.outcome {
        let events = states.iter().enumerate().map(|(i, state)| Event {
            action: state.action.map(|a| (a, state.args.iter().cloned().map(Seen::Is).collect())),
            state: Seen::Fields(state.fields.iter().cloned().map(Seen::Is).collect()),
            derived: Seen::Unknown, line: i as u32 + 1, stutter: false, ops: None,
        }).collect();
        let input = Trace { events, ..Trace::default() };
        let result = spock_engine::validate(&program, &input, &trace::Options::default());
        let trace::Outcome::InvariantViolated { name: failed, at, behavior } = result.outcome
            else { panic!("invariant did not replay") };
        assert_eq!(&failed, name);
        assert_eq!(at + 1, states.len());
        assert_eq!(behavior.len(), states.len());
        for (i, step) in behavior.iter().enumerate() {
            assert_eq!(step.event, Some(i));
            assert_eq!(&step.state, &states[i]);
        }
        replay = json!({"input":input, "behavior":behavior, "name":failed});
    }
    println!("{}", json!({"report":report, "replay":replay}));
}
