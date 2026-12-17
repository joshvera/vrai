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

struct Pair {
    panel: String,
    slots: [&'static str; 2],
    state: Value,
}

fn exchange(request: Value) -> Value {
    println!("{request}");
    io::stdout().flush().unwrap();
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    serde_json::from_str(&line).expect("full adapter observation")
}

impl Adapter for Pair {
    fn inputs(&self) -> Vec<Input> {
        let input = |name: &str, args| Input { action: format!("State::{name}"), args };
        vec![
            input("begin_level", json!([self.panel])),
            input("discover", json!([self.slots[0]])),
            input("discover", json!([self.slots[1]])),
            input("finish_level", json!([])),
            input("inspect", json!([])),
        ]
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
    let report = session.validate(&events);
    let verdict = match &report.outcome {
        trace::Outcome::Matches { .. } => "pass",
        trace::Outcome::InvariantViolated { at: 1, name, .. } if name == "State::valid" => "fail",
        trace::Outcome::Diverges { at: 1, .. } => "impossible",
        other => panic!("unexpected edge replay {other:?}"),
    };
    let path = report.outcome.behavior();
    if verdict != "impossible" {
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
    if args[1] == "edge" {
        return replay(&args[2]);
    }
    let spec = &args[1];
    let program = spock_types::load(spec, &std::fs::read_to_string(spec).unwrap(), None).unwrap();
    assert!(program.model.hidden.is_empty());
    assert!(std::env::var_os(spock_trace::drive::SEED_ENV).is_none());
    // The first pick has one enabled begin. Put the requested first slot
    // at the index the frozen drive picks from the two enabled discoveries.
    let mut rng = Rng::new(0);
    rng.below(1);
    let mut slots = match args[3].as_str() {
        "93" => ["Nine", "Three"],
        "39" => ["Three", "Nine"],
        _ => panic!("not a pair"),
    };
    slots.swap(0, rng.below(2));
    let coverage = Coverage::new().require_all_fields().require_all_properties().max_stutters(0);
    let result = Drive::new(spec, Some("keep_protocol"))
        .steps(5)
        .seeds(0..1)
        .coverage(coverage)
        .run(|| Ok(Pair {
            panel: args[2].clone(),
            slots,
            state: exchange(json!({"init": true})),
        }));
    let evidence = match result {
        Ok(r) => {
            assert_eq!((r.seeds_run, r.steps, r.refused, r.unsupported), (1, 5, 0, 0));
            assert_eq!((r.coverage.lines, r.coverage.stutters), (6, 0));
            json!({"status":"match", "steps":r.steps, "refused":r.refused,
                   "unsupported":r.unsupported, "stutters":r.coverage.stutters,
                   "fields":r.coverage.observed_fields, "actions":r.taken})
        }
        Err(f) => {
            assert_eq!(f.failure, Failure::Conformance, "{f}");
            assert_eq!(f.step, 4, "{f}");
            assert_eq!(f.rejected.as_ref().unwrap().line, Some(5), "{f}");
            let (prefix, _) = f.trace.rsplit_once('\n').unwrap();
            let before = check_str(spec, None, prefix).unwrap();
            assert_eq!((before.lines, before.stutters), (4, 0));
            let again = check_str(spec, None, &f.trace).unwrap_err();
            assert_eq!(again.line, Some(5));
            let events = spock_types::trace(&program, "rejected.jsonl", &f.trace).unwrap();
            let replayed = spock_engine::validate(&program, &events, &trace::Options::default());
            assert!(matches!(replayed.outcome, trace::Outcome::Diverges { at: 4, .. }));
            json!({"status":"rejected", "step":f.step, "message":f.message,
                   "trace":f.trace, "replay":again.to_string()})
        }
    };
    println!("{}", json!({"drive":evidence}));
}
