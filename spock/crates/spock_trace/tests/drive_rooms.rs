//! A state only an observation during a call sees (F0022). `leave_all` emits an event per room
//! it leaves, as socket.io's in-memory adapter emits `leave-room`. One version updates both
//! indexes before each event; the other, like the adapter's `delAll`, still lists the room
//! for the socket when the event fires. Observing after the call, both conform: a hook on the
//! event, the adapter's `saw`, catches the second.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};

use serde_json::{Value, json};
use spock_trace::{
    Coverage, Spec,
    drive::{Adapter, Applied, DriverError, Failure, Input},
};

const SPEC: &str = "tests/drive/rooms.spock";
const SOCKS: [&str; 2] = ["s1", "s2"];
const ROOMS: [&str; 3] = ["r1", "r2", "r3"];

type Listener = Box<dyn Fn(&Rooms)>;

/// The system under test: two indexes and an event per room left. It logs nothing.
#[derive(Default)]
struct Rooms {
    rooms: BTreeMap<String, BTreeSet<String>>,
    sids: BTreeMap<String, BTreeSet<String>>,
    on_leave_room: Vec<Listener>,
    /// Emit before dropping the room from the socket's own index, as `delAll` does.
    stale_event: bool,
}

impl Rooms {
    fn join(&mut self, s: &str, r: &str) -> bool {
        let fresh = self.rooms.entry(r.into()).or_default().insert(s.into());
        self.sids.entry(s.into()).or_default().insert(r.into());
        fresh
    }

    fn leave(&mut self, s: &str, r: &str) -> bool {
        let was = self.rooms.entry(r.into()).or_default().remove(s);
        self.sids.entry(s.into()).or_default().remove(r);
        if was {
            self.emit();
        }
        was
    }

    fn leave_all(&mut self, s: &str) -> bool {
        let joined: Vec<String> = self.sids.get(s).into_iter().flatten().cloned().collect();
        for r in &joined {
            self.rooms.entry(r.clone()).or_default().remove(s);
            if !self.stale_event {
                self.sids.entry(s.into()).or_default().remove(r);
            }
            self.emit();
        }
        self.sids.remove(s);
        !joined.is_empty()
    }

    fn emit(&self) {
        for listener in &self.on_leave_room {
            listener(self);
        }
    }

    fn state(&self) -> Value {
        let read = |index: &BTreeMap<String, BTreeSet<String>>, keys: &[&str]| -> Value {
            keys.iter()
                .map(|k| (k.to_string(), json!(index.get(*k).cloned().unwrap_or_default())))
                .collect()
        };
        json!({ "rooms": read(&self.rooms, &ROOMS), "sids": read(&self.sids, &SOCKS) })
    }
}

/// The adapter: one call per input, the getters, and a listener on the system's own event.
struct Adapted {
    system: Rooms,
    seen: Rc<RefCell<Vec<Value>>>,
}

impl Adapted {
    fn new(stale_event: bool) -> Adapted {
        let seen = Rc::new(RefCell::new(Vec::new()));
        let mut system = Rooms { stale_event, ..Rooms::default() };
        let sink = seen.clone();
        system
            .on_leave_room
            .push(Box::new(move |rooms: &Rooms| sink.borrow_mut().push(rooms.state())));
        Adapted { system, seen }
    }
}

impl Adapter for Adapted {
    fn inputs(&self) -> Vec<Input> {
        let mut inputs = Vec::new();
        for action in ["State::join", "State::leave"] {
            for s in SOCKS {
                for r in ROOMS {
                    inputs.push(Input { action: action.into(), args: json!([s, r]) });
                }
            }
        }
        for s in SOCKS {
            inputs.push(Input { action: "State::leave_all".into(), args: json!([s]) });
        }
        inputs
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        let arg = |k: usize| input.args[k].as_str().unwrap_or_default().to_string();
        let took = match input.action.as_str() {
            "State::join" => self.system.join(&arg(0), &arg(1)),
            "State::leave" => self.system.leave(&arg(0), &arg(1)),
            "State::leave_all" => self.system.leave_all(&arg(0)),
            other => return Err(DriverError::Broken(format!("no input {other}"))),
        };
        Ok(if took { Applied::Took } else { Applied::Refused("nothing to do".into()) })
    }

    fn observe(&self) -> Result<Value, DriverError> {
        Ok(self.system.state())
    }

    fn saw(&mut self) -> Result<Vec<Value>, DriverError> {
        Ok(self.seen.borrow_mut().drain(..).collect())
    }
}

/// Without the hook: the adapter forgets what its listener saw.
struct AfterOnly(Adapted);

impl Adapter for AfterOnly {
    fn inputs(&self) -> Vec<Input> {
        self.0.inputs()
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        let applied = self.0.apply(input);
        self.0.seen.borrow_mut().clear();
        applied
    }

    fn observe(&self) -> Result<Value, DriverError> {
        self.0.observe()
    }
}

fn spec() -> Spec<'static> {
    Spec::new(SPEC, Some("small"))
}

#[test]
fn events_after_each_room_conform_with_full_coverage() {
    let report = spec()
        .drive()
        .seeds(0..100)
        .steps(20)
        .disabled_every(5)
        .coverage(Coverage::new().require_all_actions().require_all_fields().max_stutters(0))
        .assert_conforms(|| Ok(Adapted::new(false)));
    assert_eq!(report.seeds_run, 100);
    assert!(report.refused > 0, "refusals ran, and didn't count as stutters");
    assert!(report.coverage.missing_actions().is_empty());
}

#[test]
fn a_stale_event_conforms_when_observed_only_after_the_call() {
    spec().drive().seeds(0..100).steps(20).assert_conforms(|| Ok(AfterOnly(Adapted::new(true))));
}

#[test]
fn a_stale_event_fails_when_the_hook_sees_it() {
    let failed = spec()
        .drive()
        .seeds(0..100)
        .steps(20)
        .run(|| Ok(Adapted::new(true)))
        .expect_err("the hook sees the stale index");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
    assert_eq!(failed.inputs.last().map(|i| i.action.as_str()), Some("State::leave_all"));
    assert!(failed.rejected.is_some(), "spock trace rejects the failing trace too");
}
