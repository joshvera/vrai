//! F0027. The monitor executes, but only the real handler is a driver operation.
#![cfg(feature = "experimental-ghost-carriers")]

use spock_engine::{Options, Outcome, check, trace, validate};
use spock_ir::{ActionId, Event, OpSeen, Program, Seen, Trace, Value};

const SOURCE: &str = "
type Key = 0..2;
effect Monitor {
    action new() -> Self;
    action record(self, n: Int) -> (Self, Int);
}
struct Book { #last: Int }
impl Monitor for Book {
    action new() -> Book { Book { #last: 0 } }
    action record(self, n: Int) -> (Book, Int) { (Book { #last: n }, self.#last) }
}
effect Store {
    action new() -> Self;
    action put(self, n: Int) -> Self;
}
struct Disk { n: Int }
impl Store for Disk {
    action new() -> Disk { Disk { n: 0 } }
    action put(self, n: Int) -> Disk { Disk { n } }
}
struct State { n: Int, store: any Store, #books: Map<Key, any Monitor>, #seen: Int }
impl State {
    action init() -> State {
        let b = Monitor::new();
        let d = Store::new();
        State { n: 0, store: d, #books: { k -> b for k: Key }, #seen: 0 }
    }
    action tick(self) -> State {
        let k = 0;
        let (b, previous) = self.#books[k].record(self.n + 1);
        require self.n < 2;
        let d = self.store.put(self.n);
        State { ..self, n: self.n + 1, store: d, #books: self.#books.update(k, b), #seen: previous }
    }
    action step(self) -> State { self.tick() }
    fn observed(self) -> Bool { self.n != 2 || self.#seen == 1 }
}
model m {
    type Monitor = Book; type Store = Disk;
    init = State::init; next = State::step; deadlock = false;
    invariants = [State::observed];
}
";

fn load() -> Program {
    spock_types::load("mixed.spock", SOURCE, Some("m"))
        .unwrap_or_else(|d| panic!("{}", d.render("mixed.spock", SOURCE)))
}

#[test]
fn monitor_runs_and_only_real_operations_are_traced() {
    let p = load();
    let report = check(&p, &Options { workers: 1, progress: false, ..Options::exact() });
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!(report.distinct, 3);
    let action = |name| ActionId(p.actions.iter().position(|a| a.name == name).unwrap() as u32);
    let put = action("Disk::put");
    assert!(p.commits(put));
    assert!(!p.commits(action("Book::record")));
    let event = |line, action, ops| Event {
        action,
        state: Seen::Unknown,
        derived: Seen::Unknown,
        line,
        stutter: false,
        ops,
    };
    let replay = |ops| {
        let trace = Trace {
            events: vec![
                event(1, None, None),
                event(2, Some((action("State::tick"), vec![])), Some(ops)),
            ],
            ..Trace::default()
        };
        validate(&p, &trace, &trace::Options::default()).outcome
    };
    let real = OpSeen {
        action: put,
        args: vec![Seen::Is(Value::Int(0))],
        res: Seen::Unknown,
        on: Seen::Unknown,
        field: None,
    };
    let outcome = replay(vec![real]);
    assert!(matches!(outcome, trace::Outcome::Matches { .. }), "{outcome:?}");
    assert!(matches!(replay(vec![]), trace::Outcome::Diverges { .. }));
}

#[test]
fn real_calls_still_commit_and_cannot_consume_a_ghost_result() {
    for (call, reason) in [
        ("let d = self.store.put(previous);", "action call argument"),
        ("let d = self.store.put(self.n); require self.n == 0;", "after an operation"),
    ] {
        let source = SOURCE.replace("let d = self.store.put(self.n);", call);
        let d = spock_types::load("mixed.spock", &source, Some("m")).unwrap_err();
        assert!(d.message.contains(reason), "expected {reason}, got {}", d.message);
    }
}
