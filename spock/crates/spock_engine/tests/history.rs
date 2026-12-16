//! F0027. Establish the flat breadth-first baseline before introducing seeds.

mod common;

use spock_engine::{ErrorKind, Options, Outcome, cover_actions};

#[test]
fn flat_cover_misses_a_reachable_stale_answer_at_500_states() {
    let program = common::load(include_str!("../../../specs/history_read_index.spock"), "flat");
    let search = |limit| {
        let options =
            Options { workers: 1, progress: false, max_distinct: Some(limit), ..Options::exact() };
        let (report, coverage) = cover_actions(&program, &options);
        let coverage = coverage.expect("action coverage, including on a budget stop");
        println!("limit {limit}, distinct {}, covered depth {}", report.distinct, coverage.depth);
        (report.outcome, coverage)
    };
    let name = |id: spock_ir::ActionId| program.actions[id.index()].name.as_str();
    let (outcome, flat) = search(500);
    assert!(matches!(outcome, Outcome::Error { kind: ErrorKind::Budget, .. }), "{outcome:?}");
    assert!(!flat.complete);
    for stage in ["State::pending", "State::stale_pending", "State::stale_reuse"] {
        assert!(flat.witnesses.iter().any(|(id, _)| name(*id) == stage), "missed {stage}");
    }
    let goal = "State::stale_reuse_answered";
    assert!(flat.unreachable.iter().any(|&id| name(id) == goal));
    assert!(!flat.witnesses.iter().any(|(id, _)| name(*id) == goal));
    println!("{goal} missed within budget");

    // Same model, same search. Rule out a dead goal or a miss on the probe alone.
    let (outcome, full) = search(25_000);
    assert_eq!(outcome, Outcome::Ok);
    assert!(full.complete);
    let (_, witness) = full.witnesses.iter().find(|(id, _)| name(*id) == goal).expect(goal);
    let inputs = witness.len() - 2; // exclude init and the goal stutter
    assert_eq!(inputs, 12);
    assert!(flat.depth < inputs);
    println!("{goal} reached after {inputs} inputs");
}

#[cfg(feature = "experimental-history-goals")]
mod ladder {
    use super::*;
    use spock_engine::{
        State, Status, Value,
        cover::{self, Family, Unsupported},
        history::HistoryGoal,
    };
    use spock_ir::{Event, Program, Seen};
    use std::num::NonZeroUsize;

    const FORK: &str = "
type Key = 1..3;
effect Reads {
    action new() -> Self;
    action record(self, n: Int) -> (Self, Int);
    spec fn started(&self) -> Bool;
    spec fn done(&self) -> Bool;
    spec fn empty(&self) -> Bool;
}
struct Book { #n: Int }
impl Reads for Book {
    action new() -> Book { Book { #n: 0 } }
    action record(self, n: Int) -> (Book, Int) { (Book { #n: n }, 0) }
    spec fn started(&self) -> Bool { self.#n > 0 }
    spec fn done(&self) -> Bool { self.#n == 3 }
    spec fn empty(&self) -> Bool { self.#n == 0 }
}
struct State { n: Int, #reads: any Reads }
impl State {
    action init() -> State {
        let h = Reads::new();
        State { n: 0, #reads: h }
    }
    action start(self, k: Key) -> State {
        require self.n == 0;
        let (h, _) = self.#reads.record(k);
        State { ..self, n: k, #reads: h }
    }
    action finish(self) -> State {
        require self.n == 2;
        let (h, _) = self.#reads.record(3);
        State { ..self, n: 3, #reads: h }
    }
    action next(self) -> State { any { any k: Key { self.start(k) }, self.finish() } }
}
model m {
    type Reads = Book;
    init = State::init; next = State::next; deadlock = false;
    covers = [Reads::started, Reads::done];
}
";

    fn options(workers: usize, budget: u64) -> Options {
        Options { workers, progress: false, max_distinct: Some(budget), ..Options::exact() }
    }

    fn stages(p: &Program, workers: usize, k: usize, budget: u64) -> Vec<HistoryGoal> {
        let (report, covered) = cover::with_history(
            p,
            &options(workers, budget),
            &[Family::History],
            false,
            NonZeroUsize::new(k).unwrap(),
        );
        let c = covered.unwrap_or_else(|| panic!("{:?}", report.outcome));
        assert!(c.failure.is_none(), "{:?}", c.failure);
        c.history.unwrap()
    }

    // Demand the exact action, arguments, fields and empty op list on every step.
    fn replay(p: &Program, trace: &[State]) {
        let mut session = spock_engine::trace::Session::open(p, &Default::default()).unwrap();
        for (i, state) in trace.iter().enumerate() {
            assert_eq!(state.action.is_none(), i == 0);
            let event = Event {
                action: state
                    .action
                    .map(|id| (id, state.args.iter().cloned().map(Seen::Is).collect())),
                state: Seen::Fields(state.fields.iter().cloned().map(Seen::Is).collect()),
                line: i as u32 + 1,
                derived: Seen::Unknown,
                stutter: false,
                ops: Some(vec![]),
            };
            session.push(&event).unwrap();
        }
    }

    #[test]
    fn second_seed_keeps_its_own_prefix_and_a_complete_seeded_miss_is_bounded() {
        let p = common::load(FORK, "m");
        let one = stages(&p, 1, 1, 10);
        assert_eq!(one[1].status, Status::BudgetExhausted { depth: 0 });
        assert!(one[1].witnesses.is_empty());
        let two = stages(&p, 1, 2, 10);
        assert_eq!(two, stages(&p, 4, 2, 10));
        assert_eq!(two[1].seeds.len(), 2);
        let w = &two[1].witnesses[0];
        assert_eq!(w.trace[1].args, [Value::Int(2)]);
        assert_eq!(w.trace.len(), 3);
        assert!(two[0].shortest && !two[1].shortest);
        replay(&p, &w.trace);
        let actions = cover_actions(&p, &options(1, 10)).1.unwrap();
        let first = actions
            .witnesses
            .iter()
            .find(|(id, _)| p.actions[id.index()].name == "State::start")
            .unwrap();
        assert_eq!(first.1, two[0].witnesses[0].trace);
    }

    #[test]
    fn keyed_hits_include_present_keys_and_zero_length_segments() {
        let source = FORK
            .replace("any Reads", "Map<Key, any Reads>")
            .replace("n: 0, #reads: h", "n: 0, #reads: { k -> h for k: Key }")
            .replace(
                "let (h, _) = self.#reads.record",
                "let at = 2; let (h, _) = self.#reads[at].record",
            )
            .replace("#reads: h }", "#reads: self.#reads.update(at, h) }")
            .replace("Reads::started, Reads::done", "Reads::empty, Reads::empty, Reads::done");
        let p = common::load(&source, "m");
        let a = stages(&p, 1, 1, 10);
        assert_eq!(a, stages(&p, 4, 1, 10));
        assert_eq!(a[0].witnesses[0].trace.len(), 1);
        let w = &a[2].witnesses[0];
        assert_eq!(w.hits.iter().map(|h| h.depth).collect::<Vec<_>>(), [0, 0, 2]);
        assert_eq!(w.hits[0].key, Some(Value::Int(1)));
        assert_eq!(w.hits[2].key, Some(Value::Int(2)));
        replay(&p, &w.trace);
    }

    #[test]
    fn constraints_undefined_goals_and_budget_boundaries() {
        let constrained = FORK
            .replace(
                "action next(self)",
                "fn allowed(self, after: State) -> Bool { after.n < 3 } action next(self)",
            )
            .replace("deadlock = false;", "deadlock = false; step_constraints = [State::allowed];");
        let p = common::load(&constrained, "m");
        let a = stages(&p, 4, 2, 10);
        assert!(matches!(a[1].status, Status::BudgetExhausted { .. }));
        let p = common::load(&FORK.replace("self.#n > 0", "10 / self.#n > 1"), "m");
        let a = stages(&p, 1, 2, 1);
        assert_eq!(a, stages(&p, 4, 2, 1));
        assert_eq!(a[0].distinct, 3);
        assert_eq!(a[0].witnesses.len(), 2);
        assert_eq!(a[1].status, Status::BudgetExhausted { depth: 0 });
        let p = common::load(&FORK.replace("self.#n > 0", "self.#n > 5"), "m");
        let a = stages(&p, 1, 2, 10);
        assert_eq!(a[0].status, Status::Unreachable);
        assert_eq!(a[1].distinct, 0);
    }

    #[test]
    fn empty_inventory_and_symmetry_are_explicit() {
        let mut p = common::load(FORK, "m");
        p.model.covers.clear();
        assert!(stages(&p, 1, 2, 10).is_empty());
        let source = FORK
            .replace("type Key", "type Node; type Key")
            .replace("model m {", "model m { type Node = {a, b}; symmetry = [Node];");
        let p = common::load(&source, "m");
        let c = cover::cover(&p, &options(1, 10), &[Family::History]).1.unwrap();
        assert_eq!(c.unsupported, [(Family::History, Unsupported::Symmetry)]);
    }

    const TOY: &str = include_str!("fixtures/history_read_index.spock");

    #[test]
    fn ladder_beats_flat_at_the_same_total_budget() {
        let p = common::load(TOY, "m");
        let mut flat = p.clone();
        flat.model.covers.drain(..3);
        let budget = 125;
        assert!(matches!(
            stages(&flat, 1, 1, 4 * budget)[0].status,
            Status::BudgetExhausted { .. }
        ));
        for k in [8, 16, 24, 32, 48, 64, 96] {
            let a = stages(&p, 1, k, budget);
            for goal in &a {
                println!(
                    "k {k} stage {} {:?} depth {} distinct {} projected {} hits {}",
                    goal.stage,
                    goal.status,
                    goal.depth,
                    goal.distinct,
                    goal.projected_distinct,
                    goal.witnesses.len()
                );
            }
            if let Some(w) = a[3].witnesses.first() {
                assert_eq!(a, stages(&p, 4, k, budget));
                replay(&p, &w.trace);
                return;
            }
        }
        panic!("ladder missed the stale answer");
    }
}
