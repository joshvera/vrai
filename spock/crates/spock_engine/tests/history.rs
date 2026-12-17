//! F0027. Flat breadth-first baseline and experimental history ladder.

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
        history::{HistoryGoal, SeedSelection},
    };
    use spock_ir::{Event, Program, Seen};
    use std::num::NonZeroUsize;

    const FORK: &str = include_str!("fixtures/history_fork.spock");

    fn options(workers: usize, budget: u64) -> Options {
        Options { workers, progress: false, max_distinct: Some(budget), ..Options::exact() }
    }

    fn stages(p: &Program, workers: usize, k: usize, budget: u64) -> Vec<HistoryGoal> {
        selected(p, workers, NonZeroUsize::new(k).unwrap(), budget)
    }

    fn selected(
        p: &Program,
        workers: usize,
        selection: impl Into<SeedSelection>,
        budget: u64,
    ) -> Vec<HistoryGoal> {
        let (report, covered) =
            cover::with_history(p, &options(workers, budget), &[Family::History], false, selection);
        let c = covered.unwrap_or_else(|| panic!("{:?}", report.outcome));
        assert!(c.failure.is_none(), "{:?}", c.failure);
        c.history.unwrap()
    }

    // Demand the exact action, arguments, fields and empty op list on every step.
    fn replay(p: &Program, trace: &[State]) -> spock_engine::trace::Session {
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
        session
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
    fn step_constraint_blocks_finish_but_exempts_history_observations() {
        use spock_engine::{
            history::ReplayProbes,
            walk::{Disagreement, Expect, Replay},
        };
        use spock_ir::{BinOp, Expr, ExprKind, FnId, Function, Local, LocalId, Type};

        let mut p = common::load(FORK, "m");
        let check = |p: &Program| {
            let probes = ReplayProbes::new(p);
            let matches = |i, action: spock_ir::ActionId, args: &[Value]| match i {
                0 => p.actions[action.index()].name == "State::start" && args == [Value::Int(2)],
                1 => action == probes.actions[0],
                2 => p.actions[action.index()].name == "State::finish",
                3 => action == probes.actions[1],
                _ => false,
            };
            let replay = Replay {
                expect: &[Expect::Taken; 4],
                matches: &matches,
                found: Default::default(),
            };
            let report = probes.replay(&options(1, 10), &replay, &[1, 3]);
            assert_eq!(report.outcome, Outcome::Ok);
            replay.found.into_inner().unwrap()
        };
        assert_eq!(check(&p), None);

        // Source-level opacity forbids a second State parameter on this
        // model. Install the two-state predicate directly in validated IR:
        // after.n > self.n + 1 permits 0 -> 2, but no stutter or 2 -> 3.
        let span = p.model.span;
        let state = p.intern(Type::Def(p.state));
        let int = p.intern(Type::Int);
        let boolean = p.intern(Type::Bool);
        let n = |index| {
            let receiver = Expr { kind: ExprKind::Local(LocalId(index)), ty: state, span };
            Box::new(Expr { kind: ExprKind::Field(Box::new(receiver), 0), ty: int, span })
        };
        let one = Expr { kind: ExprKind::Int(1), ty: int, span };
        let bound = Expr { kind: ExprKind::Binary(BinOp::Add, n(0), Box::new(one)), ty: int, span };
        p.model.step_constraints.push(FnId(p.fns.len() as u32));
        p.fns.push(Function {
            name: "State::jump".into(),
            params: 2,
            locals: ["self", "after"]
                .map(|name| Local { name: name.into(), ty: state, span })
                .to_vec(),
            ret: boolean,
            body: Expr {
                kind: ExprKind::Binary(BinOp::Gt, n(1), Box::new(bound)),
                ty: boolean,
                span,
            },
            recursive: false,
            span,
        });
        p.validate().unwrap();
        assert!(p.model.constraints.is_empty());
        let ladder = stages(&p, 1, 2, 10);
        assert_eq!(ladder[0].witnesses.len(), 1);
        assert_eq!(ladder[0].witnesses[0].trace[1].args, [Value::Int(2)]);
        assert!(matches!(ladder[1].status, Status::BudgetExhausted { .. }));
        assert_eq!(check(&p), Some(Disagreement { input: 2, taken: false }));
    }

    #[test]
    fn constraints_undefined_goals_and_budget_boundaries() {
        let constrained = FORK
            .replace(
                "action next(self)",
                "fn allowed(self) -> Bool { self.n < 3 } action next(self)",
            )
            .replace("deadlock = false;", "deadlock = false; constraints = [State::allowed];");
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

    #[test]
    fn wide_frontiers_keep_the_same_order_and_cutoff() {
        let source = FORK
            .replace("1..3", "1..301")
            .replace("self.n == 2;", "self.n > 0;")
            .replace("record(3)", "record(301)")
            .replace("n: 3,", "n: 301,")
            .replace("#n == 3", "#n == 301");
        let p = common::load(&source, "m");
        let a = stages(&p, 1, 256, 280);
        assert_eq!(a, stages(&p, 4, 256, 280));
        assert_eq!(a[0].distinct, 301);
        assert_eq!(a[1].seeds.len(), 256);
        assert_eq!(a[1].witnesses[0].trace, stages(&p, 1, 1, 280)[1].witnesses[0].trace);
    }

    #[test]
    fn stripping_the_monitor_preserves_the_reachable_states() {
        let source = FORK
            .replace("self.#n > 0", "true")
            .replace(
                "action next(self)",
                "action mark(self) -> State {
                let (h, _) = self.#reads.record(7);
                State { ..self, #reads: h }
            }
            action next(self)",
            )
            .replace("any { any k", "any { self.mark(), any k");
        let plain = common::load("
            type Key = 1..3;
            struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action mark(self) -> State { self }
                action start(self, k: Key) -> State { require self.n == 0; State { n: k } }
                action finish(self) -> State { require self.n == 2; State { n: 3 } }
                action next(self) -> State { any { self.mark(), any k: Key { self.start(k) }, self.finish() } }
            }
            model m { init = State::init; next = State::next; deadlock = false; }
        ", "m");
        let checked = spock_engine::check(&plain, &options(1, 20));
        assert_eq!(checked.outcome, Outcome::Ok);
        // Enumerate the plain transition graph independently of the history search.
        let value = |s: &State| match s.fields.as_slice() {
            [Value::Int(n)] => *n,
            fields => panic!("unexpected visible state {fields:?}"),
        };
        let mut expected = std::collections::BTreeSet::new();
        let mut pending: Vec<_> =
            replay(&plain, &[]).initial_states(20).unwrap().into_iter().map(|s| vec![s]).collect();
        while let Some(trace) = pending.pop() {
            if expected.insert(value(trace.last().unwrap())) {
                for step in replay(&plain, &trace).enabled_steps(20).unwrap() {
                    let mut path = trace.clone();
                    path.push(step.next_state);
                    pending.push(path);
                }
            }
        }
        assert_eq!(expected.len() as u64, checked.distinct);
        let project = |model: &str| {
            let p = common::load(model, "m");
            let mut a = stages(&p, 1, 20, 20);
            assert_eq!(a[0].distinct, 8);
            assert_eq!(a[0].projected_distinct, checked.distinct);
            let mut projected = std::collections::BTreeSet::new();
            for w in &mut a[0].witnesses {
                for s in &mut w.trace {
                    s.fields.pop();
                    if let Some(id) = s.action {
                        let name = &p.actions[id.index()].name;
                        let i =
                            plain.actions.iter().position(|action| action.name == *name).unwrap();
                        s.action = Some(spock_ir::ActionId(i as u32));
                    }
                }
                projected.insert(value(w.trace.last().unwrap()));
            }
            (projected, a)
        };

        // Seed a wrong workload write while leaving the monitor unchanged.
        // Both counts still agree. Only the reachable sets expose the swap.
        let divergent = source.replace("n: 3, #reads: h", "n: 4, #reads: h");
        let (wrong, _) = project(&divergent);
        assert_eq!(wrong.len(), expected.len());
        assert_eq!(expected.difference(&wrong).copied().collect::<Vec<_>>(), [3]);
        assert_eq!(wrong.difference(&expected).copied().collect::<Vec<_>>(), [4]);
        println!("projection control: equal counts, missing 3, unexpected 4");

        let (projected, stages) = project(&source);
        assert_eq!(projected, expected);
        for w in &stages[0].witnesses {
            replay(&plain, &w.trace);
        }
    }

    #[test]
    fn nested_ghost_changes_do_not_split_the_visible_state() {
        let source = include_str!("fixtures/history_nested.spock");
        let sequence = source
            .replace("aux: Aux,", "aux: Seq<Aux>,")
            .replace("aux: Aux { n: 0, #tag: 0 }", "aux: [Aux { n: 0, #tag: 0 }]")
            .replace(
                "aux: Aux { ..self.aux, #tag: 1 - self.aux.#tag }",
                "aux: [Aux { ..self.aux.head(), #tag: 1 - self.aux.head().#tag }]",
            );
        let map = source
            .replace("aux: Aux,", "aux: Map<Bool, Aux>,")
            .replace("aux: Aux { n: 0, #tag: 0 }", "aux: {false -> Aux { n: 0, #tag: 0 }}")
            .replace(
                "aux: Aux { ..self.aux, #tag: 1 - self.aux.#tag }",
                "aux: self.aux.update(false, Aux { ..self.aux[false], #tag: 1 - self.aux[false].#tag })",
            );
        for model in [source, &sequence, &map] {
            for workers in [1, 4] {
                let p = common::load(model, "m");
                let a = stages(&p, workers, 4, 10);
                assert_eq!(a[0].distinct, 2);
                assert_eq!(a[0].projected_distinct, 1, "a nested #tag leaked into projection");
                let changed = model.replace("#tag: 1 - ", "n: 1 - ").replace(".#tag }", ".n }");
                let p = common::load(&changed, "m");
                let a = stages(&p, workers, 4, 10);
                assert_eq!(a[0].distinct, 2);
                assert_eq!(a[0].projected_distinct, 2, "visible n must still distinguish states");
            }
        }
    }

    const TOY: &str = include_str!("fixtures/history_read_index.spock");

    #[test]
    fn by_depth_fills_spare_slots_in_bfs_order_and_keeps_terminal_hits() {
        let p = common::load(FORK, "m");
        let spread = |k| selected(&p, 1, SeedSelection::ByDepth(NonZeroUsize::new(k).unwrap()), 10);
        // Two starts at depth one, then finish at depth two.
        assert_eq!(spread(1), stages(&p, 1, 1, 10));
        assert_eq!(spread(3), stages(&p, 1, 3, 10));
        let two = spread(2);
        assert_eq!(two[1].seeds.len(), 2);
        assert_eq!(two[0].witnesses[1].hits[0].depth, 2);
        let w = &two[1].witnesses[0];
        assert_eq!(w.hits[1].depth, 0);
        replay(&p, &w.trace);

        // With no next stage, return both shortest witnesses even under ByDepth.
        let mut single = p.clone();
        single.model.covers.truncate(1);
        let policy = SeedSelection::ByDepth(NonZeroUsize::new(2).unwrap());
        assert_eq!(selected(&single, 1, policy, 10), stages(&single, 1, 2, 10));
    }

    #[test]
    fn by_depth_keeps_a_stale_read_with_an_echo_still_in_flight() {
        // Ask only for stale and answered. Once elected, a follower cannot
        // echo a new probe. The useful prefix needs an earlier send and echo.
        let source = TOY.replace(
            "Reads::pending, Reads::stale, Reads::reused, Reads::answered",
            "Reads::stale, Reads::answered",
        );
        let p = common::load(&source, "m");
        let k = NonZeroUsize::new(4).unwrap();
        let budget = 25_000;
        let depths = |stage: &HistoryGoal| {
            stage.witnesses.iter().map(|w| w.hits[0].depth).collect::<Vec<_>>()
        };
        let first = selected(&p, 1, k, budget);
        assert_eq!(depths(&first[0]), [4, 4, 4, 5]);
        assert!(matches!(first[1].status, Status::BudgetExhausted { .. }));
        assert!(first[1].witnesses.is_empty());

        let policy = SeedSelection::ByDepth(k);
        let spread = selected(&p, 1, policy, budget);
        assert_eq!(spread, selected(&p, 4, policy, budget));
        assert_eq!(spread[0].distinct, first[0].distinct);
        assert_eq!(spread[0].projected_distinct, first[0].projected_distinct);
        assert_eq!(spread[0].witnesses[0], first[0].witnesses[0]);
        assert_eq!(depths(&spread[0]), [4, 5, 6, 7]);
        assert_eq!(spread[1].seeds.len(), k.get());
        assert_eq!(spread[1].status, Status::Reached);
        let w = &spread[1].witnesses[0];
        let prefix = w.hits[0].depth;
        assert!(
            w.trace[..=prefix]
                .iter()
                .any(|s| s.action.is_some_and(|a| p.actions[a.index()].name == "State::echo"))
        );
        assert!(spread[0].witnesses.iter().any(|s| s.trace == w.trace[..=prefix]));
        replay(&p, &w.trace);
        println!("stale at {prefix}, answered after {} more inputs", w.hits[1].depth);

        let fixed = common::load(&source.replace("self.reuse(c)", "self.request(c)"), "m");
        let control = selected(&fixed, 1, policy, budget);
        assert_eq!(control[0].status, Status::Reached);
        assert!(matches!(control[1].status, Status::BudgetExhausted { .. }));
        assert!(control[1].witnesses.is_empty());
    }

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
        let k = 24;
        let a = stages(&p, 1, k, budget);
        assert_eq!(a, stages(&p, 4, k, budget));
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
            assert_eq!(goal.status, Status::Reached);
        }
        // A completed level can overshoot the nominal limit. Give flat the
        // sum of the actual counts too, so the win cannot depend on overshoot.
        let actual = a.iter().map(|s| s.distinct).sum();
        let extra = stages(&flat, 1, 1, actual);
        println!("flat limit {actual}, distinct {}, depth {}", extra[0].distinct, extra[0].depth);
        assert!(matches!(extra[0].status, Status::BudgetExhausted { .. }));
        let w = &a[3].witnesses[0];
        assert_eq!(w.trace.len(), 13);
        assert_eq!(w.hits.iter().map(|h| h.depth).sum::<usize>(), 12);
        replay(&p, &w.trace);
    }

    #[test]
    fn unique_pending_contexts_prevent_stale_answers() {
        // request rejects contexts already in the queue. Use it for later
        // reads too, so a new client cannot inherit the head's ticket.
        let fixed = TOY.replace("self.reuse(c)", "self.request(c)");
        let mut p = common::load(&fixed, "m");
        p.model.covers.drain(..3);
        assert_eq!(stages(&p, 1, 1, 25_000)[0].status, Status::Unreachable);
    }
}
