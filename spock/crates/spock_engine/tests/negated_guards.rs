//! Baseline for experimental whole-action refusal goals (#418).
mod common;

use std::collections::HashSet;

use spock_engine::cover::negated_guards::{self, Refusal};
use spock_engine::cover::{self, Family};
use spock_engine::walk::{Expect, Replay};
use spock_engine::{Options, Outcome, Status, Value};
use spock_ir::{ActionId, Program};

const MEMBERSHIP: &str = "
    type Node = 0..2;
    effect Storage {
        action new() -> Self;
        action save(self, n: Node) -> Self;
    }
    struct Disk { last: Node }
    impl Storage for Disk {
        action new() -> Disk { Disk { last: 0 } }
        action save(self, n: Node) -> Disk { Disk { last: n } }
    }
    struct State { member: Map<Node, Bool>, leader: Node, disk: any Storage }
    impl State {
        action init() -> State {
            let disk = Storage::new();
            State { member: { n -> true for n: Node }, leader: 0, disk }
        }
        action remove(self, n: Node) -> State {
            require self.member[n];
            State { ..self, member: self.member.update(n, false) }
        }
        action campaign(self, n: Node) -> State {
            require self.member[n] || self.leader == n;
            let disk = self.disk.save(n);
            State { ..self, leader: n, disk }
        }
        action offer(self, n: Node) -> State { self.campaign(n) }
        action next(self) -> State { any n: Node { self.remove(n), self.offer(n) } }
    }
    model m { type Storage = Disk; init = State::init; next = State::next; deadlock = false; }
";

#[test]
fn guards_skips_effectful_campaign_but_probes_the_pure_control() {
    let pure = MEMBERSHIP
        .replace("let disk = self.disk.save(n);", "")
        .replace("leader: n, disk", "leader: n");
    for (source, effectful) in [(MEMBERSHIP, true), (pure.as_str(), false)] {
        let program = common::load(source, "m");
        let id = |name: &str| {
            ActionId(program.actions.iter().position(|a| a.name == name).unwrap() as u32)
        };
        let campaign = id("State::campaign");
        assert_eq!(program.does_op(campaign), effectful);
        assert_eq!(program.does_op(id("State::offer")), effectful);
        let options = Options { workers: 1, progress: false, ..Options::exact() };
        let (report, covered) = cover::cover(&program, &options, &[Family::Guards]);
        assert_eq!(report.outcome, Outcome::Ok);
        let covered = covered.unwrap();
        assert!(covered.failure.is_none());
        let goals = covered.guards.unwrap();
        assert!(goals.iter().any(|g| g.action == id("State::remove") && g.witness.is_some()));
        let goal = goals.iter().find(|g| g.action == campaign);
        if effectful {
            assert!(goal.is_none(), "legacy guards excludes campaign before search");
        } else {
            let (prefix, probe) = goal.unwrap().witness.as_ref().unwrap();
            assert_eq!(prefix.len(), 2);
            assert_eq!(prefix[1].action, Some(id("State::remove")));
            assert_eq!(probe.action, Some(campaign));
            assert_eq!(probe.args, prefix[1].args);
        }
    }
}

fn guarded(program: &Program) -> HashSet<ActionId> {
    cover::plan(program, &[Family::Guards])
        .guards
        .unwrap()
        .into_iter()
        .map(|goal| goal.action)
        .collect()
}

#[test]
#[ignore = "corpus inventory for #418, run with just negated-guards-test"]
fn guard_inventory() {
    let mut parse_errors = 0;
    let mut load_errors = 0;
    let mut models = 0;
    let mut eligible = 0;
    let mut inputs = 0;
    let mut excluded = Vec::new();
    let paths = std::env::var("SPOCK_CORPUS").unwrap();
    for relative in paths.lines() {
        let path = format!("{}/../../{relative}", env!("CARGO_MANIFEST_DIR"));
        let source = std::fs::read_to_string(&path).unwrap();
        let file = match spock_syntax::parse(&source) {
            Ok(file) => file,
            Err(d) => {
                println!("parse error {path}: {}", d.message);
                parse_errors += 1;
                continue;
            }
        };
        for model in spock_types::models(&file) {
            let program = match spock_types::load(&path, &source, Some(&model)) {
                Ok(program) => program,
                Err(d) => {
                    println!("load error {path} {model}: {}", d.message);
                    load_errors += 1;
                    continue;
                }
            };
            models += 1;
            let current = guarded(&program);
            eligible += current.len();
            inputs += current.iter().filter(|&&id| program.model.role(id).input()).count();
            if !program.has_ops() {
                continue;
            }
            // Planning only. Keep handler markers (so handlers remain excluded), but
            // make does_op false throughout the call graph. Never execute this copy.
            let mut copy = program.clone();
            for action in &mut copy.actions {
                if let Some(op) = &mut action.op {
                    op.ctor = true;
                }
            }
            let relaxed = guarded(&copy);
            assert!(current.is_subset(&relaxed));
            let inventory = negated_guards::plan(&program, &[]).negated_guards.unwrap();
            for &id in relaxed.difference(&current) {
                let name = &program.actions[id.index()].name;
                assert!(program.does_op(id), "{path} {model} {name} has no committing operation");
                assert!(program.model.role(id).input(), "{path} {model} {name} is not an input");
                assert!(
                    inventory.iter().any(|g| g.action == id && g.result == Refusal::Planned),
                    "{path} {model} {name} has no experimental refusal probe"
                );
                println!("{path} {model} {name}");
                excluded.push(format!("{relative} {model} {name}"));
            }
        }
    }
    excluded.sort();
    assert_eq!(
        excluded,
        [
            "examples/effects/keyed_log.spock mem State::bump",
            "examples/effects/keyed_log.spock mem State::write",
            "examples/effects/keyed_log.spock tail State::bump",
            "examples/effects/keyed_log.spock tail State::write",
            "examples/effects/token_ring.spock bag State::pass",
            "examples/effects/token_ring.spock fifo State::pass",
            "examples/effects/token_ring.spock live State::pass",
            "examples/effects/token_ring.spock lossy State::pass",
        ],
        "legacy effect exclusions changed since the #418 baseline"
    );
    assert!(models > 0 && eligible > 0, "empty guard inventory");
    println!("{parse_errors} parse errors, {load_errors} load errors");
    println!(
        "{} files, {models} models, {eligible} eligible ({inputs} inputs), {} excluded",
        paths.lines().count(),
        excluded.len()
    );
}

fn options(workers: usize) -> Options {
    Options { workers, progress: false, ..Options::exact() }
}

#[test]
fn ordinary_replay_can_match_either_behavior_of_an_ambiguous_observation() {
    let source = model("require self.n == 1; self")
        .replace("State { n: 0 }", "any n in 0..=1 { State { n } }");
    let p = common::load(&source, "m");
    for expect in [Expect::Taken, Expect::Refused] {
        let replay = Replay {
            expect: &[expect],
            matches: &|_, id, args| {
                p.actions[id.index()].name == "State::try_it" && args == [Value::Int(2)]
            },
            found: Default::default(),
        };
        let report = spock_engine::replay(&p, &options(1), &replay);
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!(replay.found.into_inner().unwrap(), None, "{expect:?}");
    }
}

#[test]
fn campaign_refusal_after_removal() {
    let p = common::load(MEMBERSHIP, "m");
    let families = [Family::Guards, Family::Writes];
    let (ordinary, legacy) = cover::cover(&p, &options(1), &families);
    let legacy = legacy.unwrap();
    assert!(legacy.negated_guards.is_none());
    let mut first = None;
    for workers in [1, 4] {
        let (report, covered) = negated_guards::cover(&p, &options(workers), &families);
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!(report.distinct, ordinary.distinct);
        let covered = covered.unwrap();
        assert!(covered.failure.is_none(), "{:?}", covered.failure);
        assert_eq!(covered.searches, 2);
        assert_eq!(covered.guards, legacy.guards);
        let goals = covered.negated_guards.unwrap();
        assert_eq!(goals.len(), 2);
        let goal =
            goals.iter().find(|g| p.actions[g.action.index()].name == "State::campaign").unwrap();
        assert_eq!(goal.spans.len(), 1);
        let Refusal::Reached { prefix, probe } = &goal.result else { panic!("{goal:?}") };
        assert_eq!(prefix.len(), 2);
        assert_eq!(p.actions[prefix[1].action.unwrap().index()].name, "State::remove");
        assert_eq!(prefix[1].args, [Value::Int(1)]);
        assert_eq!(probe.args, prefix[1].args);
        assert_eq!(probe.action, Some(goal.action));
        assert_eq!(probe.fields, prefix[1].fields);
        let steps = [&prefix[1], probe];
        let replay = Replay {
            expect: &[Expect::Taken, Expect::Refused],
            matches: &|i, id, args| Some(id) == steps[i].action && args == steps[i].args,
            found: Default::default(),
        };
        let replayed = spock_engine::replay(&p, &options(workers), &replay);
        assert_eq!(replayed.outcome, Outcome::Ok);
        assert_eq!(*replay.found.lock().unwrap(), None);
        assert_eq!(first.get_or_insert_with(|| goals.clone()), &goals);
    }
}

fn model(body: &str) -> String {
    format!(
        "
        struct State {{ n: Int }}
        impl State {{
            action init() -> State {{ State {{ n: 0 }} }}
            action try_it(self, x: Int) -> State {{ {body} }}
            action offer(self) -> State {{ let s = self; s.try_it(2) }}
            action next(self) -> State {{ self.offer() }}
        }}
        model m {{ init = State::init; next = State::next; deadlock = false; }}
    "
    )
}

fn refusal(p: &Program, opts: &Options) -> Refusal {
    let (_, covered) = negated_guards::cover(p, opts, &[]);
    let covered = covered.unwrap();
    assert!(covered.failure.is_none(), "{:?}", covered.failure);
    let mut goals = covered.negated_guards.unwrap();
    assert_eq!(goals.len(), 1);
    goals.remove(0).result
}

#[test]
fn first_false_whole_guard_stops_before_undefined_expressions() {
    let p =
        common::load(&model("require x == 0 && self.n == 1; require 1 / self.n == 0; self"), "m");
    let planned = negated_guards::plan(&p, &[]).negated_guards.unwrap();
    assert_eq!(planned.len(), 1);
    assert_eq!(planned[0].spans.len(), 2);
    assert_eq!(planned[0].result, Refusal::Planned);
    let Refusal::Reached { prefix, probe } = refusal(&p, &options(1)) else {
        panic!("missing refusal")
    };
    assert_eq!(prefix.len(), 1);
    assert_eq!(probe.args, [Value::Int(2)]);
}

#[test]
fn alternative_acceptance_and_empty_choices_are_not_refusals() {
    for body in [
        "any i in {1, 2} { require x == i; self }",
        "any i in 0..0 { require x == i; self }",
        "require x == 2; self",
    ] {
        let p = common::load(&model(body), "m");
        assert_eq!(refusal(&p, &options(1)), Refusal::Missed(Status::Unreachable), "{body}");
    }
}

#[test]
fn only_visible_inputs_have_goals() {
    for role in ["hidden = [State::try_it];", "inputs = [];"] {
        let source = model("require x == 0; self").replace("deadlock = false;", role);
        let p = common::load(&source, "m");
        assert_eq!(negated_guards::plan(&p, &[]).negated_guards, Some(vec![]));
    }
}

#[test]
fn constraints_bound_the_prefix_and_budget_stops_are_incomplete() {
    let source = model("require self.n == 0; State { n: 1 }").replace(
        "action next",
        "
        fn low(self) -> Bool { self.n == 0 }
        fn keep(self, after: State) -> Bool { after.n == self.n }
        action next",
    );
    for rule in ["constraints = [State::low];", "step_constraints = [State::keep];"] {
        let p = common::load(&format!("{source} model limited {{ ..m; {rule} }}"), "limited");
        assert_eq!(refusal(&p, &options(1)), Refusal::Missed(Status::UnreachableWithinConstraints));
    }
    let p = common::load(&source, "m");
    let limited = Options { max_distinct: Some(0), ..options(1) };
    assert!(matches!(refusal(&p, &limited), Refusal::Missed(Status::BudgetExhausted { .. })));
}

#[test]
fn a_guard_after_a_commit_is_only_inventoried() {
    // The front end rejects this order. Exercise the planner on lowered IR alone.
    use spock_ir::Step;
    let mut p = common::load(MEMBERSHIP, "m");
    let campaign = p.actions.iter_mut().find(|a| a.name == "State::campaign").unwrap();
    let Step::If { cond, then, otherwise } = campaign.body.clone() else { panic!("guard") };
    let Step::Bind { local, action, args, then } = *then else { panic!("save") };
    campaign.body =
        Step::Bind { local, action, args, then: Box::new(Step::If { cond, then, otherwise }) };
    let goals = negated_guards::plan(&p, &[]).negated_guards.unwrap();
    let goal =
        goals.iter().find(|g| p.actions[g.action.index()].name == "State::campaign").unwrap();
    assert!(matches!(goal.result, Refusal::Unsupported(_)));
}

#[test]
fn all_choices_must_refuse_the_same_arguments() {
    let p = common::load(&model("any i in {0, 1} { require x == i; self }"), "m");
    assert!(matches!(refusal(&p, &options(1)), Refusal::Reached { .. }));
}

#[test]
fn an_effectful_alternative_must_be_decidable_before_save() {
    let source = MEMBERSHIP
        .replace("require self.member[n] || self.leader == n;", "any i: Node { require i == n;")
        .replace("leader: n, disk }", "leader: n, disk } }")
        .replace("require self.member[n];", "");
    let p = common::load(&source, "m");
    // One choice fails and the other commits a total save for each node.
    assert_eq!(refusal(&p, &options(1)), Refusal::Missed(Status::Unreachable));
    let blocked = source.replace("Disk { last: n }", "require n == 0; Disk { last: n }");
    let p = common::load(&blocked, "m");
    assert_eq!(
        refusal(&p, &options(1)),
        Refusal::Unsupported(negated_guards::Unsupported::EffectInAlternative)
    );
}
