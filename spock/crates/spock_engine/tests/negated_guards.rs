//! Baseline for experimental whole-action refusal goals (#418).
mod common;

use std::collections::HashSet;

use spock_engine::cover::{self, Family};
use spock_engine::{Options, Outcome};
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
    let mut excluded = 0;
    let paths = std::env::var("SPOCK_CORPUS").unwrap();
    for path in paths.lines() {
        let path = format!("{}/../../{path}", env!("CARGO_MANIFEST_DIR"));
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
            for &id in relaxed.difference(&current) {
                let name = &program.actions[id.index()].name;
                assert!(program.does_op(id), "{path} {model} {name} has no committing operation");
                assert!(program.model.role(id).input(), "{path} {model} {name} is not an input");
                println!("{path} {model} {name}");
                excluded += 1;
            }
        }
    }
    assert!(models > 0 && eligible > 0, "empty guard inventory");
    println!("{parse_errors} parse errors, {load_errors} load errors");
    println!(
        "{} files, {models} models, {eligible} eligible ({inputs} inputs), {excluded} excluded",
        paths.lines().count()
    );
}
