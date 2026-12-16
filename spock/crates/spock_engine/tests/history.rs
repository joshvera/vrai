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
