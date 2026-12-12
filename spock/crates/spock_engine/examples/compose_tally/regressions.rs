use crate::run;
use std::process::ExitCode;

fn mismatch(name: &str, expected: &str, prefix: &str) {
    let (status, report) = run(name).unwrap();
    assert!(report.contains(expected), "expected {expected:?}, got {report}");
    assert_eq!(status, ExitCode::FAILURE);
    assert!(report.lines().any(|line| line == prefix), "{report}");
    assert!(report.contains("system check=Ok") && report.contains("server check=Ok"), "{report}");
}

#[test]
fn stale_delivery_still_needs_the_exact_submission() {
    mismatch(
        "stale",
        "missing submit(A,1)",
        "prefix[6] increment(A) send(A) increment(A) send(A) deliver(A,2) deliver(A,1)",
    );
}

#[test]
fn drop_cannot_change_the_image() {
    mismatch("drop", "silent drop(A,1) changed image", "prefix[3] increment(A) send(A) drop(A,1)");
}

#[test]
fn every_start_needs_a_server_start() {
    mismatch("start", "unmatched start", "prefix[0] reset");
}

#[test]
fn a_matching_outcome_does_not_excuse_the_second() {
    mismatch(
        "successor",
        "silent drop(A,1) changed image",
        "prefix[3] increment(A) send(A) drop(A,1)",
    );
}

#[test]
fn original_closes_both_graphs_and_checks_the_map() {
    let (status, report) = run("original").unwrap();
    assert_eq!(status, ExitCode::SUCCESS, "{report}");
    assert!(
        report.contains("system check=Ok starts=1 states=5439 edges=37300 self-loops=7840"),
        "{report}"
    );
    assert!(
        report.contains("server check=Ok starts=1 states=16 edges=128 self-loops=80"),
        "{report}"
    );
    assert!(report.contains("bounded only"), "{report}");
}

#[test]
fn errors_and_incomplete_checks_never_give_a_comparison_verdict() {
    for (case, reason) in [
        ("empty", "no initial state"),
        ("observation", "projection error"),
        ("overflow", "integer overflow"),
        ("limit", "incomplete: state limit 1"),
        ("constrained", "unsupported server configuration"),
        ("fair", "unsupported system configuration"),
        ("fifo", "unsupported fixture"),
    ] {
        let error = run(case).unwrap_err();
        assert!(error.contains(reason), "{case}: expected {reason}, got {error}");
    }
}

#[test]
fn stale_and_duplicate_submissions_reach_the_same_node_with_different_labels() {
    use crate::{
        fixtures, graph,
        tally::{self, Event::Submit},
    };
    for (name, stale) in [("original", true), ("stale", false)] {
        let case = fixtures::fixture(name).unwrap();
        let server = tally::load("server", &case.server).unwrap();
        let g = graph::collect(&server, case.limit).unwrap();
        let reset = &g.nodes[0];
        assert!(reset.edges.contains(&(Submit(0, 0), 0)));
        let &(_, two) = reset.edges.iter().find(|(e, _)| *e == Submit(0, 2)).unwrap();
        let node = &g.nodes[two];
        assert_eq!(node.state.counts, [2, 0]);
        assert_eq!(node.state.delivered, [2, 0]);
        assert_eq!(node.state.total, 2);
        assert!(node.edges.contains(&(Submit(0, 2), two)));
        assert_eq!(node.edges.contains(&(Submit(0, 1), two)), stale);
    }
}
