//! #562 R1(a): the drive takes `campaign_removed` from a state where n1 removed itself, and
//! the unchanged model accepts the repair's behavior there. On a build with the repair
//! (`raftrs_fixed`, set by `build.rs`), the whole schedule conforms in a drive session. The R2 control's adapter is not
//! this adapter, so these tests do not run on it.
#![cfg(not(feature = "control-double-tick"))]

use raftrs_replay::{MODEL, RaftRsAdapter, SPEC, Schedule};
#[cfg(not(raftrs_fixed))]
use spock_trace::drive::Failure;
use spock_trace::drive::{Drive, Input};

/// A walk of `wide_removed` that leaves n1 no member, then n1's campaign (the fixture's
/// `source`).
fn schedule() -> Vec<Input> {
    let text = std::fs::read_to_string("fixtures/removed_campaign.schedule.json").unwrap();
    let inputs = Schedule::from_json(&text).unwrap().inputs().unwrap();
    assert_eq!(inputs.last().unwrap().action, "State::campaign_removed");
    inputs
}

#[test]
fn the_walk_to_a_removed_node_conforms() {
    let mut inputs = schedule();
    inputs.pop();
    let report = Drive::new(SPEC, Some(MODEL))
        .steps(inputs.len() as u32)
        .experimental_run_recorded(6, &inputs, || RaftRsAdapter::start(&inputs))
        .unwrap_or_else(|f| panic!("{f}"));
    assert_eq!(report.steps, inputs.len() as u64);
}

#[cfg(raftrs_fixed)]
#[test]
fn on_the_repaired_build_the_removed_node_campaigning_conforms() {
    let inputs = schedule();
    let report = Drive::new(SPEC, Some(MODEL))
        .steps(inputs.len() as u32)
        .experimental_run_recorded(6, &inputs, || RaftRsAdapter::start(&inputs))
        .unwrap_or_else(|f| panic!("the repaired hup still campaigns: {f}"));
    assert_eq!(report.steps, inputs.len() as u64);
}

#[cfg(not(raftrs_fixed))]
#[test]
fn a_removed_node_campaigning_diverges_and_the_model_accepts_ignoring_it() {
    let inputs = schedule();
    let failed = Drive::new(SPEC, Some(MODEL))
        .steps(inputs.len() as u32)
        .experimental_run_recorded(6, &inputs, || RaftRsAdapter::start(&inputs))
        .expect_err("raft-rs's hup has no promotable check");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
    assert_eq!(failed.step as usize, inputs.len());
    assert_eq!(failed.inputs, inputs);

    // The repair's behavior: the same line with nothing changed (etcd's hup ignores a node
    // that is not promotable). The unchanged model must accept it, or no repair could pass.
    let lines: Vec<&str> = failed.trace.lines().collect();
    let (before, last) = (lines[lines.len() - 2], lines[lines.len() - 1]);
    let mut ignored: serde_json::Value = serde_json::from_str(last).unwrap();
    assert_eq!(ignored["action"], "State::campaign_removed");
    let before: serde_json::Value = serde_json::from_str(before).unwrap();
    ignored["state"] = before["state"].clone();
    let mut repaired = lines[..lines.len() - 1].join("\n");
    repaired.push('\n');
    repaired.push_str(&ignored.to_string());
    let matched = spock_trace::check_str(SPEC, Some(MODEL), &repaired)
        .unwrap_or_else(|r| panic!("the model rejects an ignored campaign: {r}"));
    assert_eq!(matched.lines, lines.len());
}
