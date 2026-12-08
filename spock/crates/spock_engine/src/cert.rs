//! Certificates for refinement (F0014): the graph the search found, with what the Lean
//! whole-certificate checker (`formal/Cert`, `CertOracle.check`, `ProgressOracle.lexCheck`)
//! needs to replay it.
//!
//! The search hands over a [`Raw`] certificate: the states, their images under the
//! refinement mapping, the steps, and for each fairness instance of the spec (`Q`, `C`) and
//! of the model (the helpful actions) which states enable it and which steps take it. This
//! module ranks each spec instance's region and writes the file. Nothing here is trusted: the
//! Lean checker recomputes every state's successors and every predicate.

use std::sync::Mutex;

use serde::Serialize;
use spock_ir::Value;

/// What [`crate::certify`] is asked for, and where it leaves the result.
pub struct Request {
    /// The refinement's index in the model's `refinements`.
    pub refinement: usize,
    /// The certificate, or why there is none, once the check passed.
    pub found: Mutex<Option<Result<Certificate, String>>>,
}

impl Request {
    pub fn new(refinement: usize) -> Self {
        Self { refinement, found: Mutex::new(None) }
    }
}

/// One instance of a fairness condition (one combination of its binders), evaluated on the
/// graph.
pub(crate) struct Instance {
    /// The condition's index in its list (the spec's fairness, or the model's).
    pub fairness: usize,
    pub strong: bool,
    pub binders: Vec<Value>,
    /// Per state: `<a>` enabled (at the state's image, for the spec's).
    pub enabled: Vec<bool>,
    /// Per state, per step in [`Raw::succ`] order: the step is an `<a>` step.
    pub taken: Vec<Vec<bool>>,
}

/// The graph, as the search found it, with every predicate evaluated.
pub(crate) struct Raw {
    pub refinement: usize,
    /// Each state, as a struct value.
    pub states: Vec<Value>,
    /// Each state's image under the mapping.
    pub reps: Vec<Value>,
    /// States `0..initial` are the initial states.
    pub initial: usize,
    /// Each state's successors, without itself.
    pub succ: Vec<Vec<u32>>,
    pub spec: Vec<Instance>,
    pub helpers: Vec<Instance>,
}

/// A certificate file (version 1, F0014 §2).
#[derive(Debug, Clone, Serialize)]
pub struct Certificate {
    pub version: u32,
    pub refinement: usize,
    pub nodes: Vec<Node>,
    pub init: Vec<u32>,
    pub edges: Vec<Vec<Edge>>,
    pub fairness: Vec<Fairness>,
    pub helpers: Vec<Helper>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Node {
    pub state: Value,
    pub rep: Value,
}

#[derive(Debug, Clone, Serialize)]
pub struct Edge {
    pub to: u32,
    /// The abstract segment, `[f(x), f(y)]`: always two states, a stutter when they are
    /// equal.
    pub seg: Vec<Value>,
    /// Per spec fairness instance, the position of its step in `seg`.
    pub wit: Vec<u32>,
}

/// A spec fairness instance and its ranking: per node, `[]` outside `Q`, else one level
/// `[rank, helper]` (`helper` indexes `helpers`).
#[derive(Debug, Clone, Serialize)]
pub struct Fairness {
    pub fairness: usize,
    pub binders: Vec<Value>,
    pub strong: bool,
    pub levels: Vec<Vec<(u32, u32)>>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Helper {
    pub fairness: usize,
    pub binders: Vec<Value>,
    pub strong: bool,
}

/// Builds the certificate, or says why there is none.
pub(crate) fn build(raw: Raw) -> Result<Certificate, String> {
    if let Some(i) = raw.spec.iter().find(|i| i.strong) {
        return Err(format!(
            "the spec's fairness condition {} is strong; certificates cover weak fairness only \
             (F0014 rev 1)",
            i.fairness + 1
        ));
    }
    let mut fairness = Vec::new();
    for inst in &raw.spec {
        let levels = rank(&raw, inst)?;
        fairness.push(Fairness {
            fairness: inst.fairness,
            binders: inst.binders.clone(),
            strong: inst.strong,
            levels,
        });
    }
    let nodes = raw
        .states
        .iter()
        .zip(&raw.reps)
        .map(|(s, r)| Node { state: s.clone(), rep: r.clone() })
        .collect();
    let edges = raw
        .succ
        .iter()
        .enumerate()
        .map(|(n, succ)| {
            succ.iter()
                .map(|&t| Edge {
                    to: t,
                    seg: vec![raw.reps[n].clone(), raw.reps[t as usize].clone()],
                    wit: vec![0; raw.spec.len()],
                })
                .collect()
        })
        .collect();
    let helpers = raw
        .helpers
        .iter()
        .map(|h| Helper { fairness: h.fairness, binders: h.binders.clone(), strong: h.strong })
        .collect();
    Ok(Certificate {
        version: 1,
        refinement: raw.refinement,
        nodes,
        init: (0..raw.initial as u32).collect(),
        edges,
        fairness,
        helpers,
    })
}

/// The ranking of spec instance `inst` for `ProgressOracle.lexCheck` with `strong = false`
/// and one level per node (F0014 §2): layers of the attractor of the `C` steps inside the
/// `Q` region, each with one helpful action.
///
/// Layer `r` is the largest set `X` of unranked `Q` nodes, for some helper `k`, such that at
/// each node of `X` helper `k` is enabled, and every step from `X` to a `Q` node that is not a
/// `C` step lands in `X` or a lower layer, and lands in a lower layer when it is a `k` step.
/// `<k>` steps are never self-loops (the graph has none), so the node rule's stutter clause
/// holds.
fn rank(raw: &Raw, inst: &Instance) -> Result<Vec<Vec<(u32, u32)>>, String> {
    let n = raw.states.len();
    let q = &inst.enabled;
    let c = &inst.taken;
    const UNRANKED: u32 = u32::MAX;
    let mut layer = vec![UNRANKED; n];
    let mut help = vec![0u32; n];
    let mut next = 0u32;
    loop {
        let open: Vec<usize> = (0..n).filter(|&s| q[s] && layer[s] == UNRANKED).collect();
        if open.is_empty() {
            break;
        }
        let mut grew = false;
        for (k, h) in raw.helpers.iter().enumerate() {
            // The greatest fixed point: start from every open node where `k` is enabled, and
            // drop nodes with a step the rule forbids until none is left to drop.
            let mut inx = vec![false; n];
            for &s in &open {
                inx[s] = h.enabled[s];
            }
            loop {
                let mut changed = false;
                for &s in &open {
                    if !inx[s] {
                        continue;
                    }
                    let bad = raw.succ[s].iter().enumerate().any(|(e, &t)| {
                        let t = t as usize;
                        if !q[t] || c[s][e] || layer[t] != UNRANKED {
                            return false;
                        }
                        // To an unranked `Q` node: only into `X`, and never by a `k` step.
                        !inx[t] || h.taken[s][e]
                    });
                    if bad {
                        inx[s] = false;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            let members: Vec<usize> = open.iter().copied().filter(|&s| inx[s]).collect();
            if !members.is_empty() {
                for s in members {
                    layer[s] = next;
                    help[s] = k as u32;
                }
                next += 1;
                grew = true;
                break;
            }
        }
        if !grew {
            let s = open[0];
            return Err(format!(
                "no ranking for the spec's fairness condition {} at state {s}: no fair helpful \
                 action leads out of the region where it is enabled. The check passed, so the \
                 engine and the ranking disagree, or a strongly fair helper is needed (F0014 \
                 rev 1 ranks with weak helpers only)",
                inst.fairness + 1
            ));
        }
    }
    Ok((0..n)
        .map(|s| if q[s] { vec![(layer[s], help[s])] } else { Vec::new() })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inst(enabled: Vec<bool>, taken: Vec<Vec<bool>>) -> Instance {
        Instance { fairness: 0, strong: false, binders: Vec::new(), enabled, taken }
    }

    /// Two-phase counter, 0 -> 1 -> 2 -> 0, where the step out of 2 is the `C` step and one
    /// helper takes every step: ranks fall towards 2.
    #[test]
    fn ranks_fall_towards_the_c_step() {
        let raw = Raw {
            refinement: 0,
            states: vec![Value::Int(0), Value::Int(1), Value::Int(2)],
            reps: vec![Value::Int(0), Value::Int(0), Value::Int(0)],
            initial: 1,
            succ: vec![vec![1], vec![2], vec![0]],
            spec: Vec::new(),
            helpers: vec![inst(vec![true; 3], vec![vec![true]; 3])],
        };
        let spec = inst(vec![true; 3], vec![vec![false], vec![false], vec![true]]);
        let levels = rank(&raw, &spec).unwrap();
        assert_eq!(levels, vec![vec![(2, 0)], vec![(1, 0)], vec![(0, 0)]]);
    }

    /// A cycle with no `C` step and a helper always enabled: no ranking.
    #[test]
    fn a_fair_cycle_without_c_has_no_ranking() {
        let raw = Raw {
            refinement: 0,
            states: vec![Value::Int(0), Value::Int(1)],
            reps: vec![Value::Int(0), Value::Int(0)],
            initial: 1,
            succ: vec![vec![1], vec![0]],
            spec: Vec::new(),
            helpers: vec![inst(vec![true; 2], vec![vec![true]; 2])],
        };
        let spec = inst(vec![true; 2], vec![vec![false], vec![false]]);
        assert!(rank(&raw, &spec).is_err());
    }
}
