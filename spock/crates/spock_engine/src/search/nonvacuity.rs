//! Experimental finite-state diagnostics for prove (F0017). No result from
//! a partial graph, and no transfer to the engine's unconstrained enabledness.
use super::*;
use serde::Serialize;
use std::sync::OnceLock;

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Analysis {
    Unknown {
        reason: String,
    },
    Complete {
        states: usize,
        fair_states: usize,
        machine_closed: bool,
        blocked_prefix: Option<Vec<State>>,
        triggers: Vec<Occurrence>,
    },
}

#[derive(Debug, Serialize)]
pub struct Occurrence {
    pub property_index: usize,
    pub property: String,
    pub path: String,
    pub initial_only: bool,
    pub instance: Option<usize>,
    pub bindings: Vec<(String, Value)>,
    pub status: Activation,
    pub prefix: Option<Vec<State>>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Activation {
    Witnessed,
    Unreachable,
    Trapped,
    EmptyDomain,
    Unsupported,
}

impl Analysis {
    /// Require a fair extension at every state and a fair hit for each trigger.
    pub fn passes(&self) -> bool {
        matches!(self, Self::Complete { machine_closed: true, triggers, .. }
            if triggers.iter().all(|t| t.status == Activation::Witnessed))
    }
}

/// Exact when complete. Keep the graph result private until workers join:
/// a late error or budget stop invalidates even a finished diagnostic.
pub fn check(program: &Program, workers: usize, max_distinct: u64) -> Analysis {
    let result = OnceLock::new();
    let options = Options { workers, max_distinct: Some(max_distinct), ..Options::exact() };
    let report =
        checked(program, &options, Backend::default(), Mode::Nonvacuity(&result), None, false).0;
    let reason = match report.outcome {
        Outcome::Ok => match result.into_inner() {
            Some(analysis) => return analysis,
            None => "no completed graph".to_owned(),
        },
        Outcome::Error { message, .. } => message,
        other => format!("search stopped before closure: {other:?}"),
    };
    Analysis::Unknown { reason }
}

impl Search<'_, '_> {
    pub(super) fn nonvacuity(&mut self, live: &Live) -> Result<Analysis, Error> {
        let ids: Arc<[StateId]> = self.frontiers.iter().flat_map(|f| f.iter().copied()).collect();
        let Some(&first) = ids.first() else { return Err(Error::new("empty initial frontier")) };
        let initial: Vec<u32> = (0..self.frontiers[0].len() as u32).collect();
        let graph = Arc::new(self.graph(&ids)?);
        let mut check = branch::Check::new(&graph);
        if !live.fairness.is_empty() {
            let seeds = self.fair_cycle_seeds(&live.fairness, &ids, graph.clone(), &initial)?;
            check = check.with_fair_cycles(&seeds);
        }
        let good = |s: usize| check.admits_fair_suffix(s);
        let blocked = (0..ids.len()).find(|&s| !good(s));
        let mut triggers = Vec::new();
        let shared = self.shared;
        for t in &live.triggers {
            let p = &shared.program.model.properties[t.property];
            let row = |status, instance, bindings, prefix| Occurrence {
                property_index: t.property,
                property: p.name.clone(),
                path: t.path.clone(),
                initial_only: t.initial,
                instance,
                bindings,
                status,
                prefix,
            };
            let Some(f) = t.predicate else {
                triggers.push(row(Activation::Unsupported, None, vec![], None));
                continue;
            };
            let mut all = Vec::new();
            let mut args = vec![Word::FALSE; p.locals.len()];
            self.temporal_plan(first, |env| {
                live::combinations(&t.binders, &mut args, env, &mut all)
            })?;
            if all.is_empty() {
                triggers.push(row(Activation::EmptyDomain, None, vec![], None));
            }
            let param = &shared.compiled.params[&f];
            let count = if t.initial { initial.len() } else { ids.len() };
            for (instance, words) in all.into_iter().enumerate() {
                let bindings = t
                    .binders
                    .iter()
                    .map(|(x, _)| {
                        let local = &p.locals[x.index()];
                        (
                            local.name.clone(),
                            decode(shared.program, shared.store, words[x.index()], local.ty),
                        )
                    })
                    .collect();
                let mut trapped = None;
                let mut hit = None;
                for (s, &id) in ids[..count].iter().enumerate() {
                    // SAFETY: the completed BFS owns every id and workers are waiting.
                    let got = unsafe { shared.seen.state(id) };
                    let cur = &as_words(&got)[..shared.compiled.vars];
                    let v = self.walk.value_with(&mut self.heap, param, &words, cur, None)?;
                    if self.heap.as_bool(v) {
                        if good(s) {
                            hit.get_or_insert(s);
                        } else {
                            trapped.get_or_insert(s);
                        }
                    }
                }
                let status = if hit.is_some() {
                    Activation::Witnessed
                } else if trapped.is_some() {
                    Activation::Trapped
                } else {
                    Activation::Unreachable
                };
                let prefix = hit.or(trapped).map(|s| self.graph_prefix(s as u32));
                triggers.push(row(status, Some(instance), bindings, prefix));
            }
        }
        Ok(Analysis::Complete {
            states: ids.len(),
            fair_states: (0..ids.len()).filter(|&s| good(s)).count(),
            machine_closed: blocked.is_none(),
            blocked_prefix: blocked.map(|s| self.graph_prefix(s as u32)),
            triggers,
        })
    }
}
