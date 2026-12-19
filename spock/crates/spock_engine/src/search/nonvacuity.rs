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

/// Coverage concerns the antecedents alone. The occurrence rows explain
/// which witnesses are missing, including per-binding and mixed outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Coverage {
    NoApplicableTrigger,
    Witnessed,
    MissingWitness,
    Unsupported,
    Inconclusive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Policy {
    Passed,
    Failed,
    Inconclusive,
}

impl Analysis {
    pub fn coverage(&self) -> Coverage {
        let Self::Complete { triggers, .. } = self else { return Coverage::Inconclusive };
        if triggers.is_empty() {
            return Coverage::NoApplicableTrigger;
        }
        let mut result = Coverage::Witnessed;
        for trigger in triggers {
            match trigger.status {
                Activation::Witnessed => {}
                Activation::Unsupported => result = Coverage::Unsupported,
                Activation::Unreachable | Activation::Trapped | Activation::EmptyDomain => {
                    return Coverage::MissingWitness;
                }
            }
        }
        result
    }

    /// A definite failure of either obligation takes precedence over an
    /// unsupported context. Only positive evidence can establish success.
    pub fn policy(&self) -> Policy {
        if matches!(self, Self::Complete { machine_closed: false, .. }) {
            return Policy::Failed;
        }
        match self.coverage() {
            Coverage::Witnessed => Policy::Passed,
            Coverage::MissingWitness => Policy::Failed,
            Coverage::NoApplicableTrigger | Coverage::Unsupported | Coverage::Inconclusive => {
                Policy::Inconclusive
            }
        }
    }

    pub fn passes(&self) -> bool {
        self.policy() == Policy::Passed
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

/// A dependent domain can be empty for just one outer assignment. Keep
/// that prefix even if other assignments have full tuples.
fn instances(
    binders: &[(spock_ir::LocalId, spock_ir::FnId)],
    words: &mut [Word],
    bound: usize,
    env: &mut live::Env,
    rows: &mut Vec<(usize, Vec<Word>)>,
) -> Result<(), Error> {
    if let Some(&(local, domain)) = binders.get(bound) {
        let values = live::domain(env, domain, words)?;
        if !values.is_empty() {
            for value in values {
                words[local.index()] = value;
                instances(binders, words, bound + 1, env, rows)?;
            }
            return Ok(());
        }
    }
    rows.push((bound, words.to_vec()));
    Ok(())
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
            self.temporal_plan(first, |env| instances(&t.binders, &mut args, 0, env, &mut all))?;
            let param = &shared.compiled.params[&f];
            let count = if t.initial { initial.len() } else { ids.len() };
            for (instance, (bound, words)) in all.into_iter().enumerate() {
                let bindings = t
                    .binders
                    .iter()
                    .take(bound)
                    .map(|(x, _)| {
                        let local = &p.locals[x.index()];
                        (
                            local.name.clone(),
                            decode(shared.program, shared.store, words[x.index()], local.ty),
                        )
                    })
                    .collect();
                if bound < t.binders.len() {
                    triggers.push(row(Activation::EmptyDomain, None, bindings, None));
                    continue;
                }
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
