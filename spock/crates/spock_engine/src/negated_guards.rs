//! Experimental whole-action refusal coverage (#418). Only the explicit
//! entry points here add these goals to the shared breadth-first search.
use std::collections::HashMap;

use spock_ir::{
    Action, ActionId, BinOp, Builtin, Expr, ExprKind, LocalId, Program, Span, Step, Type, UnOp,
};

use crate::cover::Family;
use crate::report::{Coverage, Options, Report, State, Status};
use crate::requires;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NegatedGuardGoal {
    pub action: ActionId,
    /// Whole requirements, in source order, without splitting conjunctions.
    pub spans: Vec<Span>,
    pub result: Refusal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    Planned,
    /// Prefix includes the initial state. The probe is never a model step.
    Reached {
        prefix: Vec<State>,
        probe: State,
    },
    Missed(Status),
    Undefined,
    Unsupported(Unsupported),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unsupported {
    EffectBeforeGuard,
    EffectInCaller,
    EffectInAlternative,
}

/// Include experimental refusal goals alongside the requested legacy families.
pub fn plan(program: &Program, families: &[Family]) -> crate::cover::Covered {
    crate::cover::plan_selected(program, families, true)
}

/// Search for experimental refusals. An empty family list requests only refusals.
pub fn cover(
    program: &Program,
    options: &Options,
    families: &[Family],
) -> (Report, Option<crate::cover::Covered>) {
    crate::cover::cover_selected(program, options, families, true)
}

/// The original transition and a separate observation of offered refusals.
pub struct ReplayProbes {
    program: Program,
    observation: ActionId,
}

impl ReplayProbes {
    /// Match the final refused input against the selected probe entry and
    /// arguments in every state admitted by the prefix.
    pub fn replay(&self, options: &Options, replay: &crate::walk::Replay<'_>) -> Report {
        crate::search::refusal_replay(&self.program, options, replay, self.observation)
    }
}

/// Rebuild only supported whole-action refusal probes in their original
/// caller domains. A missing or unsupported goal cannot validate an old case.
pub fn replay_probes(program: &Program) -> (ReplayProbes, Vec<crate::cover::RefusalProbe>) {
    let mut out = program.clone();
    let (goals, body) = project(program, &mut out);
    let mut observation = program.actions[program.model.next.index()].clone();
    observation.body = body.unwrap_or(Step::Stop);
    let observation = push(&mut out, observation, "@refusals");
    let probes = goals
        .into_iter()
        .filter_map(|g| {
            Some(crate::cover::RefusalProbe {
                action: g.action,
                spans: g.spans,
                entry: g.entry.ok()?,
            })
        })
        .collect();
    (ReplayProbes { program: out, observation }, probes)
}

pub(super) struct Goal {
    action: ActionId,
    spans: Vec<Span>,
    entry: Result<ActionId, Unsupported>,
}

pub(super) fn augment(original: &Program, out: &mut Program) -> Vec<Goal> {
    // Coverage searches real steps and refusal stutters together. Replay
    // must never enumerate one in place of the other.
    let (goals, body) = project(original, out);
    if let Some(body) = body {
        let ordinary = &mut out.actions[original.model.next.index()].body;
        *ordinary = Step::Any(vec![std::mem::replace(ordinary, Step::Stop), body]);
    }
    goals
}

fn project(original: &Program, out: &mut Program) -> (Vec<Goal>, Option<Step>) {
    let mut goals = Vec::new();
    let mut entries = Vec::new();
    for action in requires::refusal_inputs(original) {
        let mut spans = Vec::new();
        requires::requires(&original.actions[action.index()].body, &mut spans);
        if spans.is_empty() {
            continue;
        }
        let entry = add_goal(original, out, action);
        if let Ok(id) = entry {
            entries.push((action, id));
        }
        goals.push(Goal { action, spans, entry });
    }
    let (bound, body) = requires::project_refusals(original, out, &entries);
    for goal in &mut goals {
        if goal.entry.is_ok() && !bound.contains(&goal.action) {
            goal.entry = Err(Unsupported::EffectInCaller);
        }
    }
    (goals, body)
}

fn effect(p: &Program, step: &Step) -> bool {
    matches!(step, Step::Bind { action, .. } if p.commits(*action) || p.does_op(*action))
}

fn guard(step: &Step) -> bool {
    matches!(step, Step::If { otherwise, .. } if matches!(**otherwise, Step::Stop))
}

/// Only a failed require can yield. Cut off the entire successful suffix,
/// including its arguments, before evaluating any operation (F0014).
fn failures(
    p: &Program,
    step: &mut Step,
    receiver: &Expr,
    choice: bool,
    branching: &mut bool,
) -> Result<(), Unsupported> {
    if effect(p, step) {
        if step.nodes().any(guard) {
            return Err(Unsupported::EffectBeforeGuard);
        }
        *step = Step::Stop;
    } else if let Step::If { then, otherwise, .. } = step
        && matches!(**otherwise, Step::Stop)
    {
        *branching |= choice;
        failures(p, then, receiver, choice, branching)?;
        **otherwise = Step::Yield(receiver.clone());
    } else if matches!(step, Step::Yield(_) | Step::Random { .. }) {
        *step = Step::Stop;
    } else {
        let choice =
            choice || matches!(step, Step::Any(_) | Step::OneOf { .. } | Step::Bind { .. });
        let mut result = Ok(());
        requires::each_child_mut(step, &mut |s| {
            if result.is_ok() {
                result = failures(p, s, receiver, choice, branching);
            }
        });
        return result;
    }
    Ok(())
}

/// Enabledness for alternatives must itself be effect-free. A total suffix
/// guarantees acceptance at the boundary. A potentially stopping operation
/// (e.g. receive from an empty queue) cannot be decided by its guard alone.
fn acceptance(p: &Program, step: &mut Step, receiver: &Expr) -> bool {
    if effect(p, step) {
        if !p.step_is_total(step) {
            return false;
        }
        *step = Step::Yield(receiver.clone());
        return true;
    }
    let mut safe = true;
    requires::each_child_mut(step, &mut |s| safe &= acceptance(p, s, receiver));
    safe
}

fn push(out: &mut Program, mut action: Action, suffix: &str) -> ActionId {
    let id = ActionId(out.actions.len() as u32);
    action.name.push_str(suffix);
    out.actions.push(action);
    id
}

fn add_goal(p: &Program, out: &mut Program, id: ActionId) -> Result<ActionId, Unsupported> {
    let original = &p.actions[id.index()];
    let params = &original.locals[..original.params as usize];
    let args: Vec<_> = params
        .iter()
        .enumerate()
        .map(|(i, l)| Expr { kind: ExprKind::Local(LocalId(i as u32)), ty: l.ty, span: l.span })
        .collect();
    let receiver = &args[0];
    let mut failure = original.clone();
    let mut branching = false;
    failures(p, &mut failure.body, receiver, false, &mut branching)?;
    let alternative = if branching && p.does_op(id) {
        let mut accepts = original.clone();
        if !acceptance(p, &mut accepts.body, receiver) {
            return Err(Unsupported::EffectInAlternative);
        }
        Some(push(out, accepts, "#accepts"))
    } else {
        branching.then_some(id)
    };

    let failed = push(out, failure, "#refuses");
    let ty = out.intern(Type::Bool);
    let span = original.span;
    let expr = |kind| Expr { kind, ty, span };
    let enabled = |a| expr(ExprKind::Enabled(a, args.clone()));
    let mut cond = enabled(failed);
    if let Some(accepts) = alternative {
        let disabled = expr(ExprKind::Unary(UnOp::Not, Box::new(enabled(accepts))));
        cond = expr(ExprKind::Binary(BinOp::And, Box::new(cond), Box::new(disabled)));
    }
    let goal = Action {
        name: original.name.clone(),
        params: original.params,
        locals: params.to_vec(),
        body: Step::If {
            cond: expr(ExprKind::Builtin(Builtin::Defined, vec![cond])),
            then: Box::new(Step::Yield(receiver.clone())),
            otherwise: Box::new(Step::Stop),
        },
        span,
        op: None,
    };
    Ok(push(out, goal, "@refused"))
}

pub(super) fn finish(
    goals: &[Goal],
    reached: &mut HashMap<ActionId, Vec<State>>,
    found: &Coverage,
    planned: bool,
) -> Vec<NegatedGuardGoal> {
    goals
        .iter()
        .map(|g| {
            let result = match g.entry {
                Err(reason) => Refusal::Unsupported(reason),
                Ok(_) if planned => Refusal::Planned,
                Ok(id) => {
                    let mut prefix = reached.remove(&id).unwrap_or_default();
                    if let Some(mut probe) = prefix.pop() {
                        probe.action = Some(g.action);
                        Refusal::Reached { prefix, probe }
                    } else if found.undefined.contains(&id) {
                        Refusal::Undefined
                    } else {
                        Refusal::Missed(Status::of(
                            false,
                            found.complete,
                            found.constrained,
                            found.depth,
                        ))
                    }
                }
            };
            NegatedGuardGoal { action: g.action, spans: g.spans.clone(), result }
        })
        .collect()
}
