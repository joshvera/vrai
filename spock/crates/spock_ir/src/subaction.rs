//! The syntactic sub-action rule (F0017 §7, VC 5): a sufficient condition, read off the IR,
//! for every step of a fairness condition's action to be a step of the model's `next`. With
//! it the fairness is machine closed (`Pipeline.subActionC_of_steps`), under constraints or
//! not.
//!
//! * **Rule A.** `next` reaches a tail call of the action through `Any`, `OneOf` over a whole
//!   type or a closed set, and inlined tail calls, and nothing else: no `If` (so no
//!   `require`), `Let`, `Match`, non-tail `Bind` or state-dependent `OneOf` on the path. The
//!   call's arguments cover the condition's: `self` for `self`, a binder of the path, used
//!   once, for an argument (a type binder covers any argument, a set binder a fairness binder
//!   over the same closed set), and an equal closed expression otherwise.
//! * **Rule B.** Every leaf of the action that yields is a tail call that passes A or B.
//!   Guards, lets and choices on the action's side only restrict it.
//!
//! The rule is not exact: an action it rejects may still be a sub-action, and `spock prove`
//! then puts the obligation to the solver.

use std::collections::HashMap;

use serde_json::Value as Json;

use crate::{ActionId, Domain, Expr, ExprKind, Fairness, LocalId, Program, Step, Ty};

/// Why a fairness condition's action is a sub-action of `next`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubActionRule {
    /// The action is `next`.
    Next,
    A,
    B,
}

impl SubActionRule {
    /// How a report names it.
    pub fn label(self) -> &'static str {
        match self {
            SubActionRule::Next => "next itself",
            SubActionRule::A => "rule A",
            SubActionRule::B => "rule B",
        }
    }
}

/// How deep inlined tail calls and rule B's recursion go.
const INLINE_DEPTH: u32 = 12;
const RULE_B_DEPTH: u32 = 6;
const WRAPPER_DEPTH: u32 = 8;

/// What a domain ranges over, when no state and no local decides it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Closed {
    Type(Ty),
    /// A closed set expression, without its spans.
    Set(String),
}

/// What is known of an argument.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Sym {
    /// The state the step is taken from.
    State,
    /// A binder on the path in `next`, by number.
    Path(u32, Closed),
    /// A binder of the fairness condition or of the action's own choices.
    Own(u32, Option<Closed>),
    /// A closed expression, without its spans.
    Closed(String),
    Opaque,
}

type Env = HashMap<LocalId, Sym>;

/// A tail call `next` reaches: the action, its arguments, and whether anything on the path
/// restricts it.
struct Site {
    action: ActionId,
    args: Vec<Sym>,
    guarded: bool,
}

/// The rule by which every step of `fairness`'s action is a step of `program`'s `next`, if one
/// applies.
pub fn sub_action(program: &Program, fairness: &Fairness) -> Option<SubActionRule> {
    let mut rule = Rule { program, sites: Vec::new(), binders: 0 };
    let (action, args) = rule.instance(fairness);
    if action == program.model.next && args == [Sym::State] {
        return Some(SubActionRule::Next);
    }
    let env = Env::from([(LocalId(0), Sym::State)]);
    rule.walk(&program.actions[program.model.next.index()].body, &env, false, 0);
    rule.passes(action, &args, 0)
}

struct Rule<'p> {
    program: &'p Program,
    sites: Vec<Site>,
    binders: u32,
}

impl Rule<'_> {
    fn fresh(&mut self) -> u32 {
        self.binders += 1;
        self.binders
    }

    /// The condition's action and arguments, through wrapper actions: a closure
    /// `|s| s.step(p)` is an action whose body is one tail call.
    fn instance(&mut self, f: &Fairness) -> (ActionId, Vec<Sym>) {
        let mut env = Env::new();
        for (local, domain) in &f.binders {
            let n = self.fresh();
            env.insert(*local, Sym::Own(n, closed_domain(domain)));
        }
        let mut action = f.action;
        let mut args: Vec<Sym> =
            std::iter::once(Sym::State).chain(f.args.iter().map(|e| sym(e, &env))).collect();
        for _ in 0..WRAPPER_DEPTH {
            let Some((callee, call)) = tail_call(&self.program.actions[action.index()].body) else {
                break;
            };
            let env = params(&args);
            args = call.iter().map(|e| sym(e, &env)).collect();
            action = callee;
        }
        (action, args)
    }

    /// Records the tail calls `step`, on a path in `next`, reaches.
    fn walk(&mut self, step: &Step, env: &Env, guarded: bool, depth: u32) {
        if depth > INLINE_DEPTH {
            return;
        }
        if let Some((action, call)) = tail_call(step) {
            let args: Vec<Sym> = call.iter().map(|e| sym(e, env)).collect();
            let inline = args.iter().all(|s| *s != Sym::Opaque);
            self.sites.push(Site { action, args: args.clone(), guarded });
            if inline {
                let body = &self.program.actions[action.index()].body;
                self.walk(body, &params(&args), guarded, depth + 1);
            }
            return;
        }
        match step {
            Step::Any(arms) => arms.iter().for_each(|arm| self.walk(arm, env, guarded, depth)),
            Step::OneOf { local, domain, then } => {
                let mut env = env.clone();
                let closed = closed_domain(domain);
                let guarded = guarded || closed.is_none();
                let bound = match closed {
                    Some(closed) => Sym::Path(self.fresh(), closed),
                    None => Sym::Opaque,
                };
                env.insert(*local, bound);
                self.walk(then, &env, guarded, depth);
            }
            Step::If { then, otherwise, .. } => {
                self.walk(then, env, true, depth);
                self.walk(otherwise, env, true, depth);
            }
            Step::Let { then, .. } | Step::Bind { then, .. } => self.walk(then, env, true, depth),
            Step::Match { arms, .. } => {
                arms.iter().for_each(|(_, arm)| self.walk(arm, env, true, depth));
            }
            Step::Yield(_) | Step::Stop | Step::Random { .. } => {}
        }
    }

    /// Rule B, the action's side: the tail calls at `step`'s yielding leaves, or none if a leaf
    /// yields otherwise.
    fn leaves(
        &mut self,
        step: &Step,
        env: &Env,
        out: &mut Vec<(ActionId, Vec<Sym>)>,
        depth: u32,
    ) -> bool {
        if depth > INLINE_DEPTH {
            return false;
        }
        if let Some((action, call)) = tail_call(step) {
            out.push((action, call.iter().map(|e| sym(e, env)).collect()));
            return true;
        }
        match step {
            Step::Stop => true,
            Step::Any(arms) => arms.iter().all(|arm| self.leaves(arm, env, out, depth + 1)),
            Step::OneOf { local, domain, then } => {
                let mut env = env.clone();
                let bound = match closed_domain(domain) {
                    Some(closed) => Sym::Own(self.fresh(), Some(closed)),
                    None => Sym::Opaque,
                };
                env.insert(*local, bound);
                self.leaves(then, &env, out, depth + 1)
            }
            Step::If { then, otherwise, .. } => {
                self.leaves(then, env, out, depth + 1)
                    && self.leaves(otherwise, env, out, depth + 1)
            }
            Step::Let { then, .. } => self.leaves(then, env, out, depth + 1),
            Step::Match { arms, .. } => {
                arms.iter().all(|(_, arm)| self.leaves(arm, env, out, depth + 1))
            }
            Step::Yield(_) | Step::Bind { .. } | Step::Random { .. } => false,
        }
    }

    fn passes(&mut self, action: ActionId, args: &[Sym], depth: u32) -> Option<SubActionRule> {
        let direct =
            self.sites.iter().any(|s| s.action == action && !s.guarded && covers(&s.args, args));
        if direct {
            return Some(SubActionRule::A);
        }
        if depth > RULE_B_DEPTH {
            return None;
        }
        let mut out = Vec::new();
        let body = &self.program.actions[action.index()].body;
        if !self.leaves(body, &params(args), &mut out, 0) || out.is_empty() {
            return None;
        }
        out.iter()
            .all(|(callee, call)| self.passes(*callee, call, depth + 1).is_some())
            .then_some(SubActionRule::B)
    }
}

/// The callee's parameters, bound to a call's arguments.
fn params(args: &[Sym]) -> Env {
    args.iter().enumerate().map(|(i, s)| (LocalId(i as u32), s.clone())).collect()
}

/// `(action, args)` when the step is `Bind { then: Yield(local) }`, the IR of a tail call.
fn tail_call(step: &Step) -> Option<(ActionId, &[Expr])> {
    let Step::Bind { local, action, args, then } = step else { return None };
    match &**then {
        Step::Yield(Expr { kind: ExprKind::Local(yielded), .. }) if yielded == local => {
            Some((*action, args))
        }
        _ => None,
    }
}

/// Whether a call in `next` with arguments `site` takes every step the condition's action
/// takes with `helper`.
fn covers(site: &[Sym], helper: &[Sym]) -> bool {
    let mut used = Vec::new();
    site.len() == helper.len()
        && site.iter().zip(helper).all(|(s, h)| match s {
            Sym::State => *h == Sym::State,
            Sym::Path(n, domain) => {
                if used.contains(n) {
                    return false;
                }
                used.push(*n);
                match domain {
                    Closed::Type(_) => true,
                    Closed::Set(_) => matches!(h, Sym::Own(_, Some(own)) if own == domain),
                }
            }
            Sym::Closed(_) => h == s,
            Sym::Own(..) | Sym::Opaque => false,
        })
}

fn sym(e: &Expr, env: &Env) -> Sym {
    match &e.kind {
        ExprKind::Local(local) => env.get(local).cloned().unwrap_or(Sym::Opaque),
        _ => closed(e).map_or(Sym::Opaque, Sym::Closed),
    }
}

fn closed_domain(domain: &Domain) -> Option<Closed> {
    match domain {
        Domain::Type(ty) => Some(Closed::Type(*ty)),
        Domain::Set(set) => closed(set).map(Closed::Set),
        Domain::Seq(_) => None,
    }
}

/// The expression without its spans, if it reads no local: two closed expressions with one
/// text are one value in every state.
fn closed(e: &Expr) -> Option<String> {
    let mut reads_local = false;
    e.visit(&mut |x| reads_local |= matches!(x.kind, ExprKind::Local(_)));
    if reads_local {
        return None;
    }
    let mut json = serde_json::to_value(&e.kind).ok()?;
    strip_spans(&mut json);
    Some(json.to_string())
}

fn strip_spans(json: &mut Json) {
    match json {
        Json::Object(fields) => {
            fields.remove("span");
            fields.values_mut().for_each(strip_spans);
        }
        Json::Array(items) => items.iter_mut().for_each(strip_spans),
        _ => {}
    }
}
