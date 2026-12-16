//! Coverage of an action's guards (RFD0016): for each `require` of each action `next` binds, a
//! shortest behavior to a state and arguments where that require alone keeps the action
//! disabled, which is unique-cause MC/DC with the action's own witness as the partner.
//!
//! It is a transform of the program, so the search is `--cover actions`' own. For an action
//! `a` and its `k`th require, `a#k` is `a` with that require negated and every yield made
//! `self`: whether `a` would have a successor were the require true is the question, not what
//! it would be. The goal action `a@k` takes `a`'s parameters and yields `self`, a stutter,
//! when `enabled(a#k(args))` and not `enabled(a(args))`.
//!
//! Each require has two goals, searched together: the unique-cause one (`a#k`: every other
//! require holds) and the short-circuit one (`a#k~`: only the requires before it hold, and
//! the action is enabled right there). A goal is in `Builtin::Defined`, and `a#k`'s branches
//! are each lenient, so where a later require or a value is undefined once this one fails,
//! as `m[k]` after `require k in m`, the goal is only not met there. The report takes the
//! unique-cause witness where there is one, and the short-circuit one otherwise. Wherever `next` binds `a`, it also binds each `a@k` to the same
//! arguments, so the goals range over the domains `next` calls `a` on. A goal step is a
//! stutter, so the states and the model's answers don't change; `--cover actions` on the
//! transformed program finds the first step of each goal action, whose arguments are the
//! input the require refuses.
//!
//! A require that is a conjunction, `require a && b;`, is one condition per conjunct, as if
//! written `require a; require b;`: each conjunct gets its own goal, the others holding.
//!
//! A require inside `any` is negated for every choice: `a#k` is enabled when some choice has
//! that require false and the rest true, and `a` is then disabled for every choice.

use std::collections::{HashMap, HashSet};

use spock_ir::{
    Action, ActionId, BinOp, Builtin, Expr, ExprKind, LocalId, Program, Span, Step, Type, UnOp,
};

use crate::report::{Coverage, State};

/// A `require` of a step action, and the shortest behavior to a state where it alone refuses
/// an input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequireGoal {
    pub action: ActionId,
    /// The require's place among the action's, from 1, in the order they're written.
    pub index: u32,
    /// The conjunct's place in the require, from 1, when the require is a conjunction.
    pub part: Option<u32>,
    /// The condition: the require's, or the conjunct's.
    pub span: Span,
    /// The behavior to the state, and the action and arguments the require refuses there.
    /// `None` when no reachable state and arguments of `next` have it: a require the call
    /// sites of `next` already imply, such as a message being in the set it's chosen from.
    pub witness: Option<(Vec<State>, State)>,
    pub form: Form,
    /// Whether the search for it explored every reachable state. A goal without a witness
    /// is unreachable when it did, and not reached within the budget when it didn't.
    pub complete: bool,
    /// The levels the search explored in full: a goal it didn't reach has no witness this
    /// many steps long or shorter.
    pub depth: usize,
    /// Whether the model has state or step constraints: a goal a complete search didn't
    /// reach is unreachable within them, not in the model's own behaviors.
    pub constrained: bool,
    /// Whether, without a witness, the goal was undefined in some state it was evaluated in:
    /// it may hold there but for a value the action would fail on.
    pub undefined: bool,
}

/// What a goal asks of the action's other requires.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// Every other require holds: unique-cause MC/DC.
    UniqueCause,
    /// Only the requires before it hold. Its witness is taken where the unique-cause goal has
    /// none: a later require that fails, or is undefined, once this one fails, as `m[k]` after
    /// `require k in m`.
    ShortCircuit,
}

/// The goals' witnesses, from those a search of the augmented program reached: for each
/// require, the unique-cause witness if it has one, else the short-circuit one.
pub(crate) fn finish(
    goals: Vec<Goal>,
    reached: &mut std::collections::HashMap<ActionId, Vec<State>>,
    coverage: &Coverage,
    walked: bool,
) -> Vec<RequireGoal> {
    let (complete, depth, constrained) = (coverage.complete, coverage.depth, coverage.constrained);
    let mut out: Vec<RequireGoal> = Vec::new();
    for goal in goals {
        let witness = reached.remove(&goal.goal).map(|mut trace| {
            // The goal's step is a stutter named by the goal action: the probe is the action
            // itself, with the same arguments, from the state before it.
            let last = trace.pop().expect("a witness has its step");
            let probe = State { action: Some(goal.action), args: last.args, fields: last.fields };
            (trace, probe)
        });
        let undefined = coverage.undefined.contains(&goal.goal);
        let same =
            |g: &RequireGoal| (g.action, g.index, g.part) == (goal.action, goal.index, goal.part);
        // The unique-cause goal comes first: the short-circuit one only fills in for it,
        // and only once a complete search has shown it unreachable. A search the budget
        // stopped may not have reached it yet, and a larger budget must only add cases.
        // A walk is never complete, but it reports what it reached: there the short-circuit
        // goal fills in whenever the walk missed the unique-cause one, and its `form` says
        // which was reached (both carry the require's id).
        if let Some(have) = out.iter_mut().find(|g| same(g)) {
            if have.witness.is_none() {
                if witness.is_some() && (complete || walked) {
                    have.witness = witness;
                    have.form = goal.form;
                    have.undefined = false;
                } else {
                    have.undefined |= undefined;
                }
            }
            continue;
        }
        out.push(RequireGoal {
            action: goal.action,
            index: goal.index,
            part: goal.part,
            span: goal.span,
            undefined: undefined && witness.is_none(),
            witness,
            form: goal.form,
            complete,
            depth,
            constrained,
        });
    }
    out
}

#[derive(Clone)]
pub(crate) struct Goal {
    action: ActionId,
    index: u32,
    part: Option<u32>,
    span: Span,
    form: Form,
    /// The goal action, `a@k`.
    goal: ActionId,
}

/// Only original, visible actions can lead to probes. An action that does
/// an operation must finish once it has (F0014), even inside a wrapper.
fn can_probe(program: &Program, id: ActionId, base: usize) -> bool {
    visible(program, id, base) && !program.does_op(id)
}

fn visible(program: &Program, id: ActionId, base: usize) -> bool {
    id.index() < base
        && id != program.model.init
        && !program.model.role(id).hidden()
        && program.actions[id.index()].op.is_none()
}

/// A probe stutters by yielding the receiver. Free actions can forward the
/// current state to a method but have no probes of their own.
fn probeable(program: &Program, action: ActionId) -> bool {
    let a = &program.actions[action.index()];
    a.params > 0
        && a.locals
            .first()
            .is_some_and(|l| l.name == "self" && *program.ty(l.ty) == Type::Def(program.state))
}

/// A call and the positions that still carry the current state. The same action
/// can be called with both a forwarded receiver and a newly constructed state.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Call {
    action: ActionId,
    current: Vec<LocalId>,
}

type Eligible = fn(&Program, ActionId, usize) -> bool;

impl Call {
    fn follows(&self, program: &Program, base: usize, eligible: Eligible) -> bool {
        let a = &program.actions[self.action.index()];
        let method = a.locals.first().is_some_and(|l| l.name == "self");
        (!method || self.current.contains(&LocalId(0))) && eligible(program, self.action, base)
    }
}

fn returns(then: &Step, local: LocalId) -> bool {
    matches!(then, Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == local)
}

/// Follow the same local aliases and argument positions as the compiler's
/// bind_value. Only a tail bind can name a step. A previous bind can still be
/// necessary to compute its arguments, so preserve that bind and visit its rest.
fn visit_tails(step: &mut Step, current: &[LocalId], visit: &mut impl FnMut(&mut Step, Call)) {
    match step {
        Step::Bind { local, action, args, then } if returns(then, *local) => {
            let current = args
                .iter()
                .enumerate()
                .filter_map(|(i, arg)| {
                    matches!(arg.kind, ExprKind::Local(l) if current.contains(&l))
                        .then_some(LocalId(i as u32))
                })
                .collect();
            let call = Call { action: *action, current };
            visit(step, call);
        }
        Step::Let { local, value, then } => {
            let alias = matches!(value.kind, ExprKind::Local(l) if current.contains(&l));
            let mut locals = current.to_vec();
            locals.retain(|l| l != local);
            if alias {
                locals.push(*local);
            }
            visit_tails(then, &locals, visit);
        }
        Step::OneOf { local, then, .. } | Step::Bind { local, then, .. } => {
            let mut locals = current.to_vec();
            locals.retain(|l| l != local);
            visit_tails(then, &locals, visit);
        }
        Step::Yield(_) | Step::Random { .. } | Step::Stop => {}
        _ => each_child_mut(step, &mut |s| visit_tails(s, current, visit)),
    }
}

/// Methods that can name an input, including outer methods with their own
/// guards. The sole parameter of next is current regardless of its spelling.
pub(crate) fn guarded(program: &Program, base: usize) -> Vec<ActionId> {
    methods(program, base, can_probe)
}

fn methods(program: &Program, base: usize, eligible: Eligible) -> Vec<ActionId> {
    let mut pending = vec![Call { action: program.model.next, current: vec![LocalId(0)] }];
    let mut visited = HashSet::new();
    let mut bound = Vec::new();
    while let Some(caller) = pending.pop() {
        if !visited.insert(caller.clone()) {
            continue;
        }
        let mut body = program.actions[caller.action.index()].body.clone();
        visit_tails(&mut body, &caller.current, &mut |_, call| {
            if call.follows(program, base, eligible) {
                if probeable(program, call.action) {
                    bound.push(call.action);
                }
                pending.push(call);
            }
        });
    }
    bound.sort_by_key(|a| a.index());
    bound.dedup();
    bound
}

/// Rebuild guard probes for replay. A case records the failing guard, not
/// whether later guards also hold. Both witness forms satisfy ShortCircuit.
pub fn replay_probes(program: &Program) -> (Program, Vec<crate::cover::RefusalProbe>) {
    let (out, goals) = augment(program, program.actions.len());
    let probes = goals
        .into_iter()
        .filter(|g| g.form == Form::ShortCircuit)
        .map(|g| crate::cover::RefusalProbe {
            action: g.action,
            spans: vec![g.span],
            entry: g.goal,
        })
        .collect();
    (out, probes)
}

/// The program with the negated and goal actions added, and `next` binding the goals. Only
/// actions below `base`, those of the program as written, get goals.
pub(crate) fn augment(program: &Program, base: usize) -> (Program, Vec<Goal>) {
    let mut out = program.clone();
    let bool_ty = out.intern(Type::Bool);
    let next = program.model.next;
    let bound = guarded(program, base);

    let mut goals = Vec::new();
    for &action in &bound {
        let original = &program.actions[action.index()];
        let mut counts = Vec::new();
        conjunctions(&original.body, &mut counts);
        let places: Vec<(u32, Option<u32>)> = counts
            .iter()
            .enumerate()
            .flat_map(|(i, &n)| (1..=n).map(move |j| (i as u32 + 1, (n > 1).then_some(j))))
            .collect();
        let split = split(&original.body);
        let mut spans = Vec::new();
        requires(&split, &mut spans);
        debug_assert_eq!(spans.len(), places.len());
        let self_ty = original.locals[0].ty;
        for (k, span) in spans.into_iter().enumerate() {
            let (index, part) = places[k];
            let params = &original.locals[..original.params as usize];
            let args: Vec<Expr> = params
                .iter()
                .enumerate()
                .map(|(i, l)| Expr {
                    kind: ExprKind::Local(spock_ir::LocalId(i as u32)),
                    ty: l.ty,
                    span: l.span,
                })
                .collect();
            // Whether the action can take another path with the same arguments: then the
            // require failing on this path doesn't disable the action, and the goal asks so.
            // Without a choice above it, the path to the require is the one the action takes,
            // so the action is disabled wherever the negated one is enabled.
            let branches = branches_above(&split, k);
            for form in [Form::UniqueCause, Form::ShortCircuit] {
                let tag = if form == Form::UniqueCause { "" } else { "~" };
                let negated = ActionId(out.actions.len() as u32);
                let mut body = split.clone();
                negate(&mut body, k, &mut 0, bool_ty, form);
                // Only paths through the require count: another branch of the action, which
                // doesn't read it, must not enable the goal.
                only_through(&mut body, k, &mut 0, false);
                yield_self(&mut body, self_ty, span);
                out.actions.push(Action {
                    name: format!("{}#{}{tag}", original.name, k + 1),
                    params: original.params,
                    locals: original.locals.clone(),
                    body,
                    span: original.span,
                    op: None,
                });
                let goal = ActionId(out.actions.len() as u32);
                let expr = |kind| Expr { kind, ty: bool_ty, span };
                let enabled = |a: ActionId| expr(ExprKind::Enabled(a, args.clone()));
                let defined = |e: Expr| expr(ExprKind::Builtin(Builtin::Defined, vec![e]));
                // The negated action's own `Defined` makes its branches lenient; the action as
                // written is evaluated as the search evaluates it.
                let mut cond = defined(enabled(negated));
                if branches {
                    let disabled = expr(ExprKind::Unary(UnOp::Not, Box::new(enabled(action))));
                    cond = defined(expr(ExprKind::Binary(
                        BinOp::And,
                        Box::new(cond),
                        Box::new(disabled),
                    )));
                }
                let this = args[0].clone();
                out.actions.push(Action {
                    name: format!("{}@{}{tag}", original.name, k + 1),
                    params: original.params,
                    locals: params.to_vec(),
                    body: Step::If {
                        cond,
                        then: Box::new(Step::Yield(this)),
                        otherwise: Box::new(Step::Stop),
                    },
                    span: original.span,
                    op: None,
                });
                goals.push(Goal { action, index, part, span, form, goal });
            }
        }
    }
    let entries: Vec<_> = goals.iter().map(|g| (g.action, g.goal)).collect();
    bind_direct(&mut out.actions[next.index()].body, &entries);
    bind_called_goals(&mut out, base, &entries);
    (out, goals)
}

/// Bind a family's entries at direct calls on the current state. A tail bind
/// already returns the right local, including its state type and source span.
pub(crate) fn bind_direct(step: &mut Step, entries: &[(ActionId, ActionId)]) {
    visit_tails(step, &[LocalId(0)], &mut |step, call| {
        if call.current.contains(&LocalId(0)) {
            let mine = entries.iter().filter(|(a, _)| *a == call.action).map(|(_, entry)| *entry);
            add_alternatives(step, mine);
        }
    });
}

fn alternatives(step: &Step, entries: impl Iterator<Item = ActionId>) -> Vec<Step> {
    entries
        .map(|entry| {
            let mut probe = step.clone();
            if let Step::Bind { action, .. } = &mut probe {
                *action = entry;
            }
            probe
        })
        .collect()
}

fn add_alternatives(step: &mut Step, entries: impl Iterator<Item = ActionId>) {
    let mut branches = alternatives(step, entries);
    if !branches.is_empty() {
        branches.insert(0, std::mem::replace(step, Step::Stop));
        *step = Step::Any(branches);
    }
}

/// One wrapper per caller and set of current-state parameters, shared by all
/// entries of this family. Only probes may yield. Keep the caller's branches
/// in place so an earlier match arm still prevents later arms from firing.
struct Wraps<'a> {
    program: &'a mut Program,
    base: usize,
    entries: &'a [(ActionId, ActionId)],
    made: HashMap<Call, Option<ActionId>>,
    // Refusal wrappers may traverse effectful tail calls, but must stop before
    // a non-tail operation. Record which inputs have a safe caller path.
    refusals: Option<&'a mut HashSet<ActionId>>,
}

impl Wraps<'_> {
    fn wrap(&mut self, caller: Call) -> Option<ActionId> {
        if let Some(&wrapper) = self.made.get(&caller) {
            return wrapper;
        }
        self.made.insert(caller.clone(), None);
        let mut wrapper = self.program.actions[caller.action.index()].clone();
        if !self.project(&mut wrapper.body, &caller.current) {
            return None;
        }
        let id = ActionId(self.program.actions.len() as u32);
        wrapper.name = format!("{}>probes@{}", wrapper.name, id.0);
        self.program.actions.push(wrapper);
        self.made.insert(caller, Some(id));
        Some(id)
    }

    fn project(&mut self, body: &mut Step, current: &[LocalId]) -> bool {
        let mut reached = false;
        let eligible: Eligible = if self.refusals.is_some() { visible } else { can_probe };
        stop_returns(body, self.refusals.is_some().then_some(self.program));
        visit_tails(body, current, &mut |step, inner| {
            if !inner.follows(self.program, self.base, eligible) {
                *step = Step::Stop;
                return;
            }
            let action = inner.action;
            let nested = self.wrap(inner);
            let direct = self.entries.iter().filter(|(a, _)| *a == action).map(|(_, entry)| *entry);
            let mut branches = alternatives(step, direct);
            if !branches.is_empty()
                && let Some(bound) = &mut self.refusals
            {
                bound.insert(action);
            }
            branches.extend(alternatives(step, nested.into_iter()));
            if branches.is_empty() {
                *step = Step::Stop;
            } else {
                *step = Step::Any(branches);
                reached = true;
            }
        });
        reached
    }
}

/// A tail bind's yield returns its probe's state and must remain intact.
fn stop_returns(step: &mut Step, before_ops: Option<&Program>) {
    match step {
        Step::Yield(_) | Step::Random { .. } => *step = Step::Stop,
        Step::Bind { local, then, .. } if returns(then, *local) => {}
        Step::Bind { action, .. }
            if before_ops.is_some_and(|p| p.commits(*action) || p.does_op(*action)) =>
        {
            *step = Step::Stop;
        }
        _ => each_child_mut(step, &mut |s| stop_returns(s, before_ops)),
    }
}

/// Bind probes reached through one or more intermediate actions. Skip the
/// direct alternatives already in next and never follow synthetic actions.
pub(crate) fn bind_called_goals(
    program: &mut Program,
    base: usize,
    entries: &[(ActionId, ActionId)],
) {
    if entries.is_empty() {
        return;
    }
    let next = program.model.next.index();
    let mut body = program.actions[next].body.clone();
    let mut wraps = Wraps { program, base, entries, made: HashMap::new(), refusals: None };
    visit_tails(&mut body, &[LocalId(0)], &mut |step, call| {
        if call.follows(wraps.program, base, can_probe)
            && let Some(id) = wraps.wrap(call)
        {
            add_alternatives(step, std::iter::once(id));
        }
    });
    program.actions[next].body = body;
}

/// Include effectful methods and callers in the inventory. Only the projection
/// below may bind these probes, never the ordinary guard/write binder.
pub(crate) fn refusal_inputs(program: &Program) -> impl Iterator<Item = ActionId> + '_ {
    methods(program, program.actions.len(), visible)
        .into_iter()
        .filter(|&id| program.model.role(id).input())
}

/// Project the original next as a sibling of the ordinary search, so even
/// operations in next itself cannot occur on a synthetic path.
pub(crate) fn bind_refusals(
    original: &Program,
    program: &mut Program,
    entries: &[(ActionId, ActionId)],
) -> HashSet<ActionId> {
    let mut bound = HashSet::new();
    if entries.is_empty() {
        return bound;
    }
    let next = original.model.next.index();
    let mut body = original.actions[next].body.clone();
    let mut wraps = Wraps {
        program,
        base: original.actions.len(),
        entries,
        made: HashMap::new(),
        refusals: Some(&mut bound),
    };
    if wraps.project(&mut body, &[LocalId(0)]) {
        let ordinary = &mut program.actions[next].body;
        *ordinary = Step::Any(vec![std::mem::replace(ordinary, Step::Stop), body]);
    }
    bound
}

/// The actions `step` binds.
pub(crate) fn binds(step: &Step, out: &mut Vec<ActionId>) {
    each_child(step, &mut |s| binds(s, out));
    if let Step::Bind { action, .. } = step {
        out.push(*action);
    }
}

/// The spans of the requires of `step`, in the order they're written: an `if` whose `else`
/// stops.
pub(crate) fn requires(step: &Step, out: &mut Vec<Span>) {
    if let Step::If { cond, otherwise, .. } = step
        && matches!(**otherwise, Step::Stop)
    {
        out.push(cond.span);
    }
    each_child(step, &mut |s| requires(s, out));
}

/// The conjuncts of `e`: `a && b && c` is `a`, `b` and `c`, in order.
fn conjuncts(e: &Expr) -> Vec<Expr> {
    match &e.kind {
        ExprKind::Binary(BinOp::And, a, b) => {
            let mut out = conjuncts(a);
            out.extend(conjuncts(b));
            out
        }
        _ => vec![e.clone()],
    }
}

/// How many conjuncts each require of `step` has, in `requires`' order.
pub(crate) fn conjunctions(step: &Step, out: &mut Vec<u32>) {
    if let Step::If { cond, otherwise, .. } = step
        && matches!(**otherwise, Step::Stop)
    {
        out.push(conjuncts(cond).len() as u32);
    }
    each_child(step, &mut |s| conjunctions(s, out));
}

/// `step` with each require of a conjunction written as one require per conjunct, nested in
/// order, which takes the same steps: `require a && b;` is `require a; require b;`.
pub(crate) fn split(step: &Step) -> Step {
    let mut out = step.clone();
    each_child_mut(&mut out, &mut |s| *s = split(s));
    if let Step::If { cond, then, otherwise } = &out
        && matches!(**otherwise, Step::Stop)
    {
        let parts = conjuncts(cond);
        if parts.len() > 1 {
            let mut inner = (**then).clone();
            for part in parts.into_iter().rev() {
                inner =
                    Step::If { cond: part, then: Box::new(inner), otherwise: Box::new(Step::Stop) };
            }
            return inner;
        }
    }
    out
}

/// Negates the `k`th require of `step`, counting from `seen`, in `requires`' order. In the
/// short-circuit form, the action is then enabled right there, yielding its `self`.
fn negate(step: &mut Step, k: usize, seen: &mut usize, bool_ty: spock_ir::Ty, form: Form) {
    if let Step::If { cond, otherwise, then } = step
        && matches!(**otherwise, Step::Stop)
    {
        if *seen == k {
            if form == Form::ShortCircuit {
                let this = Expr {
                    kind: ExprKind::Local(spock_ir::LocalId(0)),
                    ty: self_ty(then).unwrap_or(cond.ty),
                    span: cond.span,
                };
                **then = Step::Yield(this);
            }
            let inner = std::mem::replace(
                cond,
                Expr { kind: ExprKind::Bool(true), ty: bool_ty, span: cond.span },
            );
            let span = inner.span;
            *cond = Expr { kind: ExprKind::Unary(UnOp::Not, Box::new(inner)), ty: bool_ty, span };
        }
        *seen += 1;
    }
    each_child_mut(step, &mut |s| negate(s, k, seen, bool_ty, form));
}

/// Every yield of `step` made `self`, of type `ty`: a negated action asks only whether there
/// would be a successor, and building it could be undefined where the require fails.
pub(crate) fn yield_self(step: &mut Step, ty: spock_ir::Ty, span: Span) {
    if let Step::Yield(e) = step {
        *e = Expr { kind: ExprKind::Local(spock_ir::LocalId(0)), ty, span };
        return;
    }
    each_child_mut(step, &mut |s| yield_self(s, ty, span));
}

/// Whether a choice (`any`, a choice over a domain, a bound action, a random choice) is
/// above the `k`th require of `step`, in `requires`' order: then the action may take another
/// path with the same arguments where that require fails.
fn branches_above(step: &Step, k: usize) -> bool {
    fn walk(step: &Step, k: usize, seen: &mut usize, above: bool) -> Option<bool> {
        if let Step::If { otherwise, .. } = step
            && matches!(**otherwise, Step::Stop)
        {
            if *seen == k {
                return Some(above);
            }
            *seen += 1;
        }
        let choice = matches!(
            step,
            Step::Any(_) | Step::OneOf { .. } | Step::Bind { .. } | Step::Random { .. }
        );
        let mut found = None;
        each_child(step, &mut |s| {
            if found.is_none() {
                found = walk(s, k, seen, above || choice);
            }
        });
        found
    }
    walk(step, k, &mut 0, false).unwrap_or(true)
}

/// The type of the states `step` yields: what a short-circuit goal yields in their place.
fn self_ty(step: &Step) -> Option<spock_ir::Ty> {
    if let Step::Yield(e) = step {
        return Some(e.ty);
    }
    let mut found = None;
    each_child(step, &mut |s| {
        if found.is_none() {
            found = self_ty(s);
        }
    });
    found
}

pub(crate) fn each_child(step: &Step, f: &mut impl FnMut(&Step)) {
    match step {
        Step::Yield(_) | Step::Stop | Step::Random { .. } => {}
        Step::Let { then, .. } | Step::OneOf { then, .. } | Step::Bind { then, .. } => f(then),
        Step::Any(steps) => steps.iter().for_each(f),
        Step::If { then, otherwise, .. } => {
            f(then);
            f(otherwise);
        }
        Step::Match { arms, .. } => arms.iter().for_each(|(_, s)| f(s)),
    }
}

/// `step` with every yield that is not under its `k`th require, counting from `seen`, made a
/// stop.
fn only_through(step: &mut Step, k: usize, seen: &mut usize, inside: bool) {
    let mut inside = inside;
    if let Step::If { otherwise, .. } = step
        && matches!(**otherwise, Step::Stop)
    {
        inside |= *seen == k;
        *seen += 1;
    }
    if let Step::Yield(_) = step
        && !inside
    {
        *step = Step::Stop;
        return;
    }
    each_child_mut(step, &mut |s| only_through(s, k, seen, inside));
}

pub(crate) fn each_child_mut(step: &mut Step, f: &mut impl FnMut(&mut Step)) {
    match step {
        Step::Yield(_) | Step::Stop | Step::Random { .. } => {}
        Step::Let { then, .. } | Step::OneOf { then, .. } | Step::Bind { then, .. } => f(then),
        Step::Any(steps) => steps.iter_mut().for_each(f),
        Step::If { then, otherwise, .. } => {
            f(then);
            f(otherwise);
        }
        Step::Match { arms, .. } => arms.iter_mut().for_each(|(_, s)| f(s)),
    }
}
