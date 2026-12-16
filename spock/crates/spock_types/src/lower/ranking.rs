//! `rankings = [ranking(target, cases..)]` (F0017 §7): a lexicographic ranking for a liveness
//! property, lowered to predicates `spock prove` owes of the inductive invariant. The engine
//! does not read them.
//!
//! ```text
//! target := a spec the model refines        every fairness condition of the spec
//!         | a property of the model         leads_to(p, q) or eventually(q), of predicates
//! case   := [level, ..]                     everywhere; only as the last case
//!         | when(guard, [level, ..])        where guard, a fn(self) -> Bool, holds
//! level  := (rank, helper)
//! rank   := a fn(self) -> Int | an integer literal
//! helper := an action the model's fairness lists | none
//! ```
//!
//! The first case whose guard holds gives the state's level list. Position `j` of the list is
//! the pair of its rank and its helper, compared rank first. The obligations are the fields of
//! `Pipeline.ExitRep` (`formal/Pipeline/Pipeline/Fair.lean`) for the constrained system, with
//! the invariant as the set of representations: `LevelOK` is VCs 0 to 2 and `step` is VC 3.
//! Enabledness of a helper is of its steps into the constrained model that change what its
//! fairness watches (`Pipeline.Fair.onC`), made by `action_moves_within`.
//!
//! With a ranking the model also owes machine closure of every fairness condition it has
//! (VC 5), and whether enabledness agrees with the engine's, which ignores the constraints
//! (VC 6): [`ir::Closure`].

use spock_ir::{self as ir, ActionId, BinOp, ExprKind as K, FnId, LocalId, Temporal, Ty, Type, Vc};
use spock_syntax::ast::{self, Expr, ExprKind};

use super::make::{Frame, Make, Taken, Within};
use super::refine::fair_parts;
use super::{Callable, Lowerer, R, err};

const SHAPE: &str = "a ranking is `ranking(target, when(State::guard, [(State::rank, \
                     State::helper)]), [(0, none)])`";

/// A rank term: a function of the state, or a constant.
enum Rank {
    Fn(FnId),
    Lit(i64),
}

/// A position of a level list: its rank, and its helper as an index of the model's fairness.
struct Level {
    rank: Rank,
    helper: Option<usize>,
}

impl Level {
    /// The helper's part of the pair: 0 for none. The pair is `rank * (n + 1) + code` in
    /// `Pipeline.tagOf`'s encoding, so pairs compare rank first.
    fn code(&self) -> usize {
        self.helper.map_or(0, |k| k + 1)
    }
}

struct Case {
    guard: Option<FnId>,
    levels: Vec<Level>,
}

/// A fairness condition of the model that a level can name: one without binders.
struct Helper {
    name: String,
    strong: bool,
    /// Its steps into the constrained model that change what it watches.
    moves: ActionId,
    /// Its steps to a given state that change what it watches.
    to: ActionId,
}

/// What a ranking's property says, as its obligations read it.
enum Goal {
    /// A fairness condition: it waits where its action is enabled, for a step of the action.
    Fair { strong: bool, disabled: FnId, taken: FnId, args: Vec<ir::Expr> },
    /// `leads_to(from, to)`, or `eventually(to)` without `from`: it waits in `from` until `to`.
    LeadsTo { from: Option<(FnId, Vec<ir::Expr>)>, to: (FnId, Vec<ir::Expr>) },
}

/// A predicate being made: of `this`, or of the step from `this` to `next`.
struct Pred {
    make: Make,
    frame: Frame,
    this: LocalId,
    next: Option<LocalId>,
    /// The property's binders, in the frame.
    binders: Vec<(LocalId, ir::Domain)>,
    /// How far the property's locals are from their own numbers.
    offset: u32,
}

impl Pred {
    fn states(&self) -> u32 {
        1 + u32::from(self.next.is_some())
    }

    /// An expression over the property's locals, over the frame's.
    fn shifted(&self, e: &ir::Expr) -> R<ir::Expr> {
        shifted(e, self.offset)
    }

    fn call(&self, f: FnId, at: LocalId, args: &[ir::Expr]) -> R<ir::Expr> {
        let mut call = vec![self.frame.get(at)];
        for arg in args {
            call.push(self.shifted(arg)?);
        }
        Ok(self.make.bool(K::Call(f, call)))
    }
}

/// `e`, an expression over a property's locals, with each local `offset` later. A fairness's
/// arguments are its binders or closed; anything else is refused.
fn shifted(e: &ir::Expr, offset: u32) -> R<ir::Expr> {
    if let K::Local(local) = e.kind {
        return Ok(ir::Expr { kind: K::Local(LocalId(local.0 + offset)), ..e.clone() });
    }
    let mut reads_local = false;
    e.visit(&mut |x| reads_local |= matches!(x.kind, K::Local(_)));
    if reads_local {
        return Err(spock_syntax::Diagnostic::new(
            ast_span(e.span),
            "rankings read a fairness's or a property's arguments only as a binder or a closed \
             expression",
        ));
    }
    Ok(e.clone())
}

fn ast_span(span: ir::Span) -> spock_syntax::Span {
    spock_syntax::Span { lo: span.lo, hi: span.hi }
}

impl Goal {
    /// Where a violation of the property stays (`ObU`, or a `leads_to`'s region without its
    /// goal).
    fn region(&self, p: &Pred, at: LocalId) -> R<ir::Expr> {
        match self {
            Goal::Fair { strong: true, .. } => Ok(p.make.truth(true)),
            Goal::Fair { .. } | Goal::LeadsTo { .. } => self.waits(p, at),
        }
    }

    /// Where the property waits: a case without a helper has no such state (`ObU` and
    /// `ObRec`).
    fn waits(&self, p: &Pred, at: LocalId) -> R<ir::Expr> {
        match self {
            Goal::Fair { disabled, args, .. } => Ok(p.make.not(p.call(*disabled, at, args)?)),
            Goal::LeadsTo { from, to } => {
                let from = match from {
                    Some((f, args)) => p.call(*f, at, args)?,
                    None => p.make.truth(true),
                };
                Ok(p.make.all([from, p.make.not(p.call(to.0, at, &to.1)?)]))
            }
        }
    }

    /// The steps a violation takes (`ObEdge`): for a fairness condition, those that are not
    /// the action's.
    fn edge(&self, p: &Pred) -> R<ir::Expr> {
        match (self, p.next) {
            (Goal::Fair { taken, args, .. }, Some(next)) => {
                let mut call = vec![p.frame.get(p.this), p.frame.get(next)];
                for arg in args {
                    call.push(p.shifted(arg)?);
                }
                Ok(p.make.not(p.make.bool(K::Call(*taken, call))))
            }
            _ => Ok(p.make.truth(true)),
        }
    }
}

impl<'a> Lowerer<'a> {
    /// Adds what `rankings` owes to the model: each ranking's obligations, and machine closure
    /// of the model's fairness.
    pub(super) fn rankings(
        &mut self,
        value: &'a Expr,
        refinements: &[ast::Refinement],
        state: Ty,
        m: &mut ir::Model,
    ) -> R<()> {
        let make = Make { bool_ty: self.bool_ty(), at: self.sp(value.span) };
        let within = Within { states: m.constraints.clone(), steps: m.step_constraints.clone() };
        let helpers = self.closure(make, state, &within, m)?;
        for e in self.list(value) {
            let (target, cases) = self.ranking_parts(e)?;
            let cases = self.cases(cases, state, m, &helpers)?;
            let make = Make { at: self.sp(e.span), ..make };
            let properties = Self::ranked(target, refinements, m)?;
            for index in properties {
                let property = m.properties[index].clone();
                if m.rankings.iter().any(|r| r.property == property.name) {
                    return err(e.span, format!("{} has two rankings", property.name));
                }
                let Some((goal, binders)) = Self::goal(&property.formula) else {
                    return err(
                        target.span,
                        format!(
                            "{} isn't a fairness condition, a leads_to or an eventually of \
                             predicates: no ranking certifies it",
                            property.name
                        ),
                    );
                };
                let ranked =
                    Ranked { make, state, property: &property, binders, goal, helpers: &helpers };
                let obligations = self.obligations(&ranked, &cases)?;
                m.rankings.push(ir::Ranking { property: property.name.clone(), obligations });
            }
        }
        Ok(())
    }

    /// `ranking(target, cases..)`: the target's path and the cases.
    fn ranking_parts<'e>(&self, e: &'e Expr) -> R<(&'e ast::Path, &'e [ast::Arg])> {
        let ExprKind::Call { callee, args } = &e.kind else { return err(e.span, SHAPE) };
        let named = matches!(&callee.kind, ExprKind::Path(p) if p.text() == "ranking");
        let [target, cases @ ..] = args.as_slice() else { return err(e.span, SHAPE) };
        let ExprKind::Path(target) = &target.value.kind else { return err(e.span, SHAPE) };
        if !named || cases.is_empty() || args.iter().any(|a| a.name.is_some()) {
            return err(e.span, SHAPE);
        }
        Ok((target, cases))
    }

    /// The properties `target` names: the fairness conditions of a spec the model refines, or
    /// one property of the model.
    fn ranked(target: &ast::Path, refinements: &[ast::Refinement], m: &ir::Model) -> R<Vec<usize>> {
        let text = target.text();
        let mut found = Vec::new();
        for r in refinements.iter().filter(|r| r.spec.text() == text) {
            let prefix = format!("refines {} via {}: fairness", r.spec.text(), r.map.text());
            let ranked = (0..m.properties.len())
                .filter(|i| m.properties[*i].name.starts_with(&prefix))
                .collect::<Vec<_>>();
            if ranked.is_empty() {
                return err(target.span, format!("{text} has no fairness: nothing to rank"));
            }
            found.extend(ranked);
        }
        found.extend(m.properties.iter().position(|p| p.name == text));
        if found.is_empty() {
            return err(
                target.span,
                format!("{text} is neither a spec the model refines nor one of its properties"),
            );
        }
        found.dedup();
        Ok(found)
    }

    /// What the property says, and its binders, if a ranking can certify it.
    fn goal(formula: &Temporal) -> Option<(Goal, Vec<(LocalId, ir::Domain)>)> {
        if let Some(parts) = fair_parts(formula) {
            let binders = parts.binders.iter().map(|(l, d)| (*l, (*d).clone())).collect();
            let goal = Goal::Fair {
                strong: parts.strong,
                disabled: parts.disabled,
                taken: parts.taken,
                args: parts.args.to_vec(),
            };
            return Some((goal, binders));
        }
        let state = |t: &Temporal| match t {
            Temporal::State(f, args) => Some((*f, args.clone())),
            _ => None,
        };
        let mut binders = Vec::new();
        let mut inner = formula;
        while let Temporal::All(local, domain, body) = inner {
            binders.push((*local, domain.clone()));
            inner = body;
        }
        let goal = match inner {
            Temporal::LeadsTo(from, to) => {
                Goal::LeadsTo { from: Some(state(from)?), to: state(to)? }
            }
            Temporal::Eventually(to) => Goal::LeadsTo { from: None, to: state(to)? },
            _ => return None,
        };
        Some((goal, binders))
    }

    /// Machine closure of each fairness condition of the model, and the helpers a level can
    /// name, in the order of the model's fairness.
    fn closure(
        &mut self,
        make: Make,
        state: Ty,
        within: &Within,
        m: &mut ir::Model,
    ) -> R<Vec<Option<Helper>>> {
        let next = Taken { action: m.next, params: vec![state], state };
        let next_to = self.action_to(make, &next, None);
        let mut helpers = Vec::new();
        for f in m.fairness.clone() {
            let action = &self.program.actions[f.action.index()];
            let params: Vec<Ty> =
                action.locals[..action.params as usize].iter().map(|l| l.ty).collect();
            let kind = if f.strong { "strongly_fair" } else { "weakly_fair" };
            let name = format!("{kind}({})", action.name);
            let taken = Taken { action: f.action, params: params.clone(), state };
            let moves = self.action_moves(make, &taken, f.changes);
            let moves_within = match within.is_empty() {
                true => moves,
                false => self.action_moves_within(make, &taken, f.changes, within),
            };
            let outside =
                self.action_outside(make, &Taken { action: moves, params, state }, next_to);
            let over_binders =
                |this: &mut Self, name: String, of: &dyn Fn(&[ir::Expr]) -> ir::Expr| {
                    let p = this.pred(make, state, false, &f.locals, &f.binders)?;
                    let mut call = vec![p.frame.get(p.this)];
                    for arg in &f.args {
                        call.push(p.shifted(arg)?);
                    }
                    let body = of(&call);
                    Ok(this.finish(p, name, body))
                };
            let enabled =
                |action: ActionId, call: &[ir::Expr]| make.bool(K::Enabled(action, call.to_vec()));
            let sub_action =
                over_binders(self, format!("{name} is a sub-action of next"), &|call| {
                    make.not(enabled(outside, call))
                })?;
            let agree = match within.is_empty() {
                true => None,
                false => Some(over_binders(
                    self,
                    format!("{name} is enabled by a step into the model"),
                    &|call| make.implies(enabled(moves, call), enabled(moves_within, call)),
                )?),
            };
            m.closure.push(ir::Closure { name, sub_action, agree });
            let action_name = self.program.actions[f.action.index()].name.clone();
            helpers.push((f.binders.is_empty() && f.args.is_empty()).then(|| Helper {
                name: action_name,
                strong: f.strong,
                moves: moves_within,
                to: self.action_to(make, &taken, Some(f.changes)),
            }));
        }
        Ok(helpers)
    }

    /// A predicate's frame: `self`, `next` for a step, and then the property's locals.
    fn pred(
        &mut self,
        make: Make,
        state: Ty,
        of_step: bool,
        locals: &[ir::Local],
        binders: &[(LocalId, ir::Domain)],
    ) -> R<Pred> {
        let mut frame = Frame::new(make);
        let this = frame.add("self", state);
        let next = of_step.then(|| frame.add("next", state));
        let offset = 1 + u32::from(of_step);
        for local in locals {
            frame.add(&local.name, local.ty);
        }
        let mut shifted_binders = Vec::new();
        for (local, domain) in binders {
            let domain = match domain {
                ir::Domain::Type(ty) => ir::Domain::Type(*ty),
                ir::Domain::Set(set) => ir::Domain::Set(shifted(set, offset)?),
                ir::Domain::Seq(seq) => ir::Domain::Seq(shifted(seq, offset)?),
            };
            shifted_binders.push((LocalId(local.0 + offset), domain));
        }
        Ok(Pred { make, frame, this, next, binders: shifted_binders, offset })
    }

    /// The predicate `body`, for every value of the property's binders.
    fn finish(&mut self, p: Pred, name: String, body: ir::Expr) -> FnId {
        let body = match p.binders.is_empty() {
            true => body,
            false => p.make.bool(K::Quant {
                exists: false,
                binders: p.binders.clone(),
                body: Box::new(body),
            }),
        };
        let states = p.states();
        self.add_fn(p.make, name, states, p.frame, body)
    }

    /// The cases of a ranking, checked: the last alone may be unguarded, a list has a level,
    /// and every helper before a list's last is strongly fair.
    fn cases(
        &mut self,
        cases: &[ast::Arg],
        state: Ty,
        m: &ir::Model,
        helpers: &[Option<Helper>],
    ) -> R<Vec<Case>> {
        let bool_ty = self.bool_ty();
        let mut out = Vec::new();
        for (i, case) in cases.iter().enumerate() {
            let e = &case.value;
            let (guard, levels) = match &e.kind {
                ExprKind::Seq(levels) => (None, levels),
                ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Path(p) if p.text() == "when") =>
                {
                    let [guard, levels] = args.as_slice() else { return err(e.span, SHAPE) };
                    let ExprKind::Seq(levels) = &levels.value.kind else {
                        return err(levels.value.span, SHAPE);
                    };
                    let (name, callable) = self.state_callback(&guard.value, "a case's guard")?;
                    match callable {
                        Callable::Fn { id, params, ret } if params == [state] && ret == bool_ty => {
                            (Some(id), levels)
                        }
                        _ => {
                            return err(
                                guard.value.span,
                                format!("{name} must be fn(self) -> Bool to guard a case"),
                            );
                        }
                    }
                }
                _ => return err(e.span, SHAPE),
            };
            if guard.is_none() && i + 1 != cases.len() {
                return err(e.span, "a case without `when` applies everywhere: it is the last");
            }
            if levels.is_empty() {
                return err(e.span, "a case has at least one level: `(rank, helper)`");
            }
            let mut list = Vec::new();
            for (j, level) in levels.iter().enumerate() {
                let level_at = level.span;
                let level = self.level(level, state, m, helpers)?;
                if j + 1 != levels.len() {
                    match level.helper.and_then(|k| helpers[k].as_ref()) {
                        Some(helper) if helper.strong => {}
                        Some(helper) => {
                            return err(
                                level_at,
                                format!(
                                    "{} is weakly fair: every level before a case's last names \
                                     a strongly fair helper (F0017 VC 2)",
                                    helper.name
                                ),
                            );
                        }
                        None => return err(level_at, "`none` is a case's last level"),
                    }
                }
                list.push(level);
            }
            out.push(Case { guard, levels: list });
        }
        Ok(out)
    }

    /// `(rank, helper)`.
    fn level(
        &mut self,
        e: &Expr,
        state: Ty,
        m: &ir::Model,
        helpers: &[Option<Helper>],
    ) -> R<Level> {
        let ExprKind::Tuple(pair) = &e.kind else { return err(e.span, SHAPE) };
        let [rank, helper] = pair.as_slice() else { return err(e.span, SHAPE) };
        let rank = match &rank.kind {
            ExprKind::Int(v) if *v >= 0 => Rank::Lit(*v),
            ExprKind::Int(_) => return err(rank.span, "a rank is not negative"),
            _ => {
                let (name, callable) = self.state_callback(rank, "a rank")?;
                match callable {
                    Callable::Fn { id, params, ret }
                        if params == [state]
                            && matches!(
                                self.program.ty(ret),
                                Type::Int | Type::Nat | Type::Range { .. }
                            ) =>
                    {
                        Rank::Fn(id)
                    }
                    _ => {
                        return err(
                            rank.span,
                            format!("{name} must be fn(self) -> Int to be a rank"),
                        );
                    }
                }
            }
        };
        let ExprKind::Path(path) = &helper.kind else { return err(helper.span, SHAPE) };
        if path.text() == "none" {
            return Ok(Level { rank, helper: None });
        }
        let found = match self.callables.get(&self.qualify(path)) {
            Some(Callable::Action { id, .. }) => {
                (0..helpers.len()).find(|k| helpers[*k].is_some() && m.fairness[*k].action == *id)
            }
            _ => None,
        };
        match found {
            Some(k) => Ok(Level { rank, helper: Some(k) }),
            None => err(
                helper.span,
                format!(
                    "{} isn't an action the model's fairness lists without binders; a helper is \
                     one, or `none`",
                    path.text()
                ),
            ),
        }
    }

    /// The obligations of one ranking for one property.
    fn obligations(&mut self, r: &Ranked<'_>, cases: &[Case]) -> R<Vec<ir::RankingVc>> {
        let mut out = Vec::new();
        let last_guarded = cases.last().is_some_and(|c| c.guard.is_some());
        if last_guarded {
            let p = self.ranked_pred(r, false)?;
            let some =
                p.make.any(cases.iter().filter_map(|c| c.guard).map(|g| guard(&p, g, p.this)));
            let body = p.make.implies(r.goal.region(&p, p.this)?, some);
            out.push(self.vc(r, p, Vc::Shape, "some case applies".to_owned(), body));
        }
        for (i, case) in cases.iter().enumerate() {
            let last = case.levels.len() - 1;
            for (j, level) in case.levels.iter().enumerate() {
                let at = format!("case {}, position {}", i + 1, j + 1);
                if let Rank::Fn(f) = level.rank {
                    let p = self.ranked_pred(r, false)?;
                    let rank = self.rank(&p, level, p.this);
                    let natural = p.make.binary(BinOp::Ge, rank, self.int(p.make, 0));
                    let body = p.make.implies(self.here(r, &p, cases, i)?, natural);
                    let name = format!("{at}: {} >= 0", self.program.fns[f.index()].name);
                    out.push(self.vc(r, p, Vc::Natural, name, body));
                }
                let p = self.ranked_pred(r, false)?;
                let (name, body) = match level.helper.and_then(|k| r.helpers[k].as_ref()) {
                    Some(helper) => {
                        let enabled =
                            p.make.bool(K::Enabled(helper.moves, vec![p.frame.get(p.this)]));
                        let here = self.here(r, &p, cases, i)?;
                        match j == last {
                            true => (
                                format!("{at}: {} is enabled", helper.name),
                                p.make.implies(here, enabled),
                            ),
                            false => (
                                format!("{at}: {} is not enabled", helper.name),
                                p.make.implies(here, p.make.not(enabled)),
                            ),
                        }
                    }
                    None => {
                        let selected = selected(&p, cases, i, p.this);
                        let waits = r.goal.waits(&p, p.this)?;
                        (
                            format!("{at}: the property waits in no state of the case"),
                            p.make.implies(selected, p.make.not(waits)),
                        )
                    }
                };
                out.push(self.vc(r, p, Vc::Node, name, body));
            }
            let p = self.ranked_pred(r, true)?;
            let next = p.next.expect("a step");
            let hypotheses = p.make.all([
                self.here(r, &p, cases, i)?,
                r.goal.region(&p, next)?,
                r.goal.edge(&p)?,
            ]);
            let mut to_each = Vec::new();
            for (k, to) in cases.iter().enumerate() {
                let rule = self.edge_rule(r, &p, case, to);
                to_each.push(p.make.implies(selected(&p, cases, k, next), rule));
            }
            let body = p.make.implies(hypotheses, p.make.all(to_each));
            let name = format!("case {}: no step raises the rank, and a helper's lowers it", i + 1);
            out.push(self.vc(r, p, Vc::Edge, name, body));
        }
        if let Goal::LeadsTo { from: Some((from, from_args)), to } = &r.goal {
            let p = self.ranked_pred(r, true)?;
            let next = p.next.expect("a step");
            let stays = p.make.any([p.call(*from, next, from_args)?, p.call(to.0, next, &to.1)?]);
            let body = p.make.implies(p.call(*from, p.this, from_args)?, stays);
            let name = "a step from the region stays in it or reaches the goal".to_owned();
            out.push(self.vc(r, p, Vc::Stay, name, body));
        }
        Ok(out)
    }

    fn ranked_pred(&mut self, r: &Ranked<'_>, of_step: bool) -> R<Pred> {
        self.pred(r.make, r.state, of_step, &r.property.locals, &r.binders)
    }

    fn vc(
        &mut self,
        r: &Ranked<'_>,
        p: Pred,
        vc: Vc,
        name: String,
        body: ir::Expr,
    ) -> ir::RankingVc {
        let full = format!("ranking of {} ({}), {name}", r.property.name, vc.label());
        let pred = self.finish(p, full, body);
        ir::RankingVc { vc, name, pred }
    }

    /// The property's region at `self`, in case `i`.
    fn here(&self, r: &Ranked<'_>, p: &Pred, cases: &[Case], i: usize) -> R<ir::Expr> {
        Ok(p.make.all([r.goal.region(p, p.this)?, selected(p, cases, i, p.this)]))
    }

    fn int(&mut self, make: Make, value: i64) -> ir::Expr {
        let ty = self.int_ty();
        make.expr(K::Int(value), ty)
    }

    fn rank(&mut self, p: &Pred, level: &Level, at: LocalId) -> ir::Expr {
        match level.rank {
            Rank::Fn(f) => {
                let ret = self.program.fns[f.index()].ret;
                p.make.expr(K::Call(f, vec![p.frame.get(at)]), ret)
            }
            Rank::Lit(v) => self.int(p.make, v),
        }
    }

    /// `ExitRep.step` for a step from a state of case `from` to one of case `to`: `NoUp`, and
    /// a step of the helper at position `d` changes the prefix of length `d + 1`.
    fn edge_rule(&mut self, r: &Ranked<'_>, p: &Pred, from: &Case, to: &Case) -> ir::Expr {
        let next = p.next.expect("a step");
        let shared = from.levels.len().min(to.levels.len());
        // Per shared position: the pairs are equal, and the successor's is no greater.
        let mut equal = Vec::new();
        let mut no_greater = Vec::new();
        for (a, b) in from.levels.iter().zip(&to.levels) {
            let (before, after) = (self.rank(p, a, p.this), self.rank(p, b, next));
            let same_rank = p.make.binary(BinOp::Eq, after.clone(), before.clone());
            let lower = p.make.binary(BinOp::Lt, after, before);
            equal.push(p.make.all([p.make.truth(a.code() == b.code()), same_rank.clone()]));
            no_greater.push(
                p.make.any([lower, p.make.all([p.make.truth(b.code() <= a.code()), same_rank])]),
            );
        }
        let prefix = |d: usize| p.make.all(equal[..d].iter().cloned());
        let mut rules = Vec::new();
        for (d, le) in no_greater.iter().enumerate() {
            rules.push(p.make.implies(prefix(d), le.clone()));
        }
        for (d, level) in from.levels.iter().enumerate() {
            let Some(helper) = level.helper.and_then(|k| r.helpers[k].as_ref()) else { continue };
            // A shorter list has no prefix of this length: it differs.
            if d >= shared {
                continue;
            }
            let steps =
                p.make.bool(K::Enabled(helper.to, vec![p.frame.get(p.this), p.frame.get(next)]));
            rules.push(p.make.implies(steps, p.make.not(prefix(d + 1))));
        }
        p.make.all(rules)
    }
}

/// One ranking of one property.
struct Ranked<'r> {
    make: Make,
    state: Ty,
    property: &'r ir::Property,
    binders: Vec<(LocalId, ir::Domain)>,
    goal: Goal,
    helpers: &'r [Option<Helper>],
}

fn guard(p: &Pred, guard: FnId, at: LocalId) -> ir::Expr {
    p.make.bool(K::Call(guard, vec![p.frame.get(at)]))
}

/// Case `i` is the first whose guard holds at `at`.
fn selected(p: &Pred, cases: &[Case], i: usize, at: LocalId) -> ir::Expr {
    let earlier = cases[..i].iter().filter_map(|c| c.guard).map(|g| p.make.not(guard(p, g, at)));
    let own = cases[i].guard.map(|g| guard(p, g, at));
    p.make.all(earlier.chain(own).collect::<Vec<_>>())
}
