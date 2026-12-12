//! Non-interference checker for `#field` ghost fields.
//!
//! Ghost fields (`struct S { #history: Seq<Event> }`) are auxiliary / specification state:
//! - Invariants, temporal properties, `spec fn`s, and ghost-field initializers/updates may freely
//!   read ghost fields.
//! - Inside `action`s, ghost state must NEVER influence observable (non-ghost) state or action
//!   enabling: guards (`require`, `require let`), control flow (`if`, `match`), choice domains
//!   (`any`, `one_of`, `random`), and non-ghost struct field values must all be ghost-free.

use std::collections::{HashMap, HashSet};

use spock_ir::{
    self as ir, ActionId, BinOp, Expr, ExprKind as K, FnId, LocalId, PathStep, Pattern, Program,
    Step, Ty, Type, TypeDefKind, TypeId,
};
use spock_syntax::{Diagnostic, Span};

use super::Lowerer;

impl<'a> Lowerer<'a> {
    /// Checks that no action lets a `#field` ghost field influence guards, control flow,
    /// choice domains, or non-ghost state fields.
    pub(super) fn check_ghost_noninterference(&self) -> Result<(), Diagnostic> {
        // Fast path: if no struct in the program declares a ghost field, nothing to check.
        let has_any_ghost = self.program.types.iter().any(|td| match &td.kind {
            TypeDefKind::Struct(fields) => fields.iter().any(ir::Field::is_ghost),
            _ => false,
        });
        if !has_any_ghost {
            return Ok(());
        }

        let fn_reads_ghost = compute_fn_reads_ghost(&self.program);
        let steps_to_ids: HashSet<ActionId> = self.steps_to.values().copied().collect();

        for (idx, action) in self.program.actions.iter().enumerate() {
            let aid = ActionId(idx as u32);
            if steps_to_ids.contains(&aid) {
                continue;
            }
            let mut tainted = HashSet::new();
            check_step(&self.program, &fn_reads_ghost, &action.body, &mut tainted)?;
        }
        Ok(())
    }
}

fn ghost_err(span: ir::Span, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg.into())
}

/// Returns `true` if `ty` is a struct containing a ghost field or contains one transitively.
fn ty_has_ghost(p: &Program, ty: Ty, seen: &mut HashSet<Ty>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    match p.ty(ty) {
        Type::Set(e) | Type::Seq(e) => ty_has_ghost(p, *e, seen),
        Type::Map(k, v) => ty_has_ghost(p, *k, seen) || ty_has_ghost(p, *v, seen),
        Type::Tuple(es) => es.iter().any(|&e| ty_has_ghost(p, e, seen)),
        Type::Def(id) => match &p.def(*id).kind {
            TypeDefKind::Struct(fields) => {
                fields.iter().any(|f| f.is_ghost() || ty_has_ghost(p, f.ty, seen))
            }
            TypeDefKind::Variant(ctors) => {
                ctors.iter().any(|c| c.fields.iter().any(|f| ty_has_ghost(p, f.ty, seen)))
            }
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
        },
        _ => false,
    }
}

fn field_is_ghost(p: &Program, ty: Ty, index: u32) -> bool {
    if let Type::Def(id) = *p.ty(ty)
        && let TypeDefKind::Struct(fields) = &p.def(id).kind
    {
        return fields.get(index as usize).is_some_and(ir::Field::is_ghost);
    }
    false
}

fn struct_fields_of(p: &Program, id: TypeId) -> Option<&[ir::Field]> {
    match &p.def(id).kind {
        TypeDefKind::Struct(fields) => Some(fields),
        _ => None,
    }
}

/// Computes the fixed-point set of `FnId`s whose bodies read a ghost field (directly, via
/// destructuring, via equality on a ghost-bearing struct, or by calling another ghost-reading fn).
fn compute_fn_reads_ghost(p: &Program) -> HashSet<FnId> {
    let mut direct: HashSet<FnId> = HashSet::new();
    let mut callees: HashMap<FnId, Vec<FnId>> = HashMap::new();

    for (i, f) in p.fns.iter().enumerate() {
        let fid = FnId(i as u32);
        let mut reads = false;
        let mut calls = Vec::new();
        scan_fn_expr(p, &f.body, &mut reads, &mut calls);
        if reads {
            direct.insert(fid);
        }
        callees.insert(fid, calls);
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (&fid, cs) in &callees {
            if !direct.contains(&fid) && cs.iter().any(|c| direct.contains(c)) {
                direct.insert(fid);
                changed = true;
            }
        }
    }
    direct
}

fn scan_fn_expr(p: &Program, e: &Expr, reads: &mut bool, calls: &mut Vec<FnId>) {
    e.visit(&mut |sub| match &sub.kind {
        K::Field(base, idx) => {
            if field_is_ghost(p, base.ty, *idx) {
                *reads = true;
            }
        }
        K::Call(fid, _) => calls.push(*fid),
        K::Binary(BinOp::Eq | BinOp::Ne, lhs, _) => {
            if ty_has_ghost(p, lhs.ty, &mut HashSet::new()) {
                *reads = true;
            }
        }
        K::Match { arms, .. } => {
            for (pat, _) in arms {
                if pattern_reads_ghost(p, pat) {
                    *reads = true;
                }
            }
        }
        _ => {}
    });
}

fn pattern_reads_ghost(p: &Program, pat: &Pattern) -> bool {
    match pat {
        Pattern::Struct(id, subs) => {
            if let Some(fields) = struct_fields_of(p, *id) {
                for (f, sub) in fields.iter().zip(subs.iter()) {
                    if f.is_ghost() && !matches!(sub, Pattern::Wild) {
                        return true;
                    }
                    if pattern_reads_ghost(p, sub) {
                        return true;
                    }
                }
            }
            false
        }
        Pattern::Ctor(_, _, subs) | Pattern::Tuple(subs) | Pattern::Or(subs) => {
            subs.iter().any(|s| pattern_reads_ghost(p, s))
        }
        _ => false,
    }
}

/// Collects locals bound inside ghost fields of a struct pattern (so they are marked tainted).
fn collect_pattern_ghost_bindings(
    p: &Program,
    pat: &Pattern,
    in_ghost: bool,
    out: &mut HashSet<LocalId>,
) {
    match pat {
        Pattern::Bind(lid) => {
            if in_ghost {
                out.insert(*lid);
            }
        }
        Pattern::Struct(id, subs) => {
            if let Some(fields) = struct_fields_of(p, *id) {
                for (f, sub) in fields.iter().zip(subs.iter()) {
                    collect_pattern_ghost_bindings(p, sub, in_ghost || f.is_ghost(), out);
                }
            }
        }
        Pattern::Ctor(_, _, subs) | Pattern::Tuple(subs) | Pattern::Or(subs) => {
            for s in subs {
                collect_pattern_ghost_bindings(p, s, in_ghost, out);
            }
        }
        _ => {}
    }
}

/// Returns `true` if evaluating `e` depends on any ghost field (given currently `tainted` locals).
///
/// Crucially, constructing or updating a struct's own `#ghost` fields does NOT mark the resulting
/// struct value tainted as a whole — only its non-ghost fields must stay ghost-free, while any
/// subsequent read of `s.#ghost` is inherently tainted by `field_is_ghost`.
fn expr_is_tainted(
    p: &Program,
    fn_reads_ghost: &HashSet<FnId>,
    e: &Expr,
    tainted: &HashSet<LocalId>,
) -> bool {
    match &e.kind {
        K::Bool(_)
        | K::Int(_)
        | K::BitVec(_)
        | K::Float(_)
        | K::Char(_)
        | K::Str(_)
        | K::Atom(_, _)
        | K::Const(_) => false,
        K::Local(lid) => tainted.contains(lid),
        K::Field(base, idx) => {
            field_is_ghost(p, base.ty, *idx) || expr_is_tainted(p, fn_reads_ghost, base, tainted)
        }
        K::Component(base, _) | K::Unary(_, base) => {
            expr_is_tainted(p, fn_reads_ghost, base, tainted)
        }
        K::Index(a, b) => {
            expr_is_tainted(p, fn_reads_ghost, a, tainted)
                || expr_is_tainted(p, fn_reads_ghost, b, tainted)
        }
        K::Binary(op, a, b) => {
            if matches!(op, BinOp::Eq | BinOp::Ne) && ty_has_ghost(p, a.ty, &mut HashSet::new()) {
                return true;
            }
            expr_is_tainted(p, fn_reads_ghost, a, tainted)
                || expr_is_tainted(p, fn_reads_ghost, b, tainted)
        }
        K::Tuple(xs)
        | K::Set(xs)
        | K::Seq(xs)
        | K::Ctor(_, _, xs)
        | K::Builtin(_, xs)
        | K::Enabled(_, xs) => xs.iter().any(|x| expr_is_tainted(p, fn_reads_ghost, x, tainted)),
        K::Struct(id, field_exprs) => {
            // Only non-ghost fields can taint the observable part of a struct value.
            let Some(fields) = struct_fields_of(p, *id) else {
                return field_exprs.iter().any(|x| expr_is_tainted(p, fn_reads_ghost, x, tainted));
            };
            fields
                .iter()
                .zip(field_exprs.iter())
                .any(|(f, fe)| !f.is_ghost() && expr_is_tainted(p, fn_reads_ghost, fe, tainted))
        }
        K::Update { base, updates } => {
            if expr_is_tainted(p, fn_reads_ghost, base, tainted) {
                return true;
            }
            for (steps, val) in updates {
                let targets_ghost = matches!(
                    steps.first(),
                    Some(PathStep::Field(idx)) if field_is_ghost(p, base.ty, *idx)
                );
                // Index expressions in path steps are always observable unless under a ghost field.
                if !targets_ghost {
                    for step in steps {
                        if let PathStep::Index(idx) = step
                            && expr_is_tainted(p, fn_reads_ghost, idx, tainted)
                        {
                            return true;
                        }
                    }
                    if expr_is_tainted(p, fn_reads_ghost, val, tainted) {
                        return true;
                    }
                }
            }
            false
        }
        K::Map(ps) => ps.iter().any(|(k, v)| {
            expr_is_tainted(p, fn_reads_ghost, k, tainted)
                || expr_is_tainted(p, fn_reads_ghost, v, tainted)
        }),
        K::Call(fid, args) => {
            fn_reads_ghost.contains(fid)
                || args.iter().any(|a| expr_is_tainted(p, fn_reads_ghost, a, tainted))
        }
        K::If { cond, then, otherwise } => {
            expr_is_tainted(p, fn_reads_ghost, cond, tainted)
                || expr_is_tainted(p, fn_reads_ghost, then, tainted)
                || expr_is_tainted(p, fn_reads_ghost, otherwise, tainted)
        }
        K::Let { local, value, body } => {
            let mut next = tainted.clone();
            if expr_is_tainted(p, fn_reads_ghost, value, tainted) {
                next.insert(*local);
            }
            expr_is_tainted(p, fn_reads_ghost, body, &next)
        }
        K::Match { scrutinee, arms } => {
            if expr_is_tainted(p, fn_reads_ghost, scrutinee, tainted) {
                return true;
            }
            for (pat, body) in arms {
                if pattern_reads_ghost(p, pat) {
                    return true;
                }
                let mut next = tainted.clone();
                collect_pattern_ghost_bindings(p, pat, false, &mut next);
                if expr_is_tainted(p, fn_reads_ghost, body, &next) {
                    return true;
                }
            }
            false
        }
        K::Quant { binders, body, .. } => {
            binders.iter().any(|(_, d)| domain_is_tainted(p, fn_reads_ghost, d, tainted))
                || expr_is_tainted(p, fn_reads_ghost, body, tainted)
        }
        K::Choose { domain, body, .. } => {
            domain_is_tainted(p, fn_reads_ghost, domain, tainted)
                || expr_is_tainted(p, fn_reads_ghost, body, tainted)
        }
        K::SetOf { binders, filter, value } => {
            binders.iter().any(|(_, d)| domain_is_tainted(p, fn_reads_ghost, d, tainted))
                || filter.as_deref().is_some_and(|f| expr_is_tainted(p, fn_reads_ghost, f, tainted))
                || expr_is_tainted(p, fn_reads_ghost, value, tainted)
        }
        K::MapOf { domain, value, .. } => {
            domain_is_tainted(p, fn_reads_ghost, domain, tainted)
                || expr_is_tainted(p, fn_reads_ghost, value, tainted)
        }
        K::SeqOf { binders, filter, value } => {
            binders.iter().any(|(_, d)| domain_is_tainted(p, fn_reads_ghost, d, tainted))
                || filter.as_deref().is_some_and(|f| expr_is_tainted(p, fn_reads_ghost, f, tainted))
                || expr_is_tainted(p, fn_reads_ghost, value, tainted)
        }
        K::SumOf { binders, value } => {
            binders.iter().any(|(_, d)| domain_is_tainted(p, fn_reads_ghost, d, tainted))
                || expr_is_tainted(p, fn_reads_ghost, value, tainted)
        }
    }
}

fn domain_is_tainted(
    p: &Program,
    fn_reads_ghost: &HashSet<FnId>,
    d: &ir::Domain,
    tainted: &HashSet<LocalId>,
) -> bool {
    match d {
        ir::Domain::Set(e) | ir::Domain::Seq(e) => expr_is_tainted(p, fn_reads_ghost, e, tainted),
        ir::Domain::Type(_) => false,
    }
}

/// Checks a state-producing expression in `Step::Return(expr)`:
/// - Non-ghost fields of returned structs/updates must NOT depend on ghost state.
/// - Ghost fields (`#field`) MAY freely read both non-ghost and ghost state.
/// - Branch conditions (`if`, `match`) deciding the returned state must NOT depend on ghost state.
fn check_return_expr(
    p: &Program,
    fn_reads_ghost: &HashSet<FnId>,
    e: &Expr,
    tainted: &HashSet<LocalId>,
) -> Result<(), Diagnostic> {
    match &e.kind {
        K::Struct(id, field_exprs) => {
            if let Some(fields) = struct_fields_of(p, *id) {
                for (f, fe) in fields.iter().zip(field_exprs.iter()) {
                    if !f.is_ghost() && expr_is_tainted(p, fn_reads_ghost, fe, tainted) {
                        return Err(ghost_err(
                            fe.span,
                            format!(
                                "non-ghost field `{}` cannot depend on a ghost `#field`",
                                f.name
                            ),
                        ));
                    }
                }
            }
            Ok(())
        }
        K::Update { base, updates } => {
            check_return_expr(p, fn_reads_ghost, base, tainted)?;
            for (steps, val) in updates {
                let targets_ghost = matches!(
                    steps.first(),
                    Some(PathStep::Field(idx)) if field_is_ghost(p, base.ty, *idx)
                );
                if !targets_ghost {
                    for step in steps {
                        if let PathStep::Index(idx) = step
                            && expr_is_tainted(p, fn_reads_ghost, idx, tainted)
                        {
                            return Err(ghost_err(
                                idx.span,
                                "index expression of a non-ghost field update cannot depend on a ghost `#field`",
                            ));
                        }
                    }
                    if expr_is_tainted(p, fn_reads_ghost, val, tainted) {
                        return Err(ghost_err(
                            val.span,
                            "non-ghost field update cannot depend on a ghost `#field`",
                        ));
                    }
                }
            }
            Ok(())
        }
        K::Let { local, value, body } => {
            let mut next = tainted.clone();
            if expr_is_tainted(p, fn_reads_ghost, value, tainted) {
                next.insert(*local);
            }
            check_return_expr(p, fn_reads_ghost, body, &next)
        }
        K::If { cond, then, otherwise } => {
            if expr_is_tainted(p, fn_reads_ghost, cond, tainted) {
                return Err(ghost_err(
                    cond.span,
                    "action `if` condition cannot depend on a ghost `#field`",
                ));
            }
            check_return_expr(p, fn_reads_ghost, then, tainted)?;
            check_return_expr(p, fn_reads_ghost, otherwise, tainted)
        }
        K::Match { scrutinee, arms } => {
            if expr_is_tainted(p, fn_reads_ghost, scrutinee, tainted) {
                return Err(ghost_err(
                    scrutinee.span,
                    "action `match` scrutinee cannot depend on a ghost `#field`",
                ));
            }
            for (pat, body) in arms {
                if pattern_reads_ghost(p, pat) {
                    return Err(ghost_err(
                        body.span,
                        "action `match` pattern cannot inspect a ghost `#field`",
                    ));
                }
                let mut next = tainted.clone();
                collect_pattern_ghost_bindings(p, pat, false, &mut next);
                check_return_expr(p, fn_reads_ghost, body, &next)?;
            }
            Ok(())
        }
        _ => {
            if expr_is_tainted(p, fn_reads_ghost, e, tainted) {
                return Err(ghost_err(e.span, "action result cannot depend on a ghost `#field`"));
            }
            Ok(())
        }
    }
}

fn check_step(
    p: &Program,
    fn_reads_ghost: &HashSet<FnId>,
    step: &Step,
    tainted: &mut HashSet<LocalId>,
) -> Result<(), Diagnostic> {
    match step {
        Step::Yield(e) => check_return_expr(p, fn_reads_ghost, e, tainted),
        Step::Stop => Ok(()),
        Step::Let { local, value, then } => {
            let was_tainted = tainted.contains(local);
            if expr_is_tainted(p, fn_reads_ghost, value, tainted) {
                tainted.insert(*local);
            }
            let res = check_step(p, fn_reads_ghost, then, tainted);
            if !was_tainted {
                tainted.remove(local);
            }
            res
        }
        Step::OneOf { domain, then, .. } => {
            if domain_is_tainted(p, fn_reads_ghost, domain, tainted) {
                return Err(ghost_err(
                    step_span(then),
                    "action `any` / `one_of` domain cannot depend on a ghost `#field`",
                ));
            }
            check_step(p, fn_reads_ghost, then, tainted)
        }
        Step::Any(arms) => {
            for arm in arms {
                check_step(p, fn_reads_ghost, arm, tainted)?;
            }
            Ok(())
        }
        Step::If { cond, then, otherwise } => {
            if expr_is_tainted(p, fn_reads_ghost, cond, tainted) {
                return Err(ghost_err(
                    cond.span,
                    "action guard or `if` condition cannot depend on a ghost `#field`",
                ));
            }
            check_step(p, fn_reads_ghost, then, tainted)?;
            check_step(p, fn_reads_ghost, otherwise, tainted)
        }
        Step::Match { scrutinee, arms } => {
            if expr_is_tainted(p, fn_reads_ghost, scrutinee, tainted) {
                return Err(ghost_err(
                    scrutinee.span,
                    "action `match` / `require let` scrutinee cannot depend on a ghost `#field`",
                ));
            }
            for (pat, arm) in arms {
                if pattern_reads_ghost(p, pat) {
                    return Err(ghost_err(
                        scrutinee.span,
                        "action `match` / `require let` pattern cannot inspect a ghost `#field`",
                    ));
                }
                check_step(p, fn_reads_ghost, arm, tainted)?;
            }
            Ok(())
        }
        Step::Bind { args, then, .. } => {
            for a in args {
                if expr_is_tainted(p, fn_reads_ghost, a, tainted) {
                    return Err(ghost_err(
                        a.span,
                        "action call argument cannot depend on a ghost `#field`",
                    ));
                }
            }
            check_step(p, fn_reads_ghost, then, tainted)
        }
        Step::Random { domain, outcome, .. } => {
            if domain_is_tainted(p, fn_reads_ghost, domain, tainted) {
                return Err(ghost_err(
                    outcome.span,
                    "action `random` domain cannot depend on a ghost `#field`",
                ));
            }
            check_return_expr(p, fn_reads_ghost, outcome, tainted)
        }
    }
}

fn step_span(step: &Step) -> ir::Span {
    match step {
        Step::Yield(e) => e.span,
        Step::Stop => ir::Span::default(),
        Step::Let { value, .. } => value.span,
        Step::OneOf { then, .. } => step_span(then),
        Step::Any(arms) => arms.first().map_or_else(ir::Span::default, step_span),
        Step::If { cond, .. } => cond.span,
        Step::Match { scrutinee, .. } => scrutinee.span,
        Step::Bind { args, then, .. } => args.first().map_or_else(|| step_span(then), |a| a.span),
        Step::Random { outcome, .. } => outcome.span,
    }
}
