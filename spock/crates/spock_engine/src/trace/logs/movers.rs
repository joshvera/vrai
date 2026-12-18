//! Sufficient conditions for taking one topological order (#384). A ready event
//! can move left across every event that might precede it on another log. Check
//! whole logs: commuting with today's heads says nothing about tomorrow's.
//!
//! Equal observations of the same transition relation give the same state set
//! at each depth, even with nondeterminism. Otherwise accept only independent
//! deterministic field updates. Then every cut has at most the initial number
//! of states. In either case the largest retained state set times the number
//! of possible cuts bounds the width of every full breadth-first layer.

use rustc_hash::{FxHashMap, FxHashSet};
use spock_ir::{Action, BinOp, Expr, ExprKind, LocalId, Logs, PathStep, Program, Seen, Step, Type};

/// Return a conservative cut bound, or decline reduction.
pub(super) fn bound(p: &Program, logs: &Logs) -> Option<usize> {
    let m = &p.model;
    if !logs.probes.is_empty()
        || !m.invariants.is_empty()
        || !m.step_properties.is_empty()
        || !m.properties.is_empty()
        || !m.hidden.is_empty()
        || !m.constraints.is_empty()
        || !m.step_constraints.is_empty()
        || p.has_unreduced_hooks()
        || logs.logs.iter().any(|l| l.trace.mapped.is_some())
        || logs.logs.iter().filter(|l| l.trace.events.len() > 1).count() < 2
    {
        return None;
    }
    let cuts = logs.logs.iter().try_fold(1usize, |n, log| n.checked_mul(log.trace.events.len()))?;
    // Event equality includes all observations and even the diagnostic line.
    let mut events = logs.logs.iter().flat_map(|l| l.trace.events.iter().skip(1));
    let first = events.next()?;
    if events.all(|e| e == first) || independent(p, logs).is_some() { Some(cuts) } else { None }
}

#[derive(Default)]
struct Access {
    read: FxHashSet<u32>,
    written: FxHashSet<u32>,
}

fn is_self(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Local(LocalId(0)))
}

impl Access {
    // A closed fragment: no arithmetic, indexing, calls or other partial operations.
    fn value(&mut self, e: &Expr) -> Option<()> {
        match &e.kind {
            ExprKind::Bool(_) | ExprKind::Int(_) => {}
            ExprKind::Field(base, i) if is_self(base) => {
                self.read.insert(*i);
            }
            _ => return None,
        }
        Some(())
    }

    fn of(action: &Action) -> Option<Self> {
        if action.params != 1 || action.op.is_some() {
            return None;
        }
        let mut access = Self::default();
        let mut step = &action.body;
        while let Step::If { cond, then, otherwise } = step {
            let ExprKind::Binary(BinOp::Eq | BinOp::Ne, a, b) = &cond.kind else { return None };
            if !matches!(**otherwise, Step::Stop) {
                return None;
            }
            access.value(a)?;
            access.value(b)?;
            step = then;
        }
        let Step::Yield(result) = step else { return None };
        let ExprKind::Update { base, updates } = &result.kind else { return None };
        if !is_self(base) {
            return None;
        }
        for (path, value) in updates {
            let [PathStep::Field(i)] = path.as_slice() else { return None };
            access.written.insert(*i);
            access.value(value)?;
        }
        Some(access)
    }
}

fn independent(p: &Program, logs: &Logs) -> Option<()> {
    if p.state_fields()
        .iter()
        .any(|f| f.is_ghost() || !matches!(p.ty(f.ty), Type::Bool | Type::Int))
    {
        return None;
    }
    // Certify every arm, including unlogged ones. Running next must not hide
    // an evaluation error on a prefix omitted by the reduced search.
    let Step::Any(arms) = &p.actions.get(p.model.next.index())?.body else { return None };
    let mut actions = FxHashMap::default();
    for arm in arms {
        let Step::Bind { action, args, local, then } = arm else { return None };
        let [arg] = args.as_slice() else { return None };
        let Step::Yield(result) = then.as_ref() else { return None };
        if !is_self(arg) || result.kind != ExprKind::Local(*local) {
            return None;
        }
        actions.insert(*action, Access::of(p.actions.get(action.index())?)?);
    }

    let mut prior = Access::default();
    for log in &logs.logs {
        let mut here = Access::default();
        for event in log.trace.events.iter().skip(1) {
            let (id, args) = event.action.as_ref()?;
            if !args.is_empty()
                || event.stutter
                || event.ops.is_some()
                || !event.derived.is_unknown()
            {
                return None;
            }
            let access = actions.get(id)?;
            here.read.extend(&access.read);
            here.written.extend(&access.written);
            // The log observes the post-state, even fields the action never reads.
            match &event.state {
                Seen::Unknown => {}
                Seen::Fields(fields) => {
                    for (i, field) in fields.iter().enumerate() {
                        if !field.is_unknown() {
                            here.read.insert(u32::try_from(i).ok()?);
                        }
                    }
                }
                _ => return None,
            }
        }
        if !here.written.is_disjoint(&prior.written)
            || !here.written.is_disjoint(&prior.read)
            || !here.read.is_disjoint(&prior.written)
        {
            return None;
        }
        prior.read.extend(here.read);
        prior.written.extend(here.written);
    }
    Some(())
}
