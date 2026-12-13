//! Recover typed operations in both arms, then add guards postorder to one clone.
use crate::Result;
use serde::Serialize;
use spock_ir::{
    BinOp, Builtin, Domain, Expr, ExprKind as E, Local, LocalId, PathStep, Program, Span, Step, Temporal, Ty,
    Type, TypeDefKind,
};

#[derive(Default, Serialize, Debug, PartialEq, Eq)]
pub struct Sites {
    pub map_index: usize,
    pub map_update: usize,
    pub seq_len: usize,
    pub seq_index: usize,
    pub set_card: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Recover,
    Guard,
}

pub fn programs(original: &Program) -> Result<(Program, Program, Sites)> {
    let (plain, _) = walk(original, Phase::Recover)?;
    let (guarded, sites) = walk(&plain, Phase::Guard)?;
    Ok((plain, guarded, sites))
}

fn walk(original: &Program, phase: Phase) -> Result<(Program, Sites)> {
    let mut p = original.clone();
    let mut pass = Pass { phase, types: original.clone(), sites: Sites::default() };
    for c in &mut p.consts {
        if let Some(e) = &mut c.value {
            pass.expr(e, &mut c.locals)?;
        }
    }
    for f in &mut p.fns {
        pass.expr(&mut f.body, &mut f.locals)?;
    }
    for a in &mut p.actions {
        pass.step(&mut a.body, &mut a.locals)?;
    }
    for prop in &mut p.model.properties {
        pass.temporal(&mut prop.formula, &mut prop.locals)?;
    }
    for fair in
        p.model.fairness.iter_mut().chain(p.model.refinements.iter_mut().flat_map(|r| &mut r.fairness))
    {
        pass.binders(&mut fair.binders, &mut fair.locals)?;
        pass.args(&mut fair.args, &mut fair.locals)?;
    }
    p.tys = std::mem::take(&mut pass.types.tys);
    p.validate()?;
    Ok((p, pass.sites))
}

struct Pass {
    phase: Phase,
    types: Program,
    sites: Sites,
}
type Frame = Vec<Local>;

fn allocate(frame: &mut Frame, ty: Ty, span: Span) -> Result<LocalId> {
    let id = LocalId(frame.len().try_into()?);
    frame.push(Local { name: format!("$guard{}", id.0), ty, span });
    Ok(id)
}

fn fresh(frame: &mut Frame, value: &Expr) -> Result<Expr> {
    let id = allocate(frame, value.ty, value.span)?;
    Ok(Expr { kind: E::Local(id), ty: value.ty, span: value.span })
}

fn bind(temp: Expr, value: Expr, body: Expr) -> Result<Expr> {
    let E::Local(local) = temp.kind else { return Err("expected temporary".into()) };
    Ok(Expr {
        ty: body.ty,
        span: body.span,
        kind: E::Let { local, value: Box::new(value), body: Box::new(body) },
    })
}

fn binary_guard(x: &mut Expr, op: BinOp, empty: E) {
    let right = Expr { kind: empty, ty: x.ty, span: x.span };
    x.kind = E::Binary(op, Box::new(x.clone()), Box::new(right));
}

impl Pass {
    // Lower.lean guardMap: the tuple is strict and its first component is the result.
    fn map(
        &mut self,
        frame: &mut Frame,
        m: Expr,
        span: Span,
        op: impl FnOnce(&mut Self, &mut Frame, Expr) -> Result<Expr>,
    ) -> Result<Expr> {
        let Type::Map(key, _) = *self.types.ty(m.ty) else { return Err("expected map".into()) };
        let d = fresh(frame, &m)?;
        let result = op(self, frame, d.clone())?;
        let ty = result.ty;
        let keys = Expr {
            ty: self.types.intern(Type::Set(key)),
            span,
            kind: E::Builtin(Builtin::Keys, vec![d.clone()]),
        };
        let tuple = Expr {
            ty: self.types.intern(Type::Tuple(vec![ty, keys.ty])),
            span,
            kind: E::Tuple(vec![result, keys]),
        };
        bind(d, m, Expr { ty, span, kind: E::Component(Box::new(tuple), 0) })
    }

    fn index(&mut self, frame: &mut Frame, mut base: Expr, key: Expr, ty: Ty, span: Span) -> Result<Expr> {
        let read = |b| Expr { kind: E::Index(Box::new(b), Box::new(key)), ty, span };
        match self.types.ty(base.ty) {
            Type::Map(..) => {
                self.sites.map_index += 1;
                self.map(frame, base, span, |_, _, d| Ok(read(d)))
            }
            Type::Seq(_) => {
                self.sites.seq_index += 1;
                binary_guard(&mut base, BinOp::Concat, E::Seq(vec![]));
                Ok(read(base))
            }
            _ => Err("unexpected index type".into()),
        }
    }

    // lower.rs::update fuses field/index paths and successive writes. Recover
    // the map operand at each level, reading the result of all previous writes.
    fn write(
        &mut self,
        frame: &mut Frame,
        base: Expr,
        path: &[PathStep],
        value: Expr,
        span: Span,
    ) -> Result<Expr> {
        let Some((step, rest)) = path.split_first() else { return Err("empty update".into()) };
        let ty = base.ty;
        let update = |b, v| Expr {
            ty,
            span,
            kind: E::Update { base: Box::new(b), updates: vec![(vec![step.clone()], v)] },
        };
        let body = |pass: &mut Self, frame: &mut Frame, d: Expr| -> Result<Expr> {
            if rest.is_empty() {
                return Ok(update(d, value));
            }
            let child = match (step, pass.types.ty(ty)) {
                (PathStep::Field(i), Type::Def(id)) => {
                    let TypeDefKind::Struct(fields) = &pass.types.def(*id).kind else {
                        return Err("expected struct".into());
                    };
                    Expr {
                        kind: E::Field(Box::new(d.clone()), *i),
                        ty: fields.get(*i as usize).ok_or("field")?.ty,
                        span,
                    }
                }
                (PathStep::Component(i), Type::Tuple(ts)) => Expr {
                    kind: E::Component(Box::new(d.clone()), *i),
                    ty: *ts.get(*i as usize).ok_or("component")?,
                    span,
                },
                (PathStep::Index(k), Type::Map(_, t) | Type::Seq(t)) => {
                    // Both the recovered read and the write use this key.
                    let key = fresh(frame, k)?;
                    let child = pass.index(frame, d.clone(), key.clone(), *t, span)?;
                    let inner = pass.write(frame, child, rest, value, span)?;
                    let outer = Expr {
                        ty,
                        span,
                        kind: E::Update {
                            base: Box::new(d),
                            updates: vec![(vec![PathStep::Index(key.clone())], inner)],
                        },
                    };
                    return bind(key, k.clone(), outer);
                }
                _ => return Err("invalid update path".into()),
            };
            Ok(update(d, pass.write(frame, child, rest, value, span)?))
        };
        if matches!(self.types.ty(ty), Type::Seq(_)) {
            return Err("unrecovered sequence update".into());
        }
        if matches!(self.types.ty(ty), Type::Map(..)) {
            self.sites.map_update += 1;
            self.map(frame, base, span, body)
        } else if rest.is_empty() || matches!(base.kind, E::Local(_)) {
            body(self, frame, base)
        } else {
            let d = fresh(frame, &base)?;
            bind(d.clone(), base, body(self, frame, d)?)
        }
    }

    // Surface/Tr/Cx.lean seqElems. Bind the receiver once. The length guard
    // belongs outside the comprehension and the index guard inside it.
    fn elements(&mut self, f: &mut Frame, seq: Expr, ty: Ty, span: Span) -> Result<Expr> {
        let Type::Seq(item) = *self.types.ty(seq.ty) else { return Err("elements receiver".into()) };
        let int = self.types.intern(Type::Int);
        let bool_ty = self.types.intern(Type::Bool);
        let range = self.types.intern(Type::Set(int));
        let one = Expr { ty: int, span, kind: E::Int(1) };
        let a = fresh(f, &seq)?;
        let i = fresh(f, &one)?;
        let E::Local(id) = i.kind else { return Err("expected index local".into()) };
        let len = Expr { ty: int, span, kind: E::Builtin(Builtin::Len, vec![a.clone()]) };
        let domain = Expr { ty: range, span, kind: E::Builtin(Builtin::RangeSet, vec![one.clone(), len]) };
        let key = Expr { ty: int, span, kind: E::Binary(BinOp::Sub, Box::new(i), Box::new(one)) };
        let value = Expr { ty: item, span, kind: E::Index(Box::new(a.clone()), Box::new(key)) };
        let kind = E::SetOf {
            binders: vec![(id, Domain::Set(domain))],
            filter: Some(Box::new(Expr { ty: bool_ty, span, kind: E::Bool(true) })),
            value: Box::new(value),
        };
        bind(a, seq, Expr { kind, ty, span })
    }

    fn expr(&mut self, e: &mut Expr, f: &mut Frame) -> Result<()> {
        match &mut e.kind {
            E::Bool(_) | E::Int(_) | E::Atom(..) | E::Const(_) | E::Local(_) | E::BitVec(_) => {}
            E::Field(a, _) | E::Component(a, _) | E::Unary(_, a) => self.expr(a, f)?,
            // lower.rs gives all three generated nodes the method span.
            // A written len() == 0 has separate spans. Tr/Expr.lean:931-945
            // uses equality for sets/maps, but length for sequences.
            E::Binary(BinOp::Eq, a, b)
                if a.span == e.span
                    && b.span == e.span
                    && matches!(b.kind, E::Int(0))
                    && matches!(a.kind, E::Builtin(Builtin::Len, _)) =>
            {
                let E::Builtin(_, args) = &mut a.kind else { return Err("expected len".into()) };
                let [x] = args.as_mut_slice() else { return Err("is_empty arity".into()) };
                if matches!(self.types.ty(x.ty), Type::Seq(_)) {
                    self.expr(a, f)?;
                } else {
                    self.expr(x, f)?;
                }
            }
            E::Binary(_, a, b) | E::Let { value: a, body: b, .. } => {
                self.expr(a, f)?;
                self.expr(b, f)?;
            }
            E::Index(a, b) => {
                self.expr(a, f)?;
                self.expr(b, f)?;
                if self.phase == Phase::Guard {
                    *e = self.index(f, *a.clone(), *b.clone(), e.ty, e.span)?;
                }
            }
            E::Builtin(Builtin::Elements, args) => {
                let [seq] = args.as_mut_slice() else { return Err("elements arity".into()) };
                self.expr(seq, f)?;
                *e = self.elements(f, seq.clone(), e.ty, e.span)?;
            }
            E::Builtin(Builtin::Len, args) => {
                let [x] = args.as_mut_slice() else { return Err("len arity".into()) };
                self.expr(x, f)?;
                if self.phase == Phase::Recover {
                    // Map length is the cardinality of the domain.
                    if let Type::Map(k, _) = *self.types.ty(x.ty) {
                        *x = Expr {
                            ty: self.types.intern(Type::Set(k)),
                            span: e.span,
                            kind: E::Builtin(Builtin::Keys, vec![x.clone()]),
                        };
                    }
                    return Ok(());
                }
                match self.types.ty(x.ty) {
                    Type::Seq(_) => {
                        self.sites.seq_len += 1;
                        binary_guard(x, BinOp::Concat, E::Seq(vec![]));
                    }
                    Type::Set(_) => {
                        self.sites.set_card += 1;
                        binary_guard(x, BinOp::Diff, E::Set(vec![]));
                    }
                    _ => return Err("unexpected len type".into()),
                }
            }
            E::Builtin(Builtin::Remove, _) => return Err("unrecovered map removal".into()),
            E::Builtin(_, a)
            | E::Call(_, a)
            | E::Struct(_, a)
            | E::Ctor(_, _, a)
            | E::Tuple(a)
            | E::Set(a)
            | E::Seq(a)
            | E::Enabled(_, a) => self.args(a, f)?,
            E::If { cond, then, otherwise } => {
                self.expr(cond, f)?;
                self.expr(then, f)?;
                self.expr(otherwise, f)?;
            }
            E::Match { scrutinee, arms } => {
                self.expr(scrutinee, f)?;
                for (_, a) in arms {
                    self.expr(a, f)?;
                }
            }
            E::Map(pairs) => {
                if !pairs.is_empty() && matches!(self.types.ty(e.ty), Type::Map(..)) {
                    return Err("unrecovered nonempty map literal".into());
                }
                for (k, v) in pairs {
                    self.expr(k, f)?;
                    self.expr(v, f)?;
                }
            }
            E::Update { base, updates } => {
                self.expr(base, f)?;
                let mut indexed = false;
                for (path, v) in &mut *updates {
                    for step in path {
                        if let PathStep::Index(k) = step {
                            self.expr(k, f)?;
                            indexed = true;
                        }
                    }
                    self.expr(v, f)?;
                }
                if self.phase == Phase::Recover {
                    return Ok(());
                }
                // Preserve the engine's single record update for disjoint fields.
                // Consecutive writes to one field form a chain on that field.
                if indexed
                    && matches!(base.kind, E::Local(_))
                    && let Type::Def(id) = *self.types.ty(base.ty)
                    && updates.iter().all(|(path, _)| matches!(path.first(), Some(PathStep::Field(_))))
                {
                    let mut grouped: Vec<(Vec<PathStep>, Expr)> = vec![];
                    for (path, v) in std::mem::take(updates) {
                        let Some((PathStep::Field(i), tail)) = path.split_first() else {
                            return Err("field".into());
                        };
                        let field = vec![PathStep::Field(*i)];
                        let old = if grouped.last().is_some_and(|(p, _)| *p == field) {
                            grouped.pop().ok_or("missing field")?.1
                        } else {
                            if grouped.iter().any(|(p, _)| *p == field) {
                                return Err("interleaved field writes".into());
                            }
                            let TypeDefKind::Struct(fields) = &self.types.def(id).kind else {
                                return Err("expected struct".into());
                            };
                            Expr {
                                kind: E::Field(base.clone(), *i),
                                ty: fields.get(*i as usize).ok_or("field")?.ty,
                                span: e.span,
                            }
                        };
                        let new = if tail.is_empty() { v } else { self.write(f, old, tail, v, e.span)? };
                        grouped.push((field, new));
                    }
                    *updates = grouped;
                } else if indexed {
                    let mut result = *base.clone();
                    for (path, v) in std::mem::take(updates) {
                        result = self.write(f, result, &path, v, e.span)?;
                    }
                    *e = result;
                }
            }
            E::Quant { binders, body: value, .. } | E::SumOf { binders, value } => {
                self.binders(binders, f)?;
                self.expr(value, f)?;
            }
            E::SeqOf { binders, filter, value } | E::SetOf { binders, filter, value } => {
                self.binders(binders, f)?;
                if let Some(x) = filter {
                    self.expr(x, f)?;
                }
                self.expr(value, f)?;
            }
            E::Choose { domain, body: value, .. } | E::MapOf { domain, value, .. } => {
                self.domain(domain, f)?;
                self.expr(value, f)?;
            }
        }
        Ok(())
    }

    fn args(&mut self, args: &mut [Expr], f: &mut Frame) -> Result<()> {
        for a in args {
            self.expr(a, f)?;
        }
        Ok(())
    }
    fn domain(&mut self, d: &mut Domain, f: &mut Frame) -> Result<()> {
        if let Some(x) = d.expr_mut() {
            self.expr(x, f)?;
        }
        Ok(())
    }
    fn binders(&mut self, bs: &mut [(LocalId, Domain)], f: &mut Frame) -> Result<()> {
        for (_, d) in bs {
            self.domain(d, f)?;
        }
        Ok(())
    }

    // Tr/Cx.closedElems evaluates in an empty environment. Resolve model
    // constants but never substitute an action-local let, even a literal one.
    fn resolve<'a>(&'a self, mut e: &'a Expr) -> Option<&'a Expr> {
        while let E::Const(id) = e.kind {
            e = self.types.consts.get(id.index())?.value.as_ref()?;
        }
        Some(e)
    }

    fn closed_int(&self, e: &Expr) -> Option<i64> {
        match &self.resolve(e)?.kind {
            E::Int(n) => Some(*n),
            E::Unary(spock_ir::UnOp::Neg, a) => self.closed_int(a)?.checked_neg(),
            E::Binary(op, a, b) => {
                let (x, y) = (self.closed_int(a)?, self.closed_int(b)?);
                match op {
                    BinOp::Add => x.checked_add(y),
                    BinOp::Sub => x.checked_sub(y),
                    BinOp::Mul => x.checked_mul(y),
                    BinOp::Div => x.checked_div(y),
                    BinOp::Rem => x.checked_rem(y),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    // Quote the panel's closed domains as literal keys in canonical set order.
    fn closed_keys(&self, domain: &Expr) -> Option<Vec<Expr>> {
        let Type::Set(ty) = *self.types.ty(domain.ty) else { return None };
        let literal = |kind| Expr { kind, ty, span: domain.span };
        match &self.resolve(domain)?.kind {
            E::Builtin(op @ (Builtin::RangeSet | Builtin::RangeSetExcl), args) => {
                let [lo, hi] = args.as_slice() else { return None };
                let (lo, hi) = (self.closed_int(lo)?, self.closed_int(hi)?);
                let last = if *op == Builtin::RangeSetExcl {
                    let Some(last) = hi.checked_sub(1) else { return Some(vec![]) };
                    last
                } else {
                    hi
                };
                let keys = lo..=last;
                if keys.size_hint().0 > spock_engine::MAX_ELEMENTS {
                    return None;
                }
                Some(keys.map(|n| literal(E::Int(n))).collect())
            }
            E::Set(items) => {
                // The set is homogeneous. Ignore source spans when deduplicating.
                let mut keys = std::collections::BTreeMap::new();
                for item in items {
                    let item = self.resolve(item)?;
                    let (ordinal, kind) = match &item.kind {
                        E::Bool(b) => (i64::from(*b), item.kind.clone()),
                        E::Atom(_, i) => (i64::from(*i), item.kind.clone()),
                        E::Ctor(_, i, args) if args.is_empty() => (i64::from(*i), item.kind.clone()),
                        _ => {
                            let n = self.closed_int(item)?;
                            (n, E::Int(n))
                        }
                    };
                    keys.insert(ordinal, literal(kind));
                }
                Some(keys.into_values().collect())
            }
            _ => None,
        }
    }

    fn step(&mut self, s: &mut Step, f: &mut Frame) -> Result<()> {
        match s {
            Step::Stop => {}
            Step::Yield(e) => self.expr(e, f)?,
            Step::Any(xs) => {
                for x in xs {
                    self.step(x, f)?;
                }
            }
            Step::Let { value, then, .. } => {
                self.expr(value, f)?;
                self.step(then, f)?;
            }
            Step::OneOf { local, domain, then } => {
                // Tr/Expr.trOneOfMaps and trPicks. Only a direct action choice
                // expands. The guarded walk later visits each generated write.
                if self.phase == Phase::Recover
                    && let Domain::Set(Expr { kind: E::Builtin(Builtin::Maps, args), ty, span }) = domain
                    && let [d, r] = args.as_slice()
                    && let Some(keys) = self.closed_keys(d)
                {
                    let Type::Set(map) = *self.types.ty(*ty) else { return Err("maps domain".into()) };
                    let Type::Map(_, item) = *self.types.ty(map) else { return Err("maps element".into()) };
                    let mut value = Expr { kind: E::Map(vec![]), ty: map, span: *span };
                    let mut picks = Vec::new();
                    for key in keys {
                        let mut range = r.clone();
                        self.expr(&mut range, f)?;
                        let id = allocate(f, item, range.span)?;
                        let pick = Expr { kind: E::Local(id), ty: item, span: range.span };
                        picks.push((id, Domain::Set(range)));
                        let updates = vec![(vec![PathStep::Index(key)], pick)];
                        let kind = E::Update { base: Box::new(value), updates };
                        value = Expr { kind, ty: map, span: *span };
                    }
                    self.step(then, f)?;
                    let then = std::mem::replace(then.as_mut(), Step::Stop);
                    let mut body = Step::Let { local: *local, value, then: Box::new(then) };
                    for (local, domain) in picks.into_iter().rev() {
                        body = Step::OneOf { local, domain, then: Box::new(body) };
                    }
                    *s = body;
                } else {
                    self.domain(domain, f)?;
                    self.step(then, f)?;
                }
            }
            Step::If { cond, then, otherwise } => {
                self.expr(cond, f)?;
                self.step(then, f)?;
                self.step(otherwise, f)?;
            }
            Step::Match { scrutinee, arms } => {
                self.expr(scrutinee, f)?;
                for (_, a) in arms {
                    self.step(a, f)?;
                }
            }
            Step::Bind { args, then, .. } => {
                self.args(args, f)?;
                self.step(then, f)?;
            }
            Step::Random { domain, outcome, .. } => {
                self.domain(domain, f)?;
                self.expr(outcome, f)?;
            }
        }
        Ok(())
    }
    fn temporal(&mut self, t: &mut Temporal, f: &mut Frame) -> Result<()> {
        use Temporal::*;
        match t {
            State(_, a) | Step(_, a) => self.args(a, f)?,
            Not(x) | Always(x) | Eventually(x) => self.temporal(x, f)?,
            And(xs) | Or(xs) => {
                for x in xs {
                    self.temporal(x, f)?;
                }
            }
            Implies(a, b) | LeadsTo(a, b) => {
                self.temporal(a, f)?;
                self.temporal(b, f)?;
            }
            All(_, d, x) | Any(_, d, x) => {
                self.domain(d, f)?;
                self.temporal(x, f)?;
            }
            Branch(_) | Past(_) | Probability(..) => {}
        }
        Ok(())
    }
}
