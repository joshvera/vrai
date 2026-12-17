//! Opacity as a typing check on the lowered program (F0014 §1, rev 2.7).
//!
//! The syntactic checks of [`super::walk`] run on the file as written and recognise the forms
//! they know. This check runs after lowering, on typed IR, and fails closed: a value whose type
//! contains a handler (a handler struct, or a struct, tuple or collection holding one) may
//! appear only in the places listed in [`Check::expr`]; any other expression form that takes
//! one as an operand is refused, including forms added to the IR later.
//!
//! It covers every action that is not a handler's, and every function those actions reach.
//! Invariants, properties and refinement mappings that no action calls may read handler
//! state: each is a property of one model.

use std::collections::{HashMap, HashSet};

use spock_ir::{
    ActionId, Domain, Expr, ExprKind, FnId, LocalId, Program, Step, Ty, Type, TypeDefKind, TypeId,
};
use spock_syntax::{Diagnostic, Span};

/// Checks `program`, whose operations [`spock_ir::Action::op`] marks. `reads` names the
/// handlers' reads (`Bag::pending`), whose bodies read their handler's state.
pub(crate) fn check(program: &Program, reads: &HashSet<String>) -> Result<(), Diagnostic> {
    let Some(c) = Check::new(program, Tags::new(), reads) else {
        return Ok(());
    };
    let mut fns: Vec<FnId> = Vec::new();
    let reached = reached(program);
    for (i, a) in program.actions.iter().enumerate() {
        if c.inner.contains(&i) || !reached.contains(&i) {
            // A handler's own action reads its state; an action no behaviour of the model
            // takes is in none (as the walk skips it, `effects::reach`).
            continue;
        }
        c.step(&a.body)?;
        a.body.visit(&mut |e| calls(e, &mut fns), &mut |_| {});
    }
    let mut done: HashSet<FnId> = HashSet::new();
    while let Some(f) = fns.pop() {
        if !done.insert(f) {
            continue;
        }
        let func = &program.fns[f.index()];
        if reads.contains(&func.name) {
            continue; // A handler's read (`fn pending(&self)`) reads its own state.
        }
        if c.tainted(func.ret) {
            return c.refuse(func.span, &format!("{} returns a handler", func.name));
        }
        for l in &func.locals[func.params.min(1) as usize..func.params as usize] {
            if c.tainted(l.ty) {
                return c.refuse(l.span, &format!("{} takes a handler", func.name));
            }
        }
        c.expr(&func.body, false)?;
        func.body.visit(&mut |e| calls(e, &mut fns));
    }
    Ok(())
}

/// The actions the model's behaviours take or ask about: its own and its refinements' `init`
/// and `next`, its hidden, input, environment and log actions, the actions fairness names,
/// every action a function asks `enabled` of, and the actions those take steps of or ask
/// about (F0014 rev 2.12). An action outside is in no behaviour, so the checks skip it.
fn reached(p: &Program) -> HashSet<usize> {
    let m = &p.model;
    let refinements = m
        .refinements
        .iter()
        .flat_map(|r| [r.init, r.next].into_iter().chain(r.fairness.iter().map(|f| f.action)));
    let mut todo: Vec<usize> = [m.init, m.next]
        .into_iter()
        .chain(m.hidden.iter().copied())
        .chain(m.inputs.iter().flatten().copied())
        .chain(m.environment.iter().flatten().copied())
        .chain(m.log)
        .chain(m.fairness.iter().map(|f| f.action))
        .chain(refinements)
        .map(|a| a.index())
        .collect();
    let enabled = |e: &Expr, out: &mut Vec<usize>| {
        if let ExprKind::Enabled(a, _) = &e.kind {
            out.push(a.index());
        }
    };
    for f in &p.fns {
        f.body.visit(&mut |e| enabled(e, &mut todo));
    }
    let mut out = HashSet::new();
    while let Some(i) = todo.pop() {
        if i < p.actions.len() && out.insert(i) {
            let (mut asked, mut stepped) = (Vec::new(), Vec::new());
            p.actions[i].body.visit(&mut |e| enabled(e, &mut asked), &mut |a| stepped.push(a));
            todo.extend(asked.into_iter().chain(stepped.into_iter().map(|a| a.index())));
        }
    }
    out
}

/// The declarations a behaviour of the model reaches, for [`declarations`]: the functions the
/// model and the reached actions call, the constants they read, and the types of what they
/// hold, with the types inside those (F0014 rev 2.12: an unreached declaration is not refused).
/// A branching-time or past property, which this does not walk, reaches every function.
struct DeclReach {
    actions: HashSet<usize>,
    fns: HashSet<FnId>,
    consts: HashSet<spock_ir::ConstId>,
    types: HashSet<TypeId>,
}

impl DeclReach {
    fn of(p: &Program) -> Self {
        let m = &p.model;
        let mut fns: Vec<FnId> = [
            &m.assumptions,
            &m.invariants,
            &m.inductive,
            &m.step_properties,
            &m.constraints,
            &m.step_constraints,
        ]
        .into_iter()
        .flatten()
        .copied()
        .chain(m.covers.iter().map(|g| g.pred))
        .chain(m.view)
        .chain(m.terminal)
        .chain(m.refinements.iter().flat_map(|r| [Some(r.map), r.images]).flatten())
        .chain(
            m.fairness
                .iter()
                .chain(m.refinements.iter().flat_map(|r| &r.fairness))
                .filter_map(|f| f.changes),
        )
        .collect();
        let mut exprs: Vec<&Expr> = m.fairness.iter().flat_map(|f| &f.args).collect();
        let mut every_fn = false;
        for prop in &m.properties {
            temporal(&prop.formula, &mut fns, &mut exprs, &mut every_fn);
        }
        if every_fn {
            fns.extend((0..p.fns.len()).map(|i| FnId(i as u32)));
        }
        let mut r = DeclReach {
            actions: reached(p),
            fns: HashSet::new(),
            consts: HashSet::new(),
            types: HashSet::new(),
        };
        let mut tys: Vec<Ty> = Vec::new();
        let note = |e: &Expr, fns: &mut Vec<FnId>, consts: &mut HashSet<_>, tys: &mut Vec<Ty>| {
            calls(e, fns);
            e.consts(&mut |c| {
                consts.insert(c);
            });
            tys.push(e.ty);
        };
        for e in exprs {
            e.visit(&mut |e| note(e, &mut fns, &mut r.consts, &mut tys));
        }
        for &i in &r.actions {
            let a = &p.actions[i];
            tys.extend(a.locals.iter().map(|l| l.ty));
            a.body.visit(&mut |e| note(e, &mut fns, &mut r.consts, &mut tys), &mut |_| {});
        }
        while let Some(f) = fns.pop() {
            if f.index() < p.fns.len() && r.fns.insert(f) {
                let def = &p.fns[f.index()];
                tys.extend(def.locals.iter().map(|l| l.ty).chain([def.ret]));
                def.body.visit(&mut |e| note(e, &mut fns, &mut r.consts, &mut tys));
            }
        }
        r.types.insert(p.state);
        if let TypeDefKind::Struct(fs) = &p.types[p.state.index()].kind {
            tys.extend(fs.iter().map(|f| f.ty));
        }
        while let Some(t) = tys.pop() {
            match p.ty(t) {
                Type::Def(id) if r.types.insert(*id) => match &p.types[id.index()].kind {
                    TypeDefKind::Struct(fs) => tys.extend(fs.iter().map(|f| f.ty)),
                    TypeDefKind::Variant(cs) => {
                        tys.extend(cs.iter().flat_map(|c| &c.fields).map(|f| f.ty))
                    }
                    _ => {}
                },
                Type::Set(t) | Type::Seq(t) => tys.push(*t),
                Type::Map(k, v) => tys.extend([*k, *v]),
                Type::Tuple(ts) => tys.extend(ts.iter().copied()),
                _ => {}
            }
        }
        r
    }
}

/// The functions and expressions of a linear-time property; `every_fn` for one this does not
/// walk.
fn temporal<'p>(
    t: &'p spock_ir::Temporal,
    fns: &mut Vec<FnId>,
    exprs: &mut Vec<&'p Expr>,
    every_fn: &mut bool,
) {
    use spock_ir::Temporal as T;
    match t {
        T::State(f, args) | T::Step(f, args) => {
            fns.push(*f);
            exprs.extend(args);
        }
        T::Probability(_, f) => fns.push(*f),
        T::Not(a) | T::Always(a) | T::Eventually(a) | T::All(_, _, a) | T::Any(_, _, a) => {
            temporal(a, fns, exprs, every_fn)
        }
        T::And(ts) | T::Or(ts) => ts.iter().for_each(|t| temporal(t, fns, exprs, every_fn)),
        T::Implies(a, b) | T::LeadsTo(a, b) => {
            temporal(a, fns, exprs, every_fn);
            temporal(b, fns, exprs, every_fn);
        }
        T::Branch(_) | T::Past(_) => *every_fn = true,
    }
}

fn calls(e: &Expr, out: &mut Vec<FnId>) {
    if let ExprKind::Call(f, _) = &e.kind {
        out.push(*f);
    }
}

/// The struct a constructor's body yields, from its first `Yield`.
fn yielded_def(p: &Program, body: &Step) -> Option<TypeId> {
    body.nodes().find_map(|s| match s {
        Step::Yield(e) => match p.ty(e.ty) {
            Type::Def(id) => Some(*id),
            _ => None,
        },
        _ => None,
    })
}

/// The interface each carrier field holds, by (struct, field index): after substitution two
/// interfaces bound to one handler have one type, so linearity keys handlers by this.
pub(crate) type Tags = HashMap<(TypeId, u32), String>;

struct Check<'p> {
    p: &'p Program,
    handlers: HashSet<TypeId>,
    /// The handlers' own actions: the operations, the actions whose receiver is a handler, and
    /// every action those bind. A model action may bind only an operation among them.
    inner: HashSet<usize>,
    tags: Tags,
    reads: &'p HashSet<String>,
}

impl<'p> Check<'p> {
    fn new(p: &'p Program, tags: Tags, reads: &'p HashSet<String>) -> Option<Self> {
        let handlers = handler_types(p);
        if handlers.is_empty() {
            return None;
        }
        let mut c = Check { p, handlers, inner: HashSet::new(), tags, reads };
        let mut todo: Vec<usize> = (0..p.actions.len())
            .filter(|&i| {
                let a = &p.actions[i];
                a.op.is_some() || (a.params > 0 && c.is_handler(a.locals[0].ty))
            })
            .collect();
        while let Some(i) = todo.pop() {
            if c.inner.insert(i) {
                p.actions[i].body.nodes().for_each(|s| {
                    if let Step::Bind { action, .. } = s {
                        todo.push(action.index());
                    }
                });
            }
        }
        Some(c)
    }
}

impl Check<'_> {
    fn is_handler(&self, ty: Ty) -> bool {
        matches!(self.p.ty(ty), Type::Def(id) if self.handlers.contains(id))
    }

    /// Whether a value of `ty` holds a handler.
    fn tainted(&self, ty: Ty) -> bool {
        self.tainted_seen(ty, &mut Vec::new())
    }

    fn tainted_seen(&self, ty: Ty, seen: &mut Vec<TypeId>) -> bool {
        match self.p.ty(ty) {
            Type::Def(id) => {
                if self.handlers.contains(id) {
                    return true;
                }
                if seen.contains(id) {
                    return false;
                }
                seen.push(*id);
                match &self.p.types[id.index()].kind {
                    TypeDefKind::Struct(fields) => {
                        fields.iter().any(|f| self.tainted_seen(f.ty, seen))
                    }
                    TypeDefKind::Variant(ctors) => {
                        ctors.iter().any(|c| c.fields.iter().any(|f| self.tainted_seen(f.ty, seen)))
                    }
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                }
            }
            Type::Set(t) | Type::Seq(t) => self.tainted_seen(*t, seen),
            Type::Map(k, v) => self.tainted_seen(*k, seen) || self.tainted_seen(*v, seen),
            Type::Tuple(ts) => ts.iter().any(|t| self.tainted_seen(*t, seen)),
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::Range { .. }
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => false,
        }
    }

    fn refuse<T>(&self, span: spock_ir::Span, what: &str) -> Result<T, Diagnostic> {
        let mut d = Diagnostic::new(
            Span { lo: span.lo, hi: span.hi },
            format!(
                "{what}: a trait's handler is only an operation's receiver, a state's \
                 field, or the state an action yields, once on each path (F0014)"
            ),
        );
        if let Some(path) = self.p.files.get(span.file as usize) {
            d = d.in_file(path);
        }
        Err(d)
    }

    fn domain(&self, d: &Domain) -> Result<(), Diagnostic> {
        match d {
            Domain::Type(t) if self.tainted(*t) => self.refuse(
                spock_ir::Span::default(),
                "a binder ranges over values that hold a handler",
            ),
            Domain::Type(_) => Ok(()),
            Domain::Set(e) | Domain::Seq(e) => self.expr(e, false),
        }
    }

    fn step(&self, s: &Step) -> Result<(), Diagnostic> {
        match s {
            Step::Yield(e) => self.expr(e, true),
            Step::Stop => Ok(()),
            Step::Let { value, then, .. } => {
                // A local, or a part of one (`let (net, r) = ..`), may bind a handler to a new
                // name: [`linear`] moves the handler from the old name to the new one, so the
                // old name is used up (`let b = a`, `let s = self`).
                let part = matches!(&value.kind, ExprKind::Local(_))
                    || matches!(&value.kind, ExprKind::Component(b, _) if matches!(b.kind, ExprKind::Local(_)));
                self.expr(value, part)?;
                self.step(then)
            }
            Step::OneOf { domain, then, .. } => {
                self.domain(domain)?;
                self.step(then)
            }
            Step::Random { domain, outcome, .. } => {
                self.domain(domain)?;
                self.expr(outcome, true)
            }
            Step::Any(arms) => arms.iter().try_for_each(|a| self.step(a)),
            Step::If { cond, then, otherwise } => {
                self.expr(cond, false)?;
                self.step(then)?;
                self.step(otherwise)
            }
            Step::Match { scrutinee, arms } => {
                // Taking a tuple apart: `let (net, r) = ..`.
                let tuple = matches!(self.p.ty(scrutinee.ty), Type::Tuple(_));
                self.expr(scrutinee, tuple)?;
                arms.iter().try_for_each(|(_, a)| self.step(a))
            }
            Step::Bind { action, args, then, .. } => {
                self.bind_args(*action, args)?;
                self.step(then)
            }
        }
    }

    /// An action's arguments: the receiver may hold a handler (the state, or the handler an
    /// operation takes), no other argument may.
    fn bind_args(&self, action: ActionId, args: &[Expr]) -> Result<(), Diagnostic> {
        let a = &self.p.actions[action.index()];
        // A handler's read that is an action (`action get(&self) -> T`) gives a value and
        // leaves the handler as it was.
        let read = self.reads.contains(&a.name);
        if self.inner.contains(&action.index()) && a.op.is_none() && !read {
            return self
                .refuse(a.span, &format!("{} is a handler's action but no operation", a.name));
        }
        if a.params == 0
            && a.op.is_none()
            && yielded_def(self.p, &a.body).is_some_and(|d| {
                let ty = self.p.tys.iter().position(|t| matches!(t, Type::Def(x) if *x == d));
                ty.is_some_and(|i| self.tainted(Ty(i as u32)))
            })
        {
            return self
                .refuse(a.span, &format!("{} makes a second state, with its own handler", a.name));
        }
        for (i, a) in args.iter().enumerate() {
            self.expr(a, i == 0)?;
        }
        Ok(())
    }

    /// Checks `e`. `held` says whether the place `e` is in may hold a handler; inside, only the
    /// forms below pass one on, and every other form's operands may not hold one.
    fn expr(&self, e: &Expr, held: bool) -> Result<(), Diagnostic> {
        if self.tainted(e.ty) && !held {
            return self.refuse(e.span, "this value holds a handler here");
        }
        match &e.kind {
            ExprKind::Local(_) => Ok(()),
            // A field of a state (not of a handler); a component of a tuple.
            ExprKind::Field(base, _) => {
                if self.is_handler(base.ty) {
                    return self.refuse(base.span, "this reads a handler's field");
                }
                self.expr(base, true)
            }
            ExprKind::Component(base, _) => {
                let tuple = matches!(self.p.ty(base.ty), Type::Tuple(_));
                self.expr(base, tuple)
            }
            // `self.net[k]` as an operation's receiver.
            ExprKind::Index(base, key) if self.tainted(base.ty) => {
                self.expr(base, true)?;
                self.expr(key, false)
            }
            // `{ k -> h for k: K }`, a per-key field's first value.
            ExprKind::MapOf { domain, value, .. } if self.tainted(e.ty) => {
                self.domain(domain)?;
                self.expr(value, true)
            }
            ExprKind::Struct(id, fields) => {
                if self.handlers.contains(id) {
                    return self.refuse(e.span, "this builds a handler");
                }
                fields.iter().try_for_each(|f| self.expr(f, held))
            }
            ExprKind::Tuple(parts) => parts.iter().try_for_each(|x| self.expr(x, held)),
            ExprKind::Update { base, updates } => {
                self.expr(base, held)?;
                for (path, value) in updates {
                    for step in path {
                        if let spock_ir::PathStep::Index(i) = step {
                            self.expr(i, false)?;
                        }
                    }
                    self.expr(value, held)?;
                }
                Ok(())
            }
            ExprKind::Let { value, body, .. } => {
                self.expr(value, false)?;
                self.expr(body, held)
            }
            // A method of the state: `self.holders()`.
            ExprKind::Call(_, args) => {
                args.iter().enumerate().try_for_each(|(i, a)| self.expr(a, i == 0))
            }
            // Whether a step of the state or an operation is enabled reads the handler's state.
            // Fairness may ask it; an action, or a function an action calls, may not.
            ExprKind::Enabled(_, args) => {
                if args.first().is_some_and(|a| self.tainted(a.ty)) {
                    return self.refuse(
                        e.span,
                        "this asks whether a step that holds a handler is enabled",
                    );
                }
                self.children(e)
            }
            ExprKind::Quant { binders, .. }
            | ExprKind::SetOf { binders, .. }
            | ExprKind::SeqOf { binders, .. }
            | ExprKind::SumOf { binders, .. } => {
                for (_, d) in binders {
                    self.domain(d)?;
                }
                self.children(e)
            }
            ExprKind::Choose { domain, .. } | ExprKind::MapOf { domain, .. } => {
                self.domain(domain)?;
                self.children(e)
            }
            _ => self.children(e),
        }
    }

    /// Every operand of `e`, in a place that may not hold a handler.
    fn children(&self, e: &Expr) -> Result<(), Diagnostic> {
        let mut out = Ok(());
        e.children(&mut |c| {
            if out.is_ok() {
                out = self.expr(c, false);
            }
        });
        out
    }
}

/// Linearity on the typed program (F0014 §1, rev 2.7): along each path, each handler a body
/// holds (in a field of `self` or of a state an action bind gave, or in a local an operation
/// bound) is used exactly once by the time the path yields: as an operation's receiver, as a
/// bound action's state, or put into the yielded state. Opacity has already refused every
/// other place a handler may be, so these uses are all of them.
pub(crate) fn linear(
    program: &Program,
    tags: Tags,
    reads: &HashSet<String>,
) -> Result<(), Diagnostic> {
    let Some(c) = Check::new(program, tags, reads) else {
        return Ok(());
    };
    let reached = reached(program);
    for (i, a) in program.actions.iter().enumerate() {
        if c.inner.contains(&i) || !reached.contains(&i) {
            continue;
        }
        let mut held = Held::default();
        if a.params > 0 {
            held.fresh(&c, LocalId(0), a.locals[0].ty, a.span, &[])?;
        }
        c.linear_step(a, &a.body, held)?;
    }
    Ok(())
}

/// A path to a handler inside a value, with the interface it implements when known.
type Tagged = (Vec<u32>, Option<String>);

/// One handler a body holds: where it is, how often it was used, and the interface it
/// implements (the carrier field it came from, or the operation that gave it).
#[derive(Clone)]
struct Use {
    local: LocalId,
    path: Vec<u32>,
    n: u32,
    iface: Option<String>,
    /// A per-key field (`Map<K, H>`): the instances, one per key. `n` counts the map's uses.
    keyed: bool,
    /// The key an instance was taken at (`self.net[k]`, `k` a local) and not yet put back.
    /// One key per path: two keys may be equal at run time.
    taken: Option<LocalId>,
}

/// The handlers a body holds.
#[derive(Clone, Default)]
struct Held {
    uses: Vec<Use>,
}

impl Held {
    fn fresh(
        &mut self,
        c: &Check<'_>,
        l: LocalId,
        ty: Ty,
        span: spock_ir::Span,
        from: &[Tagged],
    ) -> Result<(), Diagnostic> {
        for (path, iface, keyed) in c.paths(ty, span)? {
            // A handler keeps the interface it had under its old name.
            let old = from.iter().find(|(p, i)| *p == path && i.is_some());
            let iface = old.map_or(iface, |(_, i)| i.clone());
            self.uses.push(Use { local: l, path, n: 0, iface, keyed, taken: None });
        }
        Ok(())
    }
}

impl Check<'_> {
    /// The paths to the handlers inside a value of `ty`, each with the interface of the carrier
    /// field that holds it.
    fn paths(
        &self,
        ty: Ty,
        span: spock_ir::Span,
    ) -> Result<Vec<(Vec<u32>, Option<String>, bool)>, Diagnostic> {
        if self.is_handler(ty) {
            return Ok(vec![(Vec::new(), None, false)]);
        }
        if let Type::Map(k, v) = self.p.ty(ty)
            && self.is_handler(*v)
            && !self.tainted(*k)
        {
            return Ok(vec![(Vec::new(), None, true)]);
        }
        if !self.tainted(ty) {
            return Ok(Vec::new());
        }
        let (parts, owner): (Vec<Ty>, Option<TypeId>) = match self.p.ty(ty) {
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Struct(fields) => (fields.iter().map(|f| f.ty).collect(), Some(*id)),
                _ => return self.refuse(span, "a variant that holds a handler"),
            },
            Type::Tuple(ts) => (ts.clone(), None),
            _ => return self.refuse(span, "a collection that holds a handler"),
        };
        let mut out = Vec::new();
        for (i, t) in parts.into_iter().enumerate() {
            let tag = owner.and_then(|o| self.tags.get(&(o, i as u32)).cloned());
            for (mut p, iface, keyed) in self.paths(t, span)? {
                let iface = if p.is_empty() { tag.clone() } else { iface };
                p.insert(0, i as u32);
                out.push((p, iface, keyed));
            }
        }
        Ok(out)
    }

    /// The interface of the field `path` names inside a value of `ty`, if a carrier's.
    fn tag_at(&self, ty: Ty, path: &[spock_ir::PathStep]) -> Option<String> {
        let (last, init) = path.split_last()?;
        let mut ty = ty;
        for s in init {
            ty = self.part(ty, s)?;
        }
        match (self.p.ty(ty), last) {
            (Type::Def(id), spock_ir::PathStep::Field(i)) => self.tags.get(&(*id, *i)).cloned(),
            _ => None,
        }
    }

    fn part(&self, ty: Ty, s: &spock_ir::PathStep) -> Option<Ty> {
        match (self.p.ty(ty), s) {
            (Type::Def(id), spock_ir::PathStep::Field(i)) => match &self.p.types[id.index()].kind {
                TypeDefKind::Struct(fields) => fields.get(*i as usize).map(|f| f.ty),
                _ => None,
            },
            (Type::Tuple(ts), spock_ir::PathStep::Component(i)) => ts.get(*i as usize).copied(),
            _ => None,
        }
    }

    /// `e` as a local and a path into it, for `x`, `x.f`, `x.0.f`.
    fn place(e: &Expr) -> Option<(LocalId, Vec<u32>)> {
        match &e.kind {
            ExprKind::Local(l) => Some((*l, Vec::new())),
            ExprKind::Field(b, i) | ExprKind::Component(b, i) => {
                let (l, mut p) = Self::place(b)?;
                p.push(*i);
                Some((l, p))
            }
            _ => None,
        }
    }

    /// Uses every handler `e` passes on, except those under `skip` paths of an update's base.
    /// `dest` is the interface of the field `e` goes into, when it is a carrier's; a handler
    /// of another interface may not go there. Returns the handlers `e` names, by path inside
    /// `e`, when `e` is a place.
    fn consume(
        &self,
        e: &Expr,
        dest: Option<&str>,
        held: &mut Held,
    ) -> Result<Vec<Tagged>, Diagnostic> {
        if !self.tainted(e.ty) {
            return Ok(Vec::new());
        }
        if let Some((l, prefix)) = Self::place(e) {
            return self.use_prefix(l, &prefix, &[], e.span, dest, held);
        }
        match &e.kind {
            // `self.net[k]`: the instance at `k` of a per-key field, taken out.
            ExprKind::Index(base, key) => {
                let Some((l, prefix)) = Self::place(base) else {
                    return self.refuse(e.span, "an instance of a map that isn't named");
                };
                let ExprKind::Local(k) = key.kind else {
                    return self.refuse(key.span, "a per-key instance is taken at a local's key");
                };
                let Some(u) =
                    held.uses.iter_mut().find(|u| u.local == l && u.path == prefix && u.keyed)
                else {
                    return self.refuse(e.span, "this is no per-key field the body holds");
                };
                if u.taken.is_some() || u.n > 0 {
                    return self
                        .refuse(e.span, "a second instance of a per-key field on this path");
                }
                u.taken = Some(k);
                if let (Some(d), Some(i)) = (dest, &u.iface)
                    && d != i
                {
                    return self.refuse(e.span, &format!("a handler of {i} goes where {d}'s is"));
                }
                Ok(vec![(Vec::new(), u.iface.clone())])
            }
            // `{ k -> h for k: K }`: a constructor's handler as every key's instance.
            ExprKind::MapOf { domain, value, .. } => {
                let whole = match (self.p.ty(e.ty), &**domain) {
                    (Type::Map(k, _), Domain::Type(t)) => k == t,
                    _ => false,
                };
                if !whole || Self::place(value).is_none_or(|(_, p)| !p.is_empty()) {
                    return self.refuse(e.span, "a per-key field is made as `{ k -> h for k: K }`");
                }
                self.consume(value, dest, held)?;
                Ok(Vec::new())
            }
            ExprKind::Struct(id, parts) => {
                for (i, x) in parts.iter().enumerate() {
                    let tag = self.tags.get(&(*id, i as u32)).map(String::as_str);
                    self.consume(x, tag, held)?;
                }
                Ok(Vec::new())
            }
            ExprKind::Tuple(parts) => {
                for x in parts {
                    self.consume(x, None, held)?;
                }
                Ok(Vec::new())
            }
            ExprKind::Update { base, updates } => {
                let skip: Vec<Vec<u32>> = updates
                    .iter()
                    .filter_map(|(path, _)| {
                        path.iter()
                            .map(|s| match s {
                                spock_ir::PathStep::Field(i) | spock_ir::PathStep::Component(i) => {
                                    Some(*i)
                                }
                                spock_ir::PathStep::Index(_) => None,
                            })
                            .collect()
                    })
                    .collect();
                let Some((l, prefix)) = Self::place(base) else {
                    return self.refuse(base.span, "an update of a state that isn't named");
                };
                // `f: self.f.update(k, h)` puts the instance taken at `k` back, first.
                let mut rest = Vec::new();
                for (path, v) in updates {
                    match self.put_back(l, &prefix, path, held)? {
                        Some(tag) => {
                            self.consume(v, tag.as_deref(), held)?;
                        }
                        None => rest.push((path, v)),
                    }
                }
                self.use_prefix(l, &prefix, &skip, base.span, None, held)?;
                for (path, v) in rest {
                    let tag = self.tag_at(base.ty, path);
                    self.consume(v, tag.as_deref(), held)?;
                }
                Ok(Vec::new())
            }
            _ => self.refuse(e.span, "a handler passed on in a form linearity doesn't know"),
        }
    }

    fn use_prefix(
        &self,
        l: LocalId,
        prefix: &[u32],
        skip: &[Vec<u32>],
        span: spock_ir::Span,
        dest: Option<&str>,
        held: &mut Held,
    ) -> Result<Vec<Tagged>, Diagnostic> {
        let mut any = false;
        let mut named = Vec::new();
        for u in &mut held.uses {
            if u.local != l || !u.path.starts_with(prefix) {
                continue;
            }
            any = true;
            let rest = &u.path[prefix.len()..];
            if skip.iter().any(|s| rest.starts_with(s)) {
                continue;
            }
            u.n += 1;
            if u.n > 1 {
                return self.refuse(span, "this handler was already used on this path");
            }
            if u.taken.is_some() {
                return self
                    .refuse(span, "an instance taken from this per-key field isn't put back");
            }
            if rest.is_empty() {
                if let (Some(d), Some(i)) = (dest, &u.iface)
                    && d != i
                {
                    return self.refuse(span, &format!("a handler of {i} goes where {d}'s is"));
                }
            }
            named.push((rest.to_vec(), u.iface.clone()));
        }
        if !any {
            return self.refuse(span, "this is no handler the body holds");
        }
        Ok(named)
    }

    /// If `path` (an update's, of the value at `l.prefix`) ends at one key of a per-key field
    /// the body took an instance from, at that key: marks it put back and gives the field's
    /// interface. A path to a per-key field at any other key is refused.
    fn put_back(
        &self,
        l: LocalId,
        prefix: &[u32],
        path: &[spock_ir::PathStep],
        held: &mut Held,
    ) -> Result<Option<Option<String>>, Diagnostic> {
        let Some((spock_ir::PathStep::Index(key), fields)) = path.split_last() else {
            return Ok(None);
        };
        let mut at = prefix.to_vec();
        for s in fields {
            match s {
                spock_ir::PathStep::Field(i) | spock_ir::PathStep::Component(i) => at.push(*i),
                spock_ir::PathStep::Index(_) => return Ok(None),
            }
        }
        let Some(u) = held.uses.iter_mut().find(|u| u.local == l && u.path == at && u.keyed) else {
            return Ok(None);
        };
        match (u.taken, &key.kind) {
            (Some(t), ExprKind::Local(k)) if t == *k => {
                u.taken = None;
                Ok(Some(u.iface.clone()))
            }
            _ => self.refuse(key.span, "this key is not the one the instance was taken at"),
        }
    }

    /// Refuses a read (`self.net.pending()`) in `e` of a handler this path already used.
    fn reads_in_hand(&self, e: &Expr, held: &Held) -> Result<(), Diagnostic> {
        let mut out = Ok(());
        e.visit(&mut |x| {
            if out.is_ok()
                && let ExprKind::Call(f, args) = &x.kind
                && self.reads.contains(&self.p.fns[f.index()].name)
            {
                out = self.receiver_in_hand(args.first(), held);
            }
        });
        out
    }

    fn receiver_in_hand(&self, recv: Option<&Expr>, held: &Held) -> Result<(), Diagnostic> {
        let Some(recv) = recv else { return Ok(()) };
        let recv_place = match &recv.kind {
            ExprKind::Index(base, _) => Self::place(base),
            _ => Self::place(recv),
        };
        if let Some((l, path)) = recv_place
            && held.uses.iter().any(|u| u.local == l && u.path == path && u.n > 0)
        {
            return self.refuse(recv.span, "this handler was already used on this path");
        }
        Ok(())
    }

    fn linear_step(
        &self,
        a: &spock_ir::Action,
        s: &Step,
        mut held: Held,
    ) -> Result<(), Diagnostic> {
        let mut exprs: Vec<&Expr> = Vec::new();
        match s {
            Step::Yield(e) | Step::Let { value: e, .. } | Step::Random { outcome: e, .. } => {
                exprs.push(e)
            }
            Step::If { cond, .. } => exprs.push(cond),
            Step::Match { scrutinee, .. } => exprs.push(scrutinee),
            Step::Bind { action, args, .. } => {
                exprs.extend(args);
                if self.reads.contains(&self.p.actions[action.index()].name) {
                    self.receiver_in_hand(args.first(), &held)?;
                }
            }
            Step::Stop | Step::OneOf { .. } | Step::Any(_) => {}
        }
        for e in exprs {
            self.reads_in_hand(e, &held)?;
        }
        match s {
            Step::Stop => Ok(()),
            Step::Yield(e) => {
                self.consume(e, None, &mut held)?;
                match held.uses.iter().find(|u| u.n != 1 || u.taken.is_some()) {
                    Some(_) => self.refuse(
                        e.span,
                        "a handler is dropped on this path: put it back into the state",
                    ),
                    None => Ok(()),
                }
            }
            Step::Let { local, value, then } => {
                if self.tainted(value.ty) {
                    let named = self.consume(value, None, &mut held)?;
                    held.fresh(self, *local, value.ty, value.span, &named)?;
                }
                self.linear_step(a, then, held)
            }
            Step::OneOf { then, .. } => self.linear_step(a, then, held),
            Step::Random { outcome, .. } => {
                // Each outcome is a yielded state.
                self.linear_step(a, &Step::Yield(outcome.clone()), held)
            }
            Step::Any(arms) => arms.iter().try_for_each(|x| self.linear_step(a, x, held.clone())),
            Step::If { then, otherwise, .. } => {
                self.linear_step(a, then, held.clone())?;
                self.linear_step(a, otherwise, held)
            }
            Step::Match { scrutinee, arms } => {
                if self.tainted(scrutinee.ty) {
                    return self.refuse(scrutinee.span, "a match takes a handler apart");
                }
                arms.iter().try_for_each(|(_, x)| self.linear_step(a, x, held.clone()))
            }
            Step::Bind { local, action, args, then } => {
                // The handler an operation gives back implements the interface its receiver
                // did (one handler may implement two interfaces, so not the op's own).
                // A read (`action get(&self) -> T`) leaves its receiver in hand.
                let read = self.reads.contains(&self.p.actions[action.index()].name);
                let named = match args.first() {
                    Some(first) if !read => self.consume(first, None, &mut held)?,
                    _ => Vec::new(),
                };
                let iface = match &self.p.actions[action.index()].op {
                    Some(_) => named.into_iter().find(|(p, _)| p.is_empty()).and_then(|(_, i)| i),
                    None => None,
                };
                let ty = a.locals[local.index()].ty;
                // `-> Net` or `-> (Net, T)`: the handler is the result or its component 0.
                let given = [(Vec::new(), iface.clone()), (vec![0], iface)];
                held.fresh(self, *local, ty, a.span, &given)?;
                self.linear_step(a, then, held)
            }
        }
    }
}

/// The declarations half of opacity, on the typed program (F0014 rev 1, as the source check of
/// `Effects::check_types` and `Effects::check_carriers`): a handler, or a carrier (a struct
/// with a field `tags` names), is the type of no field but a carrier's own, no payload, no
/// constant, no parameter but `self`, and no result but the state an action of the carrier
/// yields. The handlers' own actions and functions, and the bodies lowering lifts, are not
/// declarations; `impls`, every struct that implements an effect trait whether this model
/// binds it or not, count as handlers. This is what keeps a trait the source check doesn't see (a generic trait's
/// instance, or another module's trait) from being copied out, compared or read through a
/// second name, whether or not an action reaches the declaration.
pub(crate) fn declarations(
    program: &Program,
    tags: &Tags,
    impls: &HashSet<TypeId>,
) -> Result<(), Diagnostic> {
    let mut handlers = handler_types(program);
    if handlers.is_empty() {
        return Ok(());
    }
    handlers.extend(impls);
    let d = Decls { p: program, handlers, tags };
    let reach = DeclReach::of(program);
    for (i, def) in program.types.iter().enumerate() {
        let id = TypeId(i as u32);
        if !reach.types.contains(&id) {
            continue;
        }
        match &def.kind {
            TypeDefKind::Struct(fields) if !d.handlers.contains(&id) => {
                for (j, f) in fields.iter().enumerate() {
                    if !tags.contains_key(&(id, j as u32)) {
                        d.refuse(f.ty, f.span, "a field's type")?;
                    }
                }
            }
            TypeDefKind::Variant(ctors) if !def.name.starts_with("Option<") => {
                for f in ctors.iter().flat_map(|c| &c.fields) {
                    d.refuse(f.ty, f.span, "a payload's type")?;
                }
            }
            _ => {}
        }
    }
    for (i, c) in program.consts.iter().enumerate() {
        if reach.consts.contains(&spock_ir::ConstId(i as u32)) {
            d.refuse(c.ty, c.span, "a constant's type")?;
        }
    }
    for (i, f) in program.fns.iter().enumerate() {
        if !reach.fns.contains(&FnId(i as u32)) {
            continue;
        }
        let Some(own) = d.owner(&f.name, &f.locals, f.params) else { continue };
        for l in &f.locals[own.params..f.params as usize] {
            d.refuse(l.ty, l.span, "a parameter's type")?;
        }
        d.refuse(f.ret, f.span, "a result type")?;
    }
    for (i, a) in program.actions.iter().enumerate() {
        if a.op.is_some() || !reach.actions.contains(&i) {
            continue;
        }
        let Some(own) = d.owner(&a.name, &a.locals, a.params) else { continue };
        for l in &a.locals[own.params..a.params as usize] {
            d.refuse(l.ty, l.span, "a parameter's type")?;
        }
        for s in a.body.nodes() {
            if let Step::Yield(e) = s {
                let yields_own =
                    |t: Ty| matches!(program.ty(t), Type::Def(id) if Some(*id) == own.ty);
                let rest = match program.ty(e.ty) {
                    _ if yields_own(e.ty) => None,
                    Type::Tuple(ts) if ts.len() == 2 && yields_own(ts[0]) => Some(ts[1]),
                    _ => Some(e.ty),
                };
                if let Some(t) = rest {
                    d.refuse(t, e.span, "a result type")?;
                }
            }
        }
    }
    Ok(())
}

/// What [`declarations`] knows.
struct Decls<'p> {
    p: &'p Program,
    handlers: HashSet<TypeId>,
    tags: &'p Tags,
}

/// The type a method belongs to, and how many of its parameters are `self`.
struct Own {
    ty: Option<TypeId>,
    params: usize,
}

impl Decls<'_> {
    /// The owner of a function or action named `name`, or `None` when its declaration is not
    /// checked: a handler's own, or a body lowering lifted (`fn 3`, `action 4`).
    fn owner(&self, name: &str, locals: &[spock_ir::Local], params: u32) -> Option<Own> {
        if name.contains(' ') {
            return None;
        }
        let by_self =
            (params > 0 && locals[0].name == "self").then(|| match self.p.ty(locals[0].ty) {
                Type::Def(id) => Some(*id),
                _ => None,
            });
        let ty = match by_self {
            Some(ty) => ty,
            None => owner_name(name).and_then(|owner| {
                self.p.types.iter().position(|d| d.name == owner).map(|i| TypeId(i as u32))
            }),
        };
        if ty.is_some_and(|t| self.handlers.contains(&t)) {
            return None;
        }
        Some(Own { ty, params: by_self.is_some() as usize })
    }

    /// The handler or carrier `ty` names, outside the structs and variants it names.
    fn mention(&self, ty: Ty) -> Option<TypeId> {
        match self.p.ty(ty) {
            Type::Def(id) if self.handlers.contains(id) || self.carrier(*id).is_some() => Some(*id),
            Type::Def(id) => match &self.p.types[id.index()].kind {
                // `Option<Bag>`: lowering makes an instance of the variant per payload type.
                TypeDefKind::Variant(ctors)
                    if self.p.types[id.index()].name.starts_with("Option<") =>
                {
                    ctors.iter().flat_map(|c| &c.fields).find_map(|f| self.mention(f.ty))
                }
                _ => None,
            },
            Type::Set(t) | Type::Seq(t) => self.mention(*t),
            Type::Map(k, v) => self.mention(*k).or_else(|| self.mention(*v)),
            Type::Tuple(ts) => ts.iter().find_map(|t| self.mention(*t)),
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::Range { .. }
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => None,
        }
    }

    /// The first carrier field of `id`, with the trait it holds.
    fn carrier(&self, id: TypeId) -> Option<(u32, &str)> {
        self.tags.iter().filter(|((s, _), _)| *s == id).map(|((_, f), t)| (*f, t.as_str())).min()
    }

    fn refuse(&self, ty: Ty, span: spock_ir::Span, what: &str) -> Result<(), Diagnostic> {
        let Some(id) = self.mention(ty) else { return Ok(()) };
        let name = &self.p.types[id.index()].name;
        let message = match self.carrier(id) {
            Some((field, tr)) => {
                let TypeDefKind::Struct(fields) = &self.p.types[id.index()].kind else {
                    unreachable!("a carrier is a struct")
                };
                let field = &fields[field as usize].name;
                format!(
                    "{name} holds a {tr} in {field}, so it can't be {what}: a {name} is only the \
                     state its own actions take as `self` and yield"
                )
            }
            None => format!(
                "{name} is a handler, so it can't be {what}: only the model's `type T = {name};` \
                 and {name}'s own actions and functions name it, so that the model means the \
                 same whichever implementation it binds"
            ),
        };
        let mut d = Diagnostic::new(Span { lo: span.lo, hi: span.hi }, message);
        if let Some(path) = self.p.files.get(span.file as usize) {
            d = d.in_file(path);
        }
        Err(d)
    }
}

/// `Bag` of `<Bag as Net>::send`, `State` of `State::init`, `None` for a free function.
fn owner_name(name: &str) -> Option<&str> {
    if let Some(rest) = name.strip_prefix('<') {
        let mut depth = 0usize;
        for (i, c) in rest.char_indices() {
            match c {
                '<' => depth += 1,
                '>' => depth = depth.saturating_sub(1),
                ' ' if depth == 0 && rest[i..].starts_with(" as ") => return Some(&rest[..i]),
                _ => {}
            }
        }
        return None;
    }
    let mut depth = 0usize;
    let mut cut = None;
    for (i, c) in name.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            ':' if depth == 0 && name[i..].starts_with("::") => cut = Some(i),
            _ => {}
        }
    }
    cut.map(|i| &name[..i])
}

fn handler_types(program: &Program) -> HashSet<TypeId> {
    program
        .actions
        .iter()
        .filter(|a| a.op.is_some())
        .filter_map(|a| {
            if a.params > 0 {
                match program.ty(a.locals[0].ty) {
                    Type::Def(id) => Some(*id),
                    _ => None,
                }
            } else {
                yielded_def(program, &a.body)
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    //! The typed checks alone, the syntactic ones off: each of Fable's counterexamples to the
    //! syntactic checks (rev 2.4 and 2.5) is refused here too.

    use super::super::SKIP_SYNTACTIC;

    const SPEC: &str = "
type Node = 0..3;
type Sent = | Delivered | Lost;
effect Net {
    action new() -> Self;
    action send(self, to: Node) -> (Self, Sent);
}
struct Bag { flight: Set<Node> }
impl Net for Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
}
struct State { n: Int, net: any Net }
impl State {
    action init() -> State { let net = Net::new(); State { n: 0, net } }
    action other(self) -> State { let (h, r) = self.net.send(2); State { ..self, net: h } }
    action step(self) -> State { STEP }
    fn peek(self) -> Int { PEEK }
}
model m { type Net = Bag; init = State::init; next = State::step; }
";

    fn load(step: &str, peek: &str) -> Result<(), String> {
        let source = SPEC.replace("STEP", step).replace("PEEK", peek);
        SKIP_SYNTACTIC.with(|s| s.set(true));
        let r = crate::load("t.spock", &source, None).map(|_| ()).map_err(|d| d.message);
        SKIP_SYNTACTIC.with(|s| s.set(false));
        r
    }

    const FLAG: &str = "
        struct Flag { sent: Bool }
        impl Net for Flag {
            action new() -> Flag { Flag { sent: false } }
            action send(self, to: Node) -> (Flag, Sent) { (Flag { sent: true }, Sent::Delivered) }
        }
    ";

    fn lower(source: &str) -> Result<spock_ir::Program, spock_syntax::Diagnostic> {
        let previous = SKIP_SYNTACTIC.with(|s| s.replace(true));
        let result = crate::load("effects.spock", source, Some("m"));
        SKIP_SYNTACTIC.with(|s| s.set(previous));
        result
    }

    #[track_caller]
    fn refuses_flag(source: &str, site: &str, position: &str) {
        use spock_syntax::{Diagnostic, Span};

        let lo = source.find(site).unwrap();
        let expected = Diagnostic::new(
            Span::new(lo, lo + site.len()),
            format!(
                "Flag is a handler, so it can't be {position}: only the model's `type T = Flag;` \
                 and Flag's own actions and functions name it, so that the model means the \
                 same whichever implementation it binds"
            ),
        );
        assert_eq!(lower(source).unwrap_err(), expected);
    }

    #[test]
    fn only_an_effect_implementation_is_opaque_when_unselected() {
        use spock_ir::{Type, TypeDefKind, TypeId};

        let field = "spares: Set<Flag>";
        // Store has no impl. Even if every impl is mistaken for a handler, its fields
        // must still be checked (State itself has an inherent impl).
        let source = SPEC
            .replace("STEP", "let (net, s) = self.net.send(1); State { ..self, net }")
            .replace("PEEK", "0")
            .replace("n: Int", "store: Store")
            .replace("n: 0", "store: Store { spares: {} }")
            + FLAG
            + &format!("struct Store {{ {field} }}");
        // The same methods in an inherent impl leave Flag an ordinary data type.
        let ordinary = source.replace("impl Net for Flag", "impl Flag");
        let p = lower(&ordinary).unwrap();
        assert_eq!(p.validate(), Ok(()));
        let field_type = |owner: TypeId, name: &str| {
            let def = p.def(owner);
            let TypeDefKind::Struct(fields) = &def.kind else {
                panic!("expected struct {}", def.name)
            };
            p.ty(fields.iter().find(|f| f.name == name).unwrap().ty)
        };
        let Type::Def(store) = field_type(p.state, "store") else { panic!("expected Store") };
        assert_eq!(p.def(*store).name, "Store");
        let Type::Set(elem) = field_type(*store, "spares") else { panic!("expected set") };
        let Type::Def(id) = p.ty(*elem) else { panic!("expected Flag") };
        assert_eq!(p.def(*id).name, "Flag");

        refuses_flag(&source, field, "a field's type");
    }

    // Only the temporal property calls ready. Flag implements Net but is never bound,
    // so the source carrier check cannot reject its name before typed declarations run.
    fn property_source(items: &str) -> String {
        SPEC.replace("STEP", "self.other()")
            .replace("PEEK", "0")
            .replace("model m {", "model m { properties = [State::progress];")
            + FLAG
            + items
            + " impl State { fn progress() -> Temporal { eventually(fn(s: State) { ready() }) } }"
    }

    #[track_caller]
    fn property_refuses(items: &str, site: &str, position: &str) {
        let source = property_source(items);
        let unused = source.replace("properties = [State::progress];", "");
        let ordinary = source.replace("impl Net for Flag", "impl Flag");
        for valid in [unused, ordinary] {
            assert_eq!(lower(&valid).unwrap().validate(), Ok(()));
        }
        refuses_flag(&source, site, position);
    }

    #[test]
    fn temporal_property_reaches_a_function_result() {
        property_refuses(
            "fn spares() -> Set<Flag> { {} } fn ready() -> Bool { spares().len() == 0 }",
            "fn spares() -> Set<Flag> { {} }",
            "a result type",
        );
    }

    #[test]
    fn nested_types_reach_the_inner_struct_field() {
        // No constructor or local names Cache directly. Each edge is necessary.
        property_refuses(
            "struct Envelope { choice: Choice }
             type Choice = | Empty | Full(Cache);
             struct Cache { spare: Flag }
             fn entries() -> Set<Map<Node, (Bool, Envelope)>> { {} }
             fn ready() -> Bool { entries().len() == 0 }",
            "spare: Flag",
            "a field's type",
        );
    }

    #[test]
    fn a_user_variant_reports_its_payload() {
        // Declare Envelope first so a check that expands every variant at its use
        // would blame choice before reaching the actual payload.
        property_refuses(
            "struct Envelope { choice: Choice }
             type Choice = | Empty | Full { item: Flag };
             fn entries() -> Set<Envelope> { {} }
             fn ready() -> Bool { entries().len() == 0 }",
            "item: Flag",
            "a payload's type",
        );
    }

    #[test]
    fn an_option_reports_the_written_field() {
        property_refuses(
            "struct Cache { spare: Option<Flag> }
             fn entries() -> Set<Cache> { {} }
             fn ready() -> Bool { entries().len() == 0 }",
            "spare: Option<Flag>",
            "a field's type",
        );
        // A local creates the same synthetic Some payload without a field to refuse.
        let local =
            property_source("fn ready() -> Bool { let spare: Option<Flag> = None; spare == None }");
        let p = lower(&local).unwrap();
        assert_eq!(p.validate(), Ok(()));
        let ready = p.fns.iter().find(|f| f.name == "ready").unwrap();
        let spare = ready.locals.iter().find(|l| l.name == "spare").unwrap();
        let spock_ir::Type::Def(id) = p.ty(spare.ty) else { panic!("expected Option<Flag>") };
        assert_eq!(p.def(*id).name, "Option<Flag>");
    }

    #[test]
    fn the_typed_checks_alone_refuse_each_counterexample() {
        for (step, peek) in [
            // Opacity: a handler's state read, compared, built, or copied out.
            ("let s = self; require s.n == 0; self", "0"),
            ("require self.net.flight == {}; self", "0"),
            ("require self.peek() > 0; self", "self.net.flight.len()"),
            ("require self.net == self.net; self", "0"),
            ("State { ..self, net: Bag { flight: {} } }", "0"),
            ("let s = State::init(); s", "0"),
            ("State::init()", "0"),
            // Linearity: a handler used twice, or dropped.
            (
                "let (a, r) = self.net.send(1); let (b, t) = self.net.send(2); State { ..self, net: b }",
                "0",
            ),
            ("let s2 = self.other(); let (a, r) = self.net.send(1); State { ..self, net: a }", "0"),
            ("let (a, r) = self.net.send(1); self", "0"),
            ("let (a, r) = self.net.send(1); State { ..self, n: 1 }", "0"),
        ] {
            assert!(load(step, peek).is_err(), "loaded: {step}");
        }
    }

    #[test]
    fn the_typed_checks_accept_the_forms_the_design_allows() {
        for step in [
            "let (a, r) = self.net.send(1); State { ..self, net: a }",
            "let (a, r) = self.net.send(1); let (b, t) = a.send(2); State { ..self, net: b, n: self.n + 1 }",
            "let s2 = self.other(); s2",
            "let s2 = self.other(); let (a, r) = s2.net.send(1); State { ..s2, net: a }",
            "require self.peek() == 0; self.other()",
        ] {
            load(step, "self.n").unwrap_or_else(|m| panic!("{step}\n{m}"));
        }
    }

    /// Fable's rev 2.7 cases (`tests/typed_cases`): with the syntactic walk off, the typed
    /// checks refuse each violation and accept each `ok_` file and the four named below.
    #[test]
    fn the_typed_checks_alone_decide_the_rev_2_7_cases() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/typed_cases");
        let mut wrong = Vec::new();
        let mut entries: Vec<_> =
            std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
        entries.sort();
        for path in entries {
            let name = path.file_stem().unwrap().to_str().unwrap().to_string();
            let source = std::fs::read_to_string(&path).unwrap();
            SKIP_SYNTACTIC.with(|s| s.set(true));
            let r = crate::load("t.spock", &source, Some("m")).map(|_| ()).map_err(|d| d.message);
            SKIP_SYNTACTIC.with(|s| s.set(false));
            // `r_enabled_op_inv`: an invariant no action calls may read handler state. (The
            // commit rule on the lowered program, `s_commit`, is the trait checks' and runs
            // with the walk off too.)
            let ok = name.starts_with("ok_")
                || ["q11_any_dup", "s_ok", "r_enabled_op_inv"].contains(&name.as_str());
            if r.is_ok() != ok {
                wrong.push(format!("{name}: {r:?}"));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
