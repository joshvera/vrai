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

use std::collections::HashSet;

use spock_ir::{
    ActionId, Domain, Expr, ExprKind, FnId, LocalId, Program, Step, Ty, Type, TypeDefKind, TypeId,
};
use spock_syntax::{Diagnostic, Span};

/// Checks `program`, whose operations [`spock_ir::Action::op`] marks.
pub(crate) fn check(program: &Program) -> Result<(), Diagnostic> {
    let handlers = handler_types(program);
    if handlers.is_empty() {
        return Ok(());
    }
    let c = Check { p: program, handlers };
    let mut fns: Vec<FnId> = Vec::new();
    for a in &program.actions {
        if a.op.is_some() || (a.params > 0 && c.is_handler(a.locals[0].ty)) {
            continue; // A handler's own action reads its state.
        }
        let bound: HashSet<LocalId> = a
            .body
            .nodes()
            .filter_map(|s| match s {
                Step::Bind { local, .. } => Some(*local),
                _ => None,
            })
            .collect();
        c.step(&a.body, &bound)?;
        a.body.visit(&mut |e| calls(e, &mut fns), &mut |_| {});
    }
    let mut done: HashSet<FnId> = HashSet::new();
    while let Some(f) = fns.pop() {
        if !done.insert(f) {
            continue;
        }
        let func = &program.fns[f.index()];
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

struct Check<'p> {
    p: &'p Program,
    handlers: HashSet<TypeId>,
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
            Type::Bool | Type::Int | Type::Nat | Type::Range { .. } | Type::BitVec(_) => false,
        }
    }

    fn refuse<T>(&self, span: spock_ir::Span, what: &str) -> Result<T, Diagnostic> {
        let mut d = Diagnostic::new(
            Span { lo: span.lo, hi: span.hi },
            format!(
                "{what}: an interface's handler is only an operation's receiver, a state's \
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

    fn step(&self, s: &Step, bound: &HashSet<LocalId>) -> Result<(), Diagnostic> {
        match s {
            Step::Yield(e) => self.expr(e, true),
            Step::Stop => Ok(()),
            Step::Let { value, then, .. } => {
                // Only what an action bind gave, or a part of it (`let (net, r) = ..`), binds
                // a handler to a new name: an alias (`let s = self`) is refused, so linearity
                // is about names.
                let from_bind =
                    |e: &Expr| matches!(&e.kind, ExprKind::Local(l) if bound.contains(l));
                let part = from_bind(value)
                    || matches!(&value.kind, ExprKind::Component(b, _) if matches!(b.kind, ExprKind::Local(_)));
                self.expr(value, part)?;
                self.step(then, bound)
            }
            Step::OneOf { domain, then, .. } => {
                self.domain(domain)?;
                self.step(then, bound)
            }
            Step::Random { domain, outcome, .. } => {
                self.domain(domain)?;
                self.expr(outcome, true)
            }
            Step::Any(arms) => arms.iter().try_for_each(|a| self.step(a, bound)),
            Step::If { cond, then, otherwise } => {
                self.expr(cond, false)?;
                self.step(then, bound)?;
                self.step(otherwise, bound)
            }
            Step::Match { scrutinee, arms } => {
                // Taking a tuple apart: `let (net, r) = ..`.
                let tuple = matches!(self.p.ty(scrutinee.ty), Type::Tuple(_));
                self.expr(scrutinee, tuple)?;
                arms.iter().try_for_each(|(_, a)| self.step(a, bound))
            }
            Step::Bind { action, args, then, .. } => {
                self.bind_args(*action, args)?;
                self.step(then, bound)
            }
        }
    }

    /// An action's arguments: the receiver may hold a handler (the state, or the handler an
    /// operation takes), no other argument may.
    fn bind_args(&self, action: ActionId, args: &[Expr]) -> Result<(), Diagnostic> {
        let a = &self.p.actions[action.index()];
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
            // A method of the state: `self.holders()`, `self.enabled_x()`.
            ExprKind::Call(_, args) | ExprKind::Enabled(_, args) => {
                args.iter().enumerate().try_for_each(|(i, a)| self.expr(a, i == 0))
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
pub(crate) fn linear(program: &Program) -> Result<(), Diagnostic> {
    let handlers = handler_types(program);
    if handlers.is_empty() {
        return Ok(());
    }
    let c = Check { p: program, handlers };
    for a in &program.actions {
        if a.op.is_some() || (a.params > 0 && c.is_handler(a.locals[0].ty)) {
            continue;
        }
        let mut held = Held::default();
        if a.params > 0 {
            held.fresh(&c, LocalId(0), a.locals[0].ty, a.span)?;
        }
        c.linear_step(a, &a.body, held)?;
    }
    Ok(())
}

/// The handlers a body holds: (local, path into its value), and how often each was used.
#[derive(Clone, Default)]
struct Held {
    uses: Vec<(LocalId, Vec<u32>, u32)>,
}

impl Held {
    fn fresh(
        &mut self,
        c: &Check<'_>,
        l: LocalId,
        ty: Ty,
        span: spock_ir::Span,
    ) -> Result<(), Diagnostic> {
        for path in c.paths(ty, span)? {
            self.uses.push((l, path, 0));
        }
        Ok(())
    }
}

impl Check<'_> {
    /// The paths to the handlers inside a value of `ty`.
    fn paths(&self, ty: Ty, span: spock_ir::Span) -> Result<Vec<Vec<u32>>, Diagnostic> {
        if self.is_handler(ty) {
            return Ok(vec![Vec::new()]);
        }
        if !self.tainted(ty) {
            return Ok(Vec::new());
        }
        let parts: Vec<Ty> = match self.p.ty(ty) {
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Struct(fields) => fields.iter().map(|f| f.ty).collect(),
                _ => return self.refuse(span, "a variant that holds a handler"),
            },
            Type::Tuple(ts) => ts.clone(),
            _ => return self.refuse(span, "a collection that holds a handler"),
        };
        let mut out = Vec::new();
        for (i, t) in parts.into_iter().enumerate() {
            for mut p in self.paths(t, span)? {
                p.insert(0, i as u32);
                out.push(p);
            }
        }
        Ok(out)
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
    fn consume(&self, e: &Expr, held: &mut Held) -> Result<(), Diagnostic> {
        if !self.tainted(e.ty) {
            return Ok(());
        }
        if let Some((l, prefix)) = Self::place(e) {
            return self.use_prefix(l, &prefix, &[], e.span, held);
        }
        match &e.kind {
            ExprKind::Struct(_, parts) | ExprKind::Tuple(parts) => {
                parts.iter().try_for_each(|x| self.consume(x, held))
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
                match Self::place(base) {
                    Some((l, prefix)) => self.use_prefix(l, &prefix, &skip, base.span, held)?,
                    None => return self.refuse(base.span, "an update of a state that isn't named"),
                }
                updates.iter().try_for_each(|(_, v)| self.consume(v, held))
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
        held: &mut Held,
    ) -> Result<(), Diagnostic> {
        let mut any = false;
        for (hl, path, n) in &mut held.uses {
            if *hl != l || !path.starts_with(prefix) {
                continue;
            }
            any = true;
            let rest = &path[prefix.len()..];
            if skip.iter().any(|s| rest.starts_with(s)) {
                continue;
            }
            *n += 1;
            if *n > 1 {
                return self.refuse(span, "this handler was already used on this path");
            }
        }
        if !any {
            return self.refuse(span, "this is no handler the body holds");
        }
        Ok(())
    }

    fn linear_step(
        &self,
        a: &spock_ir::Action,
        s: &Step,
        mut held: Held,
    ) -> Result<(), Diagnostic> {
        match s {
            Step::Stop => Ok(()),
            Step::Yield(e) => {
                self.consume(e, &mut held)?;
                match held.uses.iter().find(|(_, _, n)| *n != 1) {
                    Some(_) => self.refuse(
                        e.span,
                        "a handler is dropped on this path: put it back into the state",
                    ),
                    None => Ok(()),
                }
            }
            Step::Let { local, value, then } => {
                if self.tainted(value.ty) {
                    self.consume(value, &mut held)?;
                    held.fresh(self, *local, value.ty, value.span)?;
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
            Step::Bind { local, args, then, .. } => {
                if let Some(first) = args.first() {
                    self.consume(first, &mut held)?;
                }
                held.fresh(self, *local, a.locals[local.index()].ty, a.span)?;
                self.linear_step(a, then, held)
            }
        }
    }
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
interface Net {
    action new() -> Net;
    action send(self, to: Node) -> (Net, Sent);
}
struct Bag { flight: Set<Node> }
impl Bag {
    action new() -> Bag { Bag { flight: {} } }
    action send(self, to: Node) -> (Bag, Sent) { (Bag { flight: self.flight | {to} }, Sent::Delivered) }
}
struct State { n: Int, net: Net }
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
}
