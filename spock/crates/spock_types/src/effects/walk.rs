//! The check of one action's or function's body: opacity, linearity and commit.

use std::collections::HashMap;

use spock_syntax::{
    Span,
    ast::{
        AnyBody, Binder, Block, Domain, Expr, ExprKind, FnItem, Ident, Path, Pattern, PatternKind,
        Stmt, TypeExprKind,
    },
};

use super::visit::visit_expr;
use super::{Effects, R, err};

/// Where an interface value along a path is now.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Holder {
    /// Still in `self.field`.
    Field,
    /// In the local an op bound.
    Local(String),
    /// Put back into the state being built.
    Placed,
}

/// One interface value along a path: the field it came from (none for a constructor's), its
/// interface, and where it is.
#[derive(Clone, Debug)]
struct Slot<'f> {
    field: Option<&'f str>,
    iface: &'f str,
    holder: Holder,
    /// Where it was made or last moved, for messages.
    span: Span,
}

/// The check of one action or function body.
#[derive(Clone)]
pub(super) struct Walk<'e, 'f> {
    e: &'e Effects<'f>,
    /// The interface fields of `self`'s struct.
    own: HashMap<&'f str, &'f str>,
    /// The struct the body is in.
    owner: Option<&'f str>,
    /// Whether the body may call constructors.
    init: bool,
    slots: Vec<Slot<'f>>,
    /// Interface-valued locals: name to slot.
    locals: HashMap<String, usize>,
    /// The first op on this path, once there is one.
    committed: Option<Span>,
}

impl<'e, 'f> Walk<'e, 'f> {
    pub(super) fn new(e: &'e Effects<'f>, owner: Option<&'f str>, init: bool) -> Self {
        let own = owner.and_then(|o| e.fields.get(o)).cloned().unwrap_or_default();
        let slots = own
            .iter()
            .map(|(f, i)| Slot {
                field: Some(*f),
                iface: i,
                holder: Holder::Field,
                span: Span::default(),
            })
            .collect();
        Walk { e, own, owner, init, slots, locals: HashMap::new(), committed: None }
    }

    pub(super) fn action(&mut self, f: &'f FnItem) -> R<()> {
        if f.self_param.is_none() {
            // `self` names nothing, so no field is in hand.
            self.slots.clear();
        }
        self.step_block(&f.body)
    }

    pub(super) fn pure_block(&self, b: &'f Block) -> R<()> {
        let mut w = self.clone();
        for s in &b.stmts {
            match s {
                Stmt::Let { pattern, value, .. } | Stmt::RequireLet { pattern, value, .. } => {
                    w.expr(value)?;
                    w.shadow(pattern);
                }
                Stmt::Require { cond, .. } => w.expr(cond)?,
            }
        }
        w.expr(&b.tail)
    }

    /// The slot `e` is the interface value of, if it is one.
    fn slot_of(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Field { base, field } if matches!(base.kind, ExprKind::SelfValue) => {
                self.slots.iter().position(|s| s.field == Some(field.text.as_str()))
            }
            ExprKind::Path(p) if p.segments.len() == 1 => {
                self.locals.get(&p.segments[0].text).copied()
            }
            _ => None,
        }
    }

    fn opaque<T>(&self, span: Span, iface: &str) -> R<T> {
        err(
            span,
            format!(
                "this is a {iface}, an interface: it can only receive one of {iface}'s \
                 operations or be put back into the state"
            ),
        )
    }

    /// Checks that `e`, a value and not a step, reads no interface value.
    fn expr(&self, e: &'f Expr) -> R<()> {
        let mut found: Option<R<()>> = None;
        let mut v = |x: &'f Expr| {
            if found.is_some() {
                return;
            }
            if let Some(i) = self.slot_of(x) {
                found = Some(self.opaque(x.span, self.slots[i].iface));
                return;
            }
            if let ExprKind::Binary { op, lhs, rhs } = &x.kind
                && matches!(op, spock_syntax::ast::BinaryOp::Eq | spock_syntax::ast::BinaryOp::Ne)
                && !self.own.is_empty()
                && [lhs, rhs].iter().any(|s| matches!(s.kind, ExprKind::SelfValue))
            {
                found = Some(err(
                    x.span,
                    "a state with an interface field can't be compared: compare its other fields",
                ));
                return;
            }
            if let ExprKind::Call { callee, .. } = &x.kind
                && let ExprKind::Path(p) = &callee.kind
                && p.segments.len() == 2
                && self.e.ifaces.contains_key(p.segments[0].text.as_str())
            {
                found = Some(err(
                    x.span,
                    format!("{} is an action: bind it with `let h = {}(..);`", p.text(), p.text()),
                ));
            }
        };
        visit_expr(e, &mut v);
        found.unwrap_or(Ok(()))
    }

    /// Forgets interface locals that `p` rebinds.
    fn shadow(&mut self, p: &Pattern) {
        let mut names = Vec::new();
        pattern_names(p, &mut names);
        for n in names {
            self.locals.remove(&n);
        }
    }

    fn commit_error<T>(&self, span: Span, what: &str) -> R<T> {
        err(
            span,
            format!(
                "{what} after an operation: an action that has done an operation must finish, \
                 so failures after the first operation are results, matched with `match`"
            ),
        )
    }

    fn step_block(&mut self, b: &'f Block) -> R<()> {
        let saved = self.locals.clone();
        for s in &b.stmts {
            self.stmt(s)?;
        }
        let r = self.step(&b.tail);
        self.locals = saved.into_iter().chain(std::mem::take(&mut self.locals)).collect();
        r
    }

    fn stmt(&mut self, s: &'f Stmt) -> R<()> {
        match s {
            Stmt::Require { cond, span } => {
                if self.committed.is_some() {
                    return self.commit_error(*span, "`require`");
                }
                self.expr(cond)
            }
            Stmt::RequireLet { pattern, value, span } => {
                if self.committed.is_some() {
                    return self.commit_error(*span, "`require let`");
                }
                self.expr(value)?;
                self.shadow(pattern);
                Ok(())
            }
            Stmt::Let { pattern, value, span, .. } => self.let_stmt(pattern, value, *span),
        }
    }

    fn let_stmt(&mut self, pattern: &'f Pattern, value: &'f Expr, span: Span) -> R<()> {
        // `let h = Net::new(..);`
        if let ExprKind::Call { callee, args } = &value.kind
            && let ExprKind::Path(p) = &callee.kind
            && p.segments.len() == 2
            && let Some(iface) =
                self.e.ifaces.get_key_value(p.segments[0].text.as_str()).map(|(k, _)| *k)
        {
            if p.segments[1].text != "new" {
                return err(p.span, format!("{}'s operations other than `new` take `self`", iface));
            }
            if !self.init {
                return err(value.span, format!("only the model's `init` makes a {iface}"));
            }
            for a in args {
                self.expr(&a.value)?;
            }
            let PatternKind::Path(name) = &pattern.kind else {
                return err(pattern.span, "a constructor's result is bound to a name");
            };
            self.slots.push(Slot {
                field: None,
                iface,
                holder: Holder::Local(name.text()),
                span: value.span,
            });
            self.locals.insert(name.text(), self.slots.len() - 1);
            return Ok(());
        }
        // `let (h, r) = recv.op(..);`
        if let ExprKind::Method { receiver, method, args } = &value.kind
            && let Some(slot) = self.slot_of(receiver)
        {
            let iface = self.slots[slot].iface;
            let Some(op) = self.e.op(iface, &method.text) else {
                return err(method.span, format!("{iface} has no operation {}", method.text));
            };
            let expected = match &receiver.kind {
                ExprKind::Field { field, .. } => Holder::Field
                    .eq(&self.slots[slot].holder)
                    .then_some(())
                    .ok_or(field.text.clone()),
                ExprKind::Path(p) => (self.slots[slot].holder == Holder::Local(p.text()))
                    .then_some(())
                    .ok_or(p.text()),
                _ => unreachable!("slot_of matched"),
            };
            if let Err(name) = expected {
                return err(
                    receiver.span,
                    format!(
                        "{name} is a {iface} that an operation already used: the next operation \
                         takes the {iface} the last one returned"
                    ),
                );
            }
            for a in args {
                self.expr(&a.value)?;
            }
            let handle = match (&pattern.kind, &op.ret.kind) {
                (PatternKind::Path(name), TypeExprKind::Path(..)) => Some((name.text(), None)),
                (PatternKind::Tuple(ps), TypeExprKind::Tuple(_)) if ps.len() == 2 => {
                    match &ps[0].kind {
                        PatternKind::Path(name) => Some((name.text(), Some(&ps[1]))),
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((name, rest)) = handle else {
                return err(
                    pattern.span,
                    format!(
                        "bind {}'s result as `let {}`, naming the {iface} it returns",
                        method.text,
                        if matches!(op.ret.kind, TypeExprKind::Tuple(_)) {
                            "(h, r) = .."
                        } else {
                            "h = .."
                        }
                    ),
                );
            };
            if let Some(rest) = rest {
                if self.committed.is_some() && refutable(rest) {
                    return self.commit_error(rest.span, "a refutable `let`");
                }
                self.shadow(rest);
            }
            // Earlier locals of the slot stay interface values, used up.
            self.slots[slot].holder = Holder::Local(name.clone());
            self.slots[slot].span = value.span;
            self.locals.insert(name, slot);
            self.committed.get_or_insert(value.span);
            return Ok(());
        }
        // `let x = one_of(s);`
        if let ExprKind::Call { callee, args } = &value.kind
            && matches!(&callee.kind, ExprKind::Path(p) if p.text() == "one_of")
            && self.committed.is_some()
            && !args.first().is_some_and(|a| nonempty_literal(&a.value))
        {
            return self.commit_error(span, "`one_of` over a set that may be empty");
        }
        if self.committed.is_some() && refutable(pattern) {
            return self.commit_error(pattern.span, "a refutable `let`");
        }
        self.expr(value)?;
        self.shadow(pattern);
        Ok(())
    }

    /// Checks the step `e`: a state the action yields, an action it tail-calls, or a choice.
    fn step(&mut self, e: &'f Expr) -> R<()> {
        match &e.kind {
            ExprKind::Block(b) => self.step_block(b),
            ExprKind::If { cond, then, otherwise } => {
                self.expr(cond)?;
                self.clone().step_block(then)?;
                match otherwise {
                    Some(o) => self.clone().step(o),
                    None => Ok(()),
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee)?;
                for arm in arms {
                    let mut w = self.clone();
                    w.shadow(&arm.pattern);
                    w.step(&arm.body)?;
                }
                Ok(())
            }
            ExprKind::Any { binders, body } => {
                let mut w = self.clone();
                w.binders(binders)?;
                match body {
                    AnyBody::Arms(arms) => {
                        for a in arms {
                            w.clone().step(a)?;
                        }
                        Ok(())
                    }
                    AnyBody::Block(b) => w.step_block(b),
                }
            }
            ExprKind::Random { set, outcome, .. } => {
                self.expr(set)?;
                self.clone().step_block(outcome)
            }
            ExprKind::Tuple(parts) if !parts.is_empty() => {
                self.step(&parts[0])?;
                parts[1..].iter().try_for_each(|p| self.expr(p))
            }
            ExprKind::Struct { path, fields, base } if self.yields(path) => {
                self.put_back(e.span, fields, base.as_deref())
            }
            ExprKind::Method { receiver, method, args } if self.slot_of(receiver).is_some() => {
                let _ = args;
                err(
                    method.span,
                    format!(
                        "bind {}'s result with `let (h, r) = ..` and put h back into the state",
                        method.text
                    ),
                )
            }
            ExprKind::Method { .. }
            | ExprKind::Call { .. }
            | ExprKind::SelfValue
            | ExprKind::Path(_) => {
                // A tail call, or `self`: every interface value must still be in its field.
                if let Some(s) = self
                    .slots
                    .iter()
                    .find(|s| s.holder != Holder::Field && s.holder != Holder::Placed)
                {
                    return err(
                        e.span,
                        format!(
                            "the {} an operation returned is dropped here: put it back with \
                             `Self {{ {}: h, ..self }}` before taking another step",
                            s.iface,
                            s.field.unwrap_or("..")
                        ),
                    );
                }
                self.expr(e)
            }
            _ => self.expr(e),
        }
    }

    fn binders(&mut self, binders: &'f [Binder]) -> R<()> {
        for b in binders {
            match &b.domain {
                Domain::In(set) => {
                    if self.committed.is_some() && !nonempty_literal(set) {
                        return self.commit_error(b.span, "`any` over a set that may be empty");
                    }
                    self.expr(set)?;
                }
                Domain::Type(_) => {}
            }
            self.shadow(&b.pattern);
        }
        Ok(())
    }

    /// Whether `S { .. }` builds a state of the body's struct: the one interface values go
    /// back into.
    fn yields(&self, path: &Path) -> bool {
        let last = path.last().text.as_str();
        path.segments.len() == 1 && (last == "Self" || Some(last) == self.owner)
    }

    /// Checks that `S { fields, ..base }` puts every interface value back where it belongs.
    fn put_back(
        &mut self,
        span: Span,
        fields: &'f [(Ident, Option<Expr>)],
        base: Option<&'f Expr>,
    ) -> R<()> {
        let mut slots = self.slots.clone();
        for (name, value) in fields {
            let Some(iface) = self.own.get(name.text.as_str()).copied() else {
                match value {
                    Some(v) => self.expr(v)?,
                    None => {
                        if let Some(&i) = self.locals.get(&name.text) {
                            return self.opaque(name.span, self.slots[i].iface);
                        }
                    }
                }
                continue;
            };
            let slot = match value {
                None => self.locals.get(&name.text).copied(),
                Some(v) => self.slot_of(v),
            };
            let Some(slot) = slot else {
                return err(
                    name.span,
                    format!(
                        "{} is a {iface}: give it the {iface} the last operation returned",
                        name.text
                    ),
                );
            };
            let s = &mut slots[slot];
            let fits = match s.field {
                Some(f) => f == name.text,
                None => s.iface == iface,
            };
            let current = match value.as_ref().map(|v| &v.kind) {
                Some(ExprKind::Field { .. }) => s.holder == Holder::Field,
                _ => {
                    matches!(&s.holder, Holder::Local(l) if *l == value.as_ref().map(|v| match &v.kind { ExprKind::Path(p) => p.text(), _ => String::new() }).unwrap_or_else(|| name.text.clone()))
                }
            };
            if !fits || !current {
                return err(
                    name.span,
                    format!("{} must get the {iface} the last operation on it returned", name.text),
                );
            }
            s.holder = Holder::Placed;
        }
        let from_self = base.is_some_and(|b| matches!(b.kind, ExprKind::SelfValue));
        if let Some(b) = base
            && !from_self
        {
            self.expr(b)?;
        }
        for s in &mut slots {
            match &s.holder {
                Holder::Placed => {}
                Holder::Field if from_self => s.holder = Holder::Placed,
                Holder::Field => {}
                Holder::Local(l) => {
                    return err(
                        span,
                        format!(
                            "the {} in {l} is dropped: put it back{}",
                            s.iface,
                            s.field.map(|f| format!(" with `{f}: {l}`")).unwrap_or_default()
                        ),
                    );
                }
            }
        }
        self.slots = slots;
        Ok(())
    }
}

fn nonempty_literal(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Set(items) if !items.is_empty())
}

/// Whether `p` may fail to match: a conservative syntactic reading.
fn refutable(p: &Pattern) -> bool {
    match &p.kind {
        PatternKind::Wild => false,
        PatternKind::Path(path) => path.segments.len() > 1,
        PatternKind::Tuple(ps) => ps.iter().any(refutable),
        _ => true,
    }
}

fn pattern_names(p: &Pattern, out: &mut Vec<String>) {
    match &p.kind {
        PatternKind::Path(path) if path.segments.len() == 1 => out.push(path.text()),
        PatternKind::Positional(_, ps) | PatternKind::Tuple(ps) | PatternKind::Or(ps) => {
            ps.iter().for_each(|p| pattern_names(p, out))
        }
        PatternKind::Named { fields, .. } => {
            for (name, sub) in fields {
                match sub {
                    Some(p) => pattern_names(p, out),
                    None => out.push(name.text.clone()),
                }
            }
        }
        _ => {}
    }
}
