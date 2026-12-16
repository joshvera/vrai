//! The check of one action's or function's body: opacity, linearity and commit.

use std::collections::{HashMap, HashSet};

use spock_syntax::{
    Span,
    ast::{
        AnyBody, Binder, Block, Domain, Expr, ExprKind, FnItem, FnKind, Ident, Path, Pattern,
        PatternKind, Stmt, TypeExpr, TypeExprKind,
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
    /// For a per-key field (`net: Map<Node, Net>`): the local naming the key its instance was
    /// taken at (`self.net[k]`), once one is. One key per path: two keys may be equal.
    keyed: bool,
    key: Option<String>,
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
    /// The local that holds the state the handler is now in, after `let s2 = self.act(..)`;
    /// none while it is `self`.
    cur: Option<String>,
    /// Every local that has held the state: reading their data fields is fine, their handler
    /// is used up unless it is `cur`'s.
    states: HashSet<String>,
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
                keyed: owner.is_some_and(|o| e.keyed.contains(&(o, *f))),
                key: None,
                span: Span::default(),
            })
            .collect();
        Walk {
            e,
            own,
            owner,
            init,
            slots,
            locals: HashMap::new(),
            committed: None,
            cur: None,
            states: HashSet::new(),
        }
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
                Stmt::Let { pattern, value, ty, .. } => {
                    w.ty(ty.as_ref())?;
                    w.expr(value)?;
                    w.shadow(pattern)?;
                }
                Stmt::RequireLet { pattern, value, .. } => {
                    w.expr(value)?;
                    w.shadow(pattern)?;
                }
                Stmt::Require { cond, .. } => w.expr(cond)?,
            }
        }
        w.expr(&b.tail)
    }

    /// The slot `e` is the interface value of, if it is one.
    fn slot_of(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            // `self.net[k]`: the instance at one key of a per-key field.
            ExprKind::Index { base, .. }
                if let ExprKind::Field { base: b, field } = &base.kind
                    && self.is_current(b) =>
            {
                self.slots.iter().position(|s| s.keyed && s.field == Some(field.text.as_str()))
            }
            ExprKind::Field { base, field } if self.is_current(base) => {
                self.slots.iter().position(|s| s.field == Some(field.text.as_str()))
            }
            ExprKind::Path(p) if p.segments.len() == 1 => {
                self.locals.get(&p.segments[0].text).copied()
            }
            _ => None,
        }
    }

    /// Whether `e` is a value of the body's carrier: `self`, or a local that held the state.
    fn is_state(&self, e: &Expr) -> bool {
        let carrier = self.owner.is_some_and(|o| self.e.carriers.contains(o));
        carrier
            && match &e.kind {
                ExprKind::SelfValue => true,
                ExprKind::Path(p) => p.segments.len() == 1 && self.states.contains(&p.text()),
                _ => false,
            }
    }

    /// Whether `e` is the state the handler is in now.
    fn is_current(&self, e: &Expr) -> bool {
        match (&self.cur, &e.kind) {
            (None, ExprKind::SelfValue) => true,
            (Some(c), ExprKind::Path(p)) => p.segments.len() == 1 && p.segments[0].text == *c,
            _ => false,
        }
    }

    /// The kind of the body's struct's method `name`.
    fn method_kind(&self, name: &str) -> Option<FnKind> {
        self.e.methods.get(self.owner?)?.get(name).copied()
    }

    fn stale<T>(&self, span: Span, what: &str) -> R<T> {
        err(
            span,
            format!(
                "{what} is a state whose handler moved to {}: read only its other fields",
                self.cur.as_deref().unwrap_or("self")
            ),
        )
    }

    fn whole<T>(&self, span: Span) -> R<T> {
        let owner = self.owner.unwrap_or("Self");
        let (field, iface) = self.own.iter().next().expect("a carrier");
        err(
            span,
            format!(
                "this {owner} holds a {iface} in {field}: use it only to read a field, call a \
                 method, or as `..base` of the state the action yields"
            ),
        )
    }

    /// Checks a written type: it names no carrier and no handler.
    fn ty(&self, t: Option<&TypeExpr>) -> R<()> {
        let Some(t) = t else { return Ok(()) };
        if self.owner.is_some_and(|o| self.e.handlers.contains(o)) {
            return Ok(());
        }
        let names: HashSet<&str> =
            self.e.carriers.iter().chain(&self.e.handlers).copied().collect();
        match super::mention(t, &names) {
            Some((span, name)) => err(span, self.e.carrier_message(name, "a local's type")),
            None => Ok(()),
        }
    }

    /// Whether `receiver`, the value of slot `i`, is the handler in hand now, so that a read
    /// may take it; the name it was used up under if not.
    fn in_hand(&self, i: usize, receiver: &Expr) -> Result<(), String> {
        let slot = &self.slots[i];
        let ok = match &receiver.kind {
            ExprKind::Index { .. } | ExprKind::Field { .. } => slot.holder == Holder::Field,
            ExprKind::Path(p) => slot.holder == Holder::Local(p.text()),
            _ => false,
        };
        ok.then_some(()).ok_or_else(|| match &receiver.kind {
            ExprKind::Field { field, .. } => field.text.clone(),
            ExprKind::Path(p) => p.text(),
            _ => format!("{}[..]", slot.field.unwrap_or("this")),
        })
    }

    fn used_up<T>(&self, span: Span, name: &str, iface: &str) -> R<T> {
        err(
            span,
            format!(
                "{name} is a {iface} that an operation already used: the next operation \
                 takes the {iface} the last one returned"
            ),
        )
    }

    fn opaque<T>(&self, span: Span, iface: &str) -> R<T> {
        err(
            span,
            format!(
                "this is a {iface}, a trait: it can only receive one of {iface}'s \
                 operations or be put back into the state"
            ),
        )
    }

    /// Checks that `e`, a value and not a step, reads no interface value.
    fn expr(&self, e: &'f Expr) -> R<()> {
        let mut found: Option<R<()>> = None;
        // The state values seen in a place that may hold one, by address.
        let mut allowed: HashSet<*const Expr> = HashSet::new();
        let in_handler = self.owner.is_some_and(|o| self.e.handlers.contains(o));
        // Handler values in hand that receive a read (`self.net.pending()`), by address.
        let mut read: HashSet<*const Expr> = HashSet::new();
        let mut v = |x: &'f Expr| {
            if found.is_some() {
                return;
            }
            if let Some(i) = self.slot_of(x) {
                if !read.contains(&(x as *const Expr)) {
                    found = Some(self.opaque(x.span, self.slots[i].iface));
                }
                return;
            }
            if let ExprKind::Method { receiver, method, .. } = &x.kind
                && let Some(i) = self.slot_of(receiver)
                && let Some(op) = self.e.op(self.slots[i].iface, &method.text)
                && op.read
            {
                if op.spec {
                    found = Some(err(
                        method.span,
                        format!(
                            "{} is a `spec fn`: only invariants, properties and refinement \
                             mappings read it",
                            method.text
                        ),
                    ));
                    return;
                }
                if let Err(name) = self.in_hand(i, receiver) {
                    found = Some(self.used_up(receiver.span, &name, self.slots[i].iface));
                    return;
                }
                read.insert(&**receiver as *const Expr);
                // `self.net.pending()` reads `self` only through its handler.
                let field = match &receiver.kind {
                    ExprKind::Index { base, .. } => base,
                    _ => receiver,
                };
                if let ExprKind::Field { base, .. } = &field.kind {
                    allowed.insert(&**base as *const Expr);
                }
            }
            match &x.kind {
                ExprKind::Field { base, field } if self.is_state(base) => {
                    if self.own.contains_key(field.text.as_str()) {
                        // `slot_of` took the current state's; this is a used-up one.
                        found = Some(self.stale(base.span, "this"));
                        return;
                    }
                    allowed.insert(&**base as *const Expr);
                }
                ExprKind::Method { receiver, method, .. } if self.is_state(receiver) => {
                    match self.method_kind(&method.text) {
                        Some(FnKind::Fn) => {
                            allowed.insert(&**receiver as *const Expr);
                        }
                        _ => {
                            found = Some(err(
                                x.span,
                                format!(
                                    "{} is an action: bind its state with `let s = ..;` or take \
                                     it as the step",
                                    method.text
                                ),
                            ));
                            return;
                        }
                    }
                }
                ExprKind::Call { callee, .. }
                    if let ExprKind::Path(p) = &callee.kind
                        && p.segments.len() == 2
                        && let Some(owner) = Some(p.segments[0].text.as_str())
                            .map(|o| if o == "Self" { self.owner.unwrap_or(o) } else { o })
                        && self.e.carriers.contains(owner)
                        && self
                            .e
                            .methods
                            .get(owner)
                            .and_then(|m| m.get(p.segments[1].text.as_str()))
                            == Some(&FnKind::Action) =>
                {
                    // `State::init()`, or any action of a carrier called by path: a second
                    // state with its own handler.
                    found = Some(err(
                        x.span,
                        format!(
                            "{} is an action of {owner}, which holds a handler: it runs only \
                             as a step of `self` (`self.{}(..)`), or as the model's `init`",
                            p.text(),
                            p.segments[1].text
                        ),
                    ));
                    return;
                }
                ExprKind::Struct { path, .. } if !in_handler && path.segments.len() == 1 => {
                    let last = path.last().text.as_str();
                    let name = if last == "Self" { self.owner.unwrap_or(last) } else { last };
                    if self.e.carriers.contains(name) {
                        found = Some(err(
                            x.span,
                            format!(
                                "a {name} is built only as the state an action yields: it \
                                 holds a handler"
                            ),
                        ));
                        return;
                    }
                }
                _ => {}
            }
            if self.is_state(x) && !allowed.contains(&(x as *const Expr)) {
                found = Some(self.whole(x.span));
                return;
            }
            if !in_handler
                && let Some(seg) = match &x.kind {
                    ExprKind::Struct { path, .. } | ExprKind::Path(path) => path
                        .segments
                        .first()
                        .filter(|s| self.e.handlers.contains(s.text.as_str()))
                        .filter(|_| path.segments.len() <= 2),
                    _ => None,
                }
            {
                found = Some(err(seg.span, self.e.carrier_message(&seg.text, "named")));
                return;
            }
            if let Some(r) = self.binder_types(x) {
                found = Some(r);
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

    /// The error, if any, of a type written in `x`'s binders, closure parameters, or the
    /// `let`s of a block it holds.
    fn binder_types(&self, x: &'f Expr) -> Option<R<()>> {
        let mut types: Vec<&TypeExpr> = Vec::new();
        let binders = |bs: &'f [Binder], out: &mut Vec<&'f TypeExpr>| {
            for b in bs {
                if let Domain::Type(t) = &b.domain {
                    out.push(t);
                }
            }
        };
        let lets = |b: &'f Block, out: &mut Vec<&'f TypeExpr>| {
            for s in &b.stmts {
                if let Stmt::Let { ty: Some(t), .. } = s {
                    out.push(t);
                }
            }
        };
        match &x.kind {
            ExprKind::SetOf { binders: bs, .. }
            | ExprKind::SeqOf { binders: bs, .. }
            | ExprKind::MapOf { binders: bs, .. } => binders(bs, &mut types),
            ExprKind::Quant { binders: bs, body, .. } => {
                binders(bs, &mut types);
                lets(body, &mut types);
            }
            ExprKind::Any { binders: bs, body } => {
                binders(bs, &mut types);
                if let AnyBody::Block(b) = body {
                    lets(b, &mut types);
                }
            }
            ExprKind::Closure { params, ret, .. } => {
                types.extend(params.iter().filter_map(|p| p.ty.as_ref()).chain(ret))
            }
            ExprKind::Block(b) | ExprKind::Within { body: b, .. } => lets(b, &mut types),
            ExprKind::If { then, .. } => lets(then, &mut types),
            ExprKind::Random { outcome, .. } => lets(outcome, &mut types),
            _ => {}
        }
        types.into_iter().map(|t| self.ty(Some(t))).find(|r| r.is_err())
    }

    /// Forgets interface locals that `p` rebinds; a state may not be rebound.
    fn shadow(&mut self, p: &Pattern) -> R<()> {
        let mut names = Vec::new();
        pattern_names(p, &mut names);
        for n in names {
            if self.states.contains(&n) {
                return err(p.span, format!("{n} holds the state: rebinding it drops its handler"));
            }
            self.locals.remove(&n);
        }
        Ok(())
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
                self.shadow(pattern)
            }
            Stmt::Let { pattern, value, span, ty } => {
                self.ty(ty.as_ref())?;
                self.let_stmt(pattern, value, *span)
            }
        }
    }

    fn let_stmt(&mut self, pattern: &'f Pattern, value: &'f Expr, span: Span) -> R<()> {
        // `let b = a;` (a handler in hand) or `let s = self;` (the state it is in): the name
        // moves, and the old one is used up.
        if let PatternKind::Path(new) = &pattern.kind
            && new.segments.len() == 1
        {
            let new = new.text();
            let moved =
                self.slot_of(value).filter(|&i| match (&value.kind, &self.slots[i].holder) {
                    (ExprKind::Path(p), Holder::Local(l)) => p.text() == *l,
                    _ => false,
                });
            if moved.is_some() || (self.is_state(value) && self.is_current(value)) {
                if self.states.contains(&new) || self.locals.contains_key(&new) {
                    return err(pattern.span, format!("{new} already names a state or a handler"));
                }
                match moved {
                    Some(i) => {
                        self.slots[i].holder = Holder::Local(new.clone());
                        self.locals.insert(new, i);
                    }
                    None => {
                        self.states.insert(new.clone());
                        self.cur = Some(new);
                    }
                }
                return Ok(());
            }
        }
        // `let h = Net::new(..);`
        if let ExprKind::Call { callee, args } = &value.kind
            && let ExprKind::Path(p) = &callee.kind
            && p.segments.len() == 2
            && let Some(iface) =
                self.e.ifaces.get_key_value(p.segments[0].text.as_str()).map(|(k, _)| *k)
        {
            if self.e.op(iface, &p.segments[1].text).is_none_or(|op| op.self_param.is_some()) {
                return err(
                    p.span,
                    format!("{iface}'s operations other than its constructor take `self`"),
                );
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
                keyed: false,
                key: None,
                span: value.span,
            });
            self.locals.insert(name.text(), self.slots.len() - 1);
            return Ok(());
        }
        // `let s2 = self.act(..);` or `let (s2, r) = ..`: the handler moves to s2.
        if let ExprKind::Method { receiver, method, args } = &value.kind
            && self.is_state(receiver)
            && self.method_kind(&method.text) == Some(FnKind::Action)
        {
            if !self.is_current(receiver) {
                return self.stale(receiver.span, "this");
            }
            self.all_in_fields(value.span)?;
            for a in args {
                self.expr(&a.value)?;
            }
            let (name, rest) = match &pattern.kind {
                PatternKind::Path(p) if p.segments.len() == 1 => (p.text(), None),
                PatternKind::Tuple(ps)
                    if ps.len() == 2
                        && matches!(&ps[0].kind, PatternKind::Path(p) if p.segments.len() == 1) =>
                {
                    let PatternKind::Path(p) = &ps[0].kind else { unreachable!() };
                    (p.text(), Some(&ps[1]))
                }
                _ => {
                    return err(
                        pattern.span,
                        "bind an action's state to a name: `let s = ..;` or `let (s, r) = ..;`",
                    );
                }
            };
            if let Some(rest) = rest {
                if self.committed.is_some() && refutable(rest) {
                    return self.commit_error(rest.span, "a refutable `let`");
                }
                self.shadow(rest)?;
            }
            if self.states.contains(&name) || self.locals.contains_key(&name) {
                return err(pattern.span, format!("{name} already names a state or a handler"));
            }
            self.states.insert(name.clone());
            self.cur = Some(name);
            return Ok(());
        }
        // `let (h, r) = recv.op(..);`
        if let ExprKind::Method { receiver, method, args } = &value.kind
            && let Some(slot) = self.slot_of(receiver)
            && !self.e.op(self.slots[slot].iface, &method.text).is_some_and(|op| op.read)
        {
            let iface = self.slots[slot].iface;
            let Some(op) = self.e.op(iface, &method.text) else {
                return err(method.span, format!("{iface} has no operation {}", method.text));
            };
            let expected = match &receiver.kind {
                ExprKind::Index { index, .. } => {
                    let ExprKind::Path(k) = &index.kind else {
                        return err(
                            index.span,
                            "a per-key instance is taken at a key a local or parameter names: \
                             `self.f[k]`",
                        );
                    };
                    if k.segments.len() != 1 {
                        return err(index.span, "name the key with a local or parameter");
                    }
                    if self.slots[slot].holder == Holder::Field {
                        self.slots[slot].key = Some(k.text());
                        Ok(())
                    } else {
                        Err(format!("{}[..]", self.slots[slot].field.unwrap_or("this")))
                    }
                }
                ExprKind::Field { field, .. } if self.slots[slot].keyed => Err(field.text.clone()),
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
                self.shadow(rest)?;
            }
            // Earlier locals of the slot stay interface values, used up.
            self.slots[slot].holder = Holder::Local(name.clone());
            self.slots[slot].span = value.span;
            self.locals.insert(name, slot);
            // A ghost slot is threaded linearly but never commits a driver operation.
            if !self.slots[slot].field.is_some_and(|field| field.starts_with('#')) {
                self.committed.get_or_insert(value.span);
            }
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
        self.shadow(pattern)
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
                    w.shadow(&arm.pattern)?;
                    if let Some(guard) = &arm.guard {
                        w.expr(guard)?;
                    }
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
            ExprKind::Struct { path, fields, base, .. } if self.yields(path) => {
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
            _ if self.is_state(e) => {
                // The state itself is the step.
                if !self.is_current(e) {
                    return self.stale(e.span, "this");
                }
                self.all_in_fields(e.span)
            }
            ExprKind::Method { receiver, method, args }
                if self.is_state(receiver)
                    && self.method_kind(&method.text) == Some(FnKind::Action) =>
            {
                // A tail call of the state's own action.
                if !self.is_current(receiver) {
                    return self.stale(receiver.span, "this");
                }
                self.all_in_fields(e.span)?;
                args.iter().try_for_each(|a| self.expr(&a.value))
            }
            ExprKind::Method { .. } | ExprKind::Call { .. } | ExprKind::Path(_) => {
                // A tail call: every interface value must still be in its field.
                self.all_in_fields(e.span)?;
                self.expr(e)
            }
            _ => self.expr(e),
        }
    }

    /// Checks that every interface value is in its field of the current state, where the next
    /// step takes it from.
    fn all_in_fields(&self, span: Span) -> R<()> {
        match self.slots.iter().find(|s| s.holder != Holder::Field && s.holder != Holder::Placed) {
            Some(s) => err(
                span,
                format!(
                    "the {} an operation returned is dropped here: put it back with \
                     `Self {{ {}: h, ..self }}` before taking another step",
                    s.iface,
                    s.field.unwrap_or("..")
                ),
            ),
            None => Ok(()),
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
                Domain::Type(t) => {
                    if self.committed.is_some() && matches!(t.kind, TypeExprKind::Range { .. }) {
                        return self.commit_error(b.span, "`any` over a range that may be empty");
                    }
                    self.ty(Some(t))?
                }
            }
            self.shadow(&b.pattern)?;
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
            if let Some(i) = self.slots.iter().position(|s| s.field == Some(name.text.as_str()))
                && self.slots[i].keyed
            {
                self.put_back_keyed(i, name, value.as_ref(), &mut slots)?;
                continue;
            }
            if let Some(Some(v)) = value.as_ref().map(|v| match &v.kind {
                ExprKind::MapOf { key, value: h, binders } => Some((key, h, binders)),
                _ => None,
            }) {
                // `net: { k -> h for k: Node }`: a constructor's instance at every key.
                let (key, h, binders) = v;
                let one = binders.len() == 1
                    && matches!((&binders[0].pattern.kind, &key.kind), (PatternKind::Path(b), ExprKind::Path(k)) if b.text() == k.text());
                let local = match &h.kind {
                    ExprKind::Path(p) if p.segments.len() == 1 => {
                        self.locals.get(&p.text()).copied()
                    }
                    _ => None,
                };
                match local {
                    Some(l) if one && slots[l].field.is_none() && slots[l].iface == iface => {
                        slots[l].holder = Holder::Placed;
                        continue;
                    }
                    _ => {
                        return err(
                            name.span,
                            format!(
                                "{} holds a {iface} per key: give it `{{ k -> h for k: K }}` with \
                                 h from {iface}::new()",
                                name.text
                            ),
                        );
                    }
                }
            }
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
        let from_self = match base {
            Some(b) if self.is_state(b) => {
                if !self.is_current(b) {
                    return self.stale(b.span, "this `..base`");
                }
                true
            }
            Some(b) => {
                self.expr(b)?;
                false
            }
            None => false,
        };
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

impl<'e, 'f> Walk<'e, 'f> {
    /// `f: self.f.update(k, h)`, where `h` is what the last operation on `self.f[k]` returned,
    /// or the field left as it is (`..self`, or `f: self.f`) when no instance was taken.
    fn put_back_keyed(
        &self,
        i: usize,
        name: &Ident,
        value: Option<&Expr>,
        slots: &mut [Slot<'f>],
    ) -> R<()> {
        let s = &slots[i];
        let wrong = || {
            err(
                name.span,
                format!(
                    "{} holds a {} per key: put the instance back with `{}: self.{}.update(k, h)`, \
                     k the key it was taken at and h what the last operation returned",
                    name.text, s.iface, name.text, name.text
                ),
            )
        };
        let Some(v) = value else { return wrong() };
        if s.holder == Holder::Field {
            // Untouched: `f: self.f`.
            return match &v.kind {
                ExprKind::Field { base, field }
                    if self.is_current(base) && field.text == name.text =>
                {
                    slots[i].holder = Holder::Placed;
                    Ok(())
                }
                _ => wrong(),
            };
        }
        let ExprKind::Method { receiver, method, args } = &v.kind else { return wrong() };
        let on_field = matches!(&receiver.kind, ExprKind::Field { base, field } if self.is_current(base) && field.text == name.text);
        let path = |e: &Expr| match &e.kind {
            ExprKind::Path(p) if p.segments.len() == 1 => Some(p.text()),
            _ => None,
        };
        let fits = on_field
            && method.text == "update"
            && args.len() == 2
            && path(&args[0].value).is_some_and(|k| Some(&k) == s.key.as_ref())
            && path(&args[1].value).is_some_and(|h| s.holder == Holder::Local(h));
        if !fits {
            return wrong();
        }
        slots[i].holder = Holder::Placed;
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
