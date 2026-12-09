//! Ambient effect fields (the hybrid surface of `docs/ambient-effects.md`): a struct field
//! written `effect net: Net` is ambient inside the struct's own actions. An action calls
//! `net.send(..)` and gets the operation's result alone; it never binds, renames or puts back
//! the handler. A per-key field `effect logs: Map<Node, Log>` is called as `logs[k].append(..)`.
//!
//! [`desugar`] rewrites the file into today's explicit form (F0014 §1) before any check runs,
//! so every later layer (both Rust checks, lowering, the IR, traces, certificates, Lean
//! Discipline) sees only the explicit form:
//!
//! - `let r = net.op(a);` becomes `let (net, r) = H.op(a);` and `net.op(a);` (an operation
//!   that returns only the handler) becomes `let net = H.op(a);`, where `H` is `self.net` for
//!   the first operation on a path and the local `net` after it.
//! - For a per-key field, `H` is `self.logs[k]` and then the local `logs`; every operation on
//!   one path uses the same key, written as the same local.
//! - Every state an action yields after an operation gets the handler back: a `State { .. }`
//!   or `Self { .. }` literal gets `net` (or `logs: self.logs.update(k, logs)`) added last,
//!   and `self` becomes `State { ..self, net }`. Any other yield after an operation, such as a
//!   sub-action `self.pass(n)`, is refused.
//! - An action without `self` (a constructor such as `init`) gets `let net = Net::new();`
//!   after its own statements, and each `State { .. }` literal it yields without `..base` gets `net` (or
//!   `logs: { k -> logs for k: K }`).
//!
//! Implicit rebinding is safe because a carrier state is never a value: `self` in a yield
//! after an operation means the current state, and the carrier rules (opacity, no state as a
//! value) keep an action from observing the difference. The rewrite names each new handler
//! local after its field, which no user local may shadow, so the names cannot capture.

use std::collections::{HashMap, HashSet};

use spock_syntax::{
    Diagnostic, Span,
    ast::{
        AnyBody, Arg, Arm, Binder, Block, Domain, Expr, ExprKind, File, FnItem, FnKind, Ident,
        InterfaceItem, Item, Path, Pattern, PatternKind, Stmt, TypeExpr, TypeExprKind,
    },
};

use super::{R, err, field_iface, visit::visit_expr};

/// An ambient field of a struct.
#[derive(Clone)]
struct Ambient {
    name: String,
    iface: String,
    /// The key type of a per-key field, `Node` of `Map<Node, Log>`.
    key: Option<TypeExpr>,
}

/// The handler of a field along the current path, once an operation has run on it.
#[derive(Clone)]
struct Cur {
    /// The key a per-key field's operations use, as its local's name and where it is written.
    key: Option<Ident>,
    /// The last operation's span: the put-back points at it.
    at: Span,
    /// The last operation as written, `net.send`, for messages.
    op: String,
}

/// What a path has done so far.
#[derive(Clone, Default)]
struct Env {
    /// The handlers of the fields an operation ran on.
    cur: HashMap<String, Cur>,
    /// A sub-action whose state a `let` bound (`let t = self.pass(n);`): that state carries
    /// the handler, so this path can't also run an operation.
    sub: Option<String>,
}

/// The file with its ambient fields desugared, or `None` when no struct has one.
pub(super) fn desugar(file: &File, ifaces: &HashMap<&str, &InterfaceItem>) -> R<Option<File>> {
    let mut structs: HashMap<String, Vec<Ambient>> = HashMap::new();
    for item in &file.items {
        let Item::Struct(s) = item else { continue };
        for f in s.fields.iter().filter(|f| f.effect.is_some()) {
            let Some((iface, keyed)) = field_iface(&f.ty, ifaces) else {
                return err(
                    f.ty.span,
                    format!(
                        "effect field {} needs an interface type, or a map to one: \
                         `effect {}: Net`",
                        f.name.text, f.name.text
                    ),
                );
            };
            let key = keyed.then(|| match &f.ty.kind {
                TypeExprKind::Path(_, args) => args[0].clone(),
                _ => unreachable!("a per-key field is a map"),
            });
            structs.entry(s.name.text.clone()).or_default().push(Ambient {
                name: f.name.text.clone(),
                iface: iface.to_string(),
                key,
            });
        }
    }
    if structs.is_empty() {
        return Ok(None);
    }
    let mut out = file.clone();
    for item in &mut out.items {
        match item {
            Item::Struct(s) => s.fields.iter_mut().for_each(|f| f.effect = None),
            Item::Impl(i) => {
                let Some(fields) = structs.get(&i.ty.text) else { continue };
                let actions = i
                    .items
                    .iter()
                    .filter(|f| f.kind == FnKind::Action)
                    .map(|f| f.name.text.clone())
                    .collect();
                let cx = Cx { owner: &i.ty, actions, fields, ifaces };
                for f in &mut i.items {
                    cx.item(f)?;
                }
            }
            _ => {}
        }
    }
    Ok(Some(out))
}

struct Cx<'a> {
    /// The struct of the `impl`.
    owner: &'a Ident,
    /// The names of the `impl`'s actions.
    actions: HashSet<String>,
    fields: &'a [Ambient],
    ifaces: &'a HashMap<&'a str, &'a InterfaceItem>,
}

impl Cx<'_> {
    fn field(&self, name: &str) -> Option<&Ambient> {
        self.fields.iter().find(|f| f.name == name)
    }

    fn item(&self, f: &mut FnItem) -> R<()> {
        if f.kind == FnKind::Fn {
            // Functions read handler state as `self.net`, as in the explicit form.
            return Ok(());
        }
        for p in &f.params {
            self.binds(&Pattern { kind: PatternKind::Path(one(&p.name)), span: p.span })?;
        }
        if f.self_param.is_none() {
            return self.constructor(&mut f.body);
        }
        f.body = self.block(&f.body, &Env::default())?;
        Ok(())
    }

    /// `init`: a fresh handler for every ambient field, in every struct it builds.
    fn constructor(&self, body: &mut Block) -> R<()> {
        self.no_ops_block(body)?;
        let at = body.span;
        let mut lets = Vec::new();
        for a in self.fields {
            // `let net = Net::new();`
            let ctor = Path { segments: vec![ident(&a.iface, at), ident("new", at)], span: at };
            let call = expr(
                ExprKind::Call { callee: Box::new(expr(ExprKind::Path(ctor), at)), args: vec![] },
                at,
            );
            lets.push(Stmt::Let { pattern: bind(&a.name, at), ty: None, value: call, span: at });
        }
        // Last, just before the state is built, as hand-threaded models write it.
        body.stmts.append(&mut lets);
        self.fill_inits(&mut body.tail)
    }

    fn fill_inits(&self, e: &mut Expr) -> R<()> {
        match &mut e.kind {
            ExprKind::Block(b) => self.fill_inits(&mut b.tail),
            ExprKind::If { then, otherwise, .. } => {
                self.fill_inits(&mut then.tail)?;
                otherwise.as_mut().map_or(Ok(()), |o| self.fill_inits(o))
            }
            ExprKind::Match { arms, .. } => {
                arms.iter_mut().try_for_each(|a| self.fill_inits(&mut a.body))
            }
            ExprKind::Any { body: AnyBody::Arms(xs), .. } => {
                xs.iter_mut().try_for_each(|x| self.fill_inits(x))
            }
            ExprKind::Any { body: AnyBody::Block(b), .. } => self.fill_inits(&mut b.tail),
            ExprKind::Struct { path, fields, base: None } if self.is_owner(path) => {
                let at = e.span;
                for a in self.fields {
                    // `{ k -> logs for k: Node }`
                    let value = a.key.as_ref().map(|k| {
                        expr(
                            ExprKind::MapOf {
                                key: Box::new(local("k", at)),
                                value: Box::new(local(&a.name, at)),
                                binders: vec![Binder {
                                    pattern: bind("k", at),
                                    domain: Domain::Type(k.clone()),
                                    span: at,
                                }],
                            },
                            at,
                        )
                    });
                    fields.push((ident(&a.name, at), value));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// `self.pass(n)` when `pass` is an action of the struct: its name.
    fn sub_action(&self, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Method { receiver, method, .. }
                if matches!(receiver.kind, ExprKind::SelfValue)
                    && self.actions.contains(&method.text) =>
            {
                Some(format!("self.{}", method.text))
            }
            _ => None,
        }
    }

    fn is_owner(&self, p: &Path) -> bool {
        matches!(p.segments.as_slice(), [s] if s.text == "Self" || s.text == self.owner.text)
    }

    fn block(&self, b: &Block, env: &Env) -> R<Block> {
        let mut env = env.clone();
        let mut stmts = Vec::new();
        for s in &b.stmts {
            match s {
                Stmt::Let { pattern, ty, value, span } => {
                    if let Some(op) = self.op(value)? {
                        if ty.is_some() {
                            return err(
                                *span,
                                "an operation's result takes no type annotation yet",
                            );
                        }
                        let ret = self.ret(&op)?;
                        if !ret {
                            return err(
                                op.call.span,
                                format!(
                                    "{}.{} returns no result: write it as a statement, `{}.{}(..);`",
                                    op.field.name, op.method.text, op.field.name, op.method.text
                                ),
                            );
                        }
                        self.binds(pattern)?;
                        stmts.push(self.emit(&op, Some(pattern.clone()), &mut env)?);
                    } else {
                        self.no_ops(value)?;
                        self.binds(pattern)?;
                        if let Some(sub) = self.sub_action(value) {
                            if let Some(cur) = env.cur.values().next() {
                                return err(value.span, sub_and_op(&sub, &cur.op));
                            }
                            env.sub = Some(sub);
                        }
                        stmts.push(s.clone());
                    }
                }
                Stmt::Expr { expr: e, span } => {
                    let Some(op) = self.op(e)? else { return Err(super::stray_statement(*span)) };
                    let ret = self.ret(&op)?;
                    let pat = ret.then(|| Pattern { kind: PatternKind::Wild, span: op.call.span });
                    stmts.push(self.emit(&op, pat, &mut env)?);
                }
                Stmt::Require { cond, .. } => {
                    self.no_ops(cond)?;
                    stmts.push(s.clone());
                }
                Stmt::RequireLet { pattern, value, .. } => {
                    self.no_ops(value)?;
                    self.binds(pattern)?;
                    stmts.push(s.clone());
                }
            }
        }
        let tail = self.tail(&b.tail, &env)?;
        Ok(Block { stmts, tail: Box::new(tail), span: b.span })
    }

    /// The `let` an operation desugars to, binding the field's name to the new handler.
    fn emit(&self, op: &Op<'_>, result: Option<Pattern>, env: &mut Env) -> R<Stmt> {
        let at = op.call.span;
        let name = &op.field.name;
        if let Some(sub) = &env.sub {
            return err(at, sub_and_op(sub, &format!("{name}.{}", op.method.text)));
        }
        let receiver = match (env.cur.get(name), &op.field.key, op.key) {
            (None, None, None) => field_of_self(name, at),
            (None, Some(_), Some(k)) => {
                let ExprKind::Path(p) = &k.kind else { return key_not_local(k, name) };
                let [_] = p.segments.as_slice() else { return key_not_local(k, name) };
                expr(
                    ExprKind::Index {
                        base: Box::new(field_of_self(name, at)),
                        index: Box::new(k.clone()),
                    },
                    at,
                )
            }
            (Some(cur), _, key) => {
                if let (Some(was), Some(k)) = (&cur.key, key) {
                    let same = matches!(&k.kind, ExprKind::Path(p) if p.text() == was.text);
                    if !same {
                        return err(
                            k.span,
                            format!(
                                "a second key of {name} on this path (the first is {}): one key \
                                 per path for now",
                                was.text
                            ),
                        );
                    }
                }
                local(name, at)
            }
            (None, None, Some(k)) => {
                return err(
                    k.span,
                    format!(
                        "{name} holds one handler, not one per key: `{name}.{}(..)`",
                        op.method.text
                    ),
                );
            }
            (None, Some(_), None) => {
                return err(
                    at,
                    format!("{name} holds one handler per key: `{name}[k].{}(..)`", op.method.text),
                );
            }
        };
        let key = match (env.cur.get(name), op.key) {
            (Some(cur), _) => cur.key.clone(),
            (None, Some(Expr { kind: ExprKind::Path(p), .. })) => Some(p.segments[0].clone()),
            (None, _) => None,
        };
        env.cur.insert(name.clone(), Cur { key, at, op: format!("{name}.{}", op.method.text) });
        let value = expr(
            ExprKind::Method {
                receiver: Box::new(receiver),
                method: op.method.clone(),
                args: op.args.to_vec(),
            },
            at,
        );
        let handle = bind(name, at);
        let pattern = match result {
            None => handle,
            Some(r) => Pattern { kind: PatternKind::Tuple(vec![handle, r]), span: at },
        };
        Ok(Stmt::Let { pattern, ty: None, value, span: at })
    }

    /// A state the action yields, with the handlers of `env` put back.
    fn tail(&self, e: &Expr, env: &Env) -> R<Expr> {
        let kind = match &e.kind {
            ExprKind::Block(b) => ExprKind::Block(self.block(b, env)?),
            ExprKind::If { cond, then, otherwise } => {
                self.no_ops(cond)?;
                ExprKind::If {
                    cond: cond.clone(),
                    then: self.block(then, env)?,
                    otherwise: otherwise
                        .as_ref()
                        .map(|o| self.tail(o, env).map(Box::new))
                        .transpose()?,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.no_ops(scrutinee)?;
                let arms = arms
                    .iter()
                    .map(|a| {
                        self.binds(&a.pattern)?;
                        Ok(Arm {
                            pattern: a.pattern.clone(),
                            body: self.tail(&a.body, env)?,
                            span: a.span,
                        })
                    })
                    .collect::<R<Vec<_>>>()?;
                ExprKind::Match { scrutinee: scrutinee.clone(), arms }
            }
            ExprKind::Any { binders, body } => {
                self.no_ops_binders(binders)?;
                let body = match body {
                    AnyBody::Arms(xs) => {
                        AnyBody::Arms(xs.iter().map(|x| self.tail(x, env)).collect::<R<_>>()?)
                    }
                    AnyBody::Block(b) => AnyBody::Block(self.block(b, env)?),
                };
                ExprKind::Any { binders: binders.clone(), body }
            }
            ExprKind::Struct { path, fields, base } if self.is_owner(path) => {
                for (name, value) in fields {
                    if let Some(a) = self.field(&name.text) {
                        return err(
                            name.span,
                            format!(
                                "{} is an effect field: {}'s actions don't give it, the handler \
                                 an operation returns is put back for them",
                                a.name, self.owner.text
                            ),
                        );
                    }
                    if let Some(v) = value {
                        self.no_ops(v)?;
                    }
                }
                if let Some(b) = base {
                    self.no_ops(b)?;
                }
                let mut fields = fields.clone();
                fields.extend(self.put_backs(env));
                ExprKind::Struct { path: path.clone(), fields, base: base.clone() }
            }
            ExprKind::SelfValue if !env.cur.is_empty() => ExprKind::Struct {
                path: one(&ident(&self.owner.text, e.span)),
                fields: self.put_backs(env),
                base: Some(Box::new(e.clone())),
            },
            _ => {
                if let Some(cur) = env.cur.values().next() {
                    return err(
                        e.span,
                        format!(
                            "after `{}`, an action yields `self` or a `{} {{ .. }}` literal, \
                             which get the handler back; this yield would drop it",
                            cur.op, self.owner.text
                        ),
                    );
                }
                self.no_ops(e)?;
                return Ok(e.clone());
            }
        };
        Ok(Expr { kind, span: e.span })
    }

    /// `net` and `logs: self.logs.update(k, logs)` for the fields `env` has handlers of, in
    /// the struct's field order.
    fn put_backs(&self, env: &Env) -> Vec<(Ident, Option<Expr>)> {
        self.fields
            .iter()
            .filter_map(|a| {
                let cur = env.cur.get(&a.name)?;
                let at = cur.at;
                let value = cur.key.as_ref().map(|k| {
                    expr(
                        ExprKind::Method {
                            receiver: Box::new(field_of_self(&a.name, at)),
                            method: ident("update", at),
                            args: vec![
                                Arg { name: None, value: local(&k.text, k.span) },
                                Arg { name: None, value: local(&a.name, at) },
                            ],
                        },
                        at,
                    )
                });
                Some((ident(&a.name, at), value))
            })
            .collect()
    }

    /// `e` as an operation on an ambient field, if it is one.
    fn op<'e>(&'e self, e: &'e Expr) -> R<Option<Op<'e>>> {
        let ExprKind::Method { receiver, method, args } = &e.kind else { return Ok(None) };
        let (name, key) = match &receiver.kind {
            ExprKind::Path(p) => (p, None),
            ExprKind::Index { base, index } => match &base.kind {
                ExprKind::Path(p) => (p, Some(&**index)),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let [name] = name.segments.as_slice() else { return Ok(None) };
        let Some(field) = self.field(&name.text) else { return Ok(None) };
        for a in args {
            self.no_ops(&a.value)?;
        }
        if let Some(k) = key {
            self.no_ops(k)?;
        }
        Ok(Some(Op { field, key, method, args, call: e }))
    }

    /// Whether the operation returns a result besides the handler.
    fn ret(&self, op: &Op<'_>) -> R<bool> {
        let decl = self.ifaces[op.field.iface.as_str()];
        let Some(sig) =
            decl.ops.iter().find(|o| o.name.text == op.method.text && o.self_param.is_some())
        else {
            return err(
                op.method.span,
                format!("{} has no operation {} on a handler", op.field.iface, op.method.text),
            );
        };
        Ok(matches!(sig.ret.kind, TypeExprKind::Tuple(_)))
    }

    fn no_ops_binders(&self, binders: &[Binder]) -> R<()> {
        for b in binders {
            self.binds(&b.pattern)?;
            if let Domain::In(x) = &b.domain {
                self.no_ops(x)?;
            }
        }
        Ok(())
    }

    fn no_ops_block(&self, b: &Block) -> R<()> {
        self.no_ops(&Expr { kind: ExprKind::Block(b.clone()), span: b.span })
    }

    /// Refuses an operation, a bare field name or `self.net` inside `e`: in an action, an
    /// ambient field is only the receiver of an operation that is a whole `let` value or
    /// statement.
    fn no_ops(&self, e: &Expr) -> R<()> {
        let mut found: Option<Diagnostic> = None;
        visit_expr(e, &mut |x| {
            if found.is_some() {
                return;
            }
            let hit = match &x.kind {
                ExprKind::Path(p) => match p.segments.as_slice() {
                    [s] => self.field(&s.text).map(|a| {
                        format!(
                            "{} is an effect field: in {}'s actions it is only the receiver of \
                             an operation, `{}.op(..)`, written as a whole `let` value or \
                             statement",
                            a.name, self.owner.text, a.name
                        )
                    }),
                    _ => None,
                },
                ExprKind::Field { base, field } if matches!(base.kind, ExprKind::SelfValue) => {
                    self.field(&field.text).map(|a| {
                        format!(
                            "{} is ambient in {}'s actions: call `{}.op(..)`; only functions \
                             and properties read `self.{}`",
                            a.name, self.owner.text, a.name, a.name
                        )
                    })
                }
                _ => None,
            };
            if let Some(message) = hit {
                found = Some(Diagnostic::new(x.span, message));
            }
        });
        found.map_or(Ok(()), Err)
    }

    /// Refuses a pattern that binds an ambient field's name.
    fn binds(&self, p: &Pattern) -> R<()> {
        let mut bad = None;
        names(p, &mut |id| {
            if bad.is_none() && self.field(&id.text).is_some() {
                bad = Some(id.clone());
            }
        });
        match bad {
            Some(id) => err(
                id.span,
                format!(
                    "{} names {}'s effect field, so a local can't: pick another name",
                    id.text, self.owner.text
                ),
            ),
            None => Ok(()),
        }
    }
}

struct Op<'e> {
    field: &'e Ambient,
    key: Option<&'e Expr>,
    method: &'e Ident,
    args: &'e [Arg],
    call: &'e Expr,
}

fn sub_and_op(sub: &str, op: &str) -> String {
    format!(
        "this path binds the state of `{sub}(..)` and runs `{op}`: the sub-action's state \
         carries its own handler, so one path can't do both. Run the operation in the \
         sub-action, or take the sub-action as the step"
    )
}

fn key_not_local<T>(k: &Expr, name: &str) -> R<T> {
    err(k.span, format!("the key of an operation on {name} is a local's name for now: `{name}[k]`"))
}

/// The names a pattern binds (a one-segment path may also be a constructor; callers only ask
/// whether a field's name is among them).
fn names(p: &Pattern, f: &mut impl FnMut(&Ident)) {
    match &p.kind {
        PatternKind::Path(path) => {
            if let [s] = path.segments.as_slice() {
                f(s)
            }
        }
        PatternKind::Positional(_, ps) | PatternKind::Tuple(ps) | PatternKind::Or(ps) => {
            ps.iter().for_each(|p| names(p, f))
        }
        PatternKind::Named { fields, .. } => {
            for (name, sub) in fields {
                match sub {
                    Some(p) => names(p, f),
                    None => f(name),
                }
            }
        }
        PatternKind::Wild | PatternKind::Int(_) | PatternKind::BitVec(_) | PatternKind::Bool(_) => {
        }
    }
}

fn ident(text: &str, span: Span) -> Ident {
    Ident { text: text.to_string(), span }
}

fn one(id: &Ident) -> Path {
    Path { segments: vec![id.clone()], span: id.span }
}

fn expr(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn local(name: &str, span: Span) -> Expr {
    expr(ExprKind::Path(one(&ident(name, span))), span)
}

fn bind(name: &str, span: Span) -> Pattern {
    Pattern { kind: PatternKind::Path(one(&ident(name, span))), span }
}

fn field_of_self(name: &str, span: Span) -> Expr {
    expr(
        ExprKind::Field {
            base: Box::new(expr(ExprKind::SelfValue, span)),
            field: ident(name, span),
        },
        span,
    )
}
