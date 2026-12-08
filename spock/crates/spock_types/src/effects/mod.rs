//! User-defined effects (F0014 §1, after `docs/user-effects.md` rev 9.1): `interface`
//! declarations, the handler structs a model binds them to with `type Net = Bag;`, and the
//! checks that make a model's meaning the same whichever handler it binds.
//!
//! The checks run on the file as written, before any handler is substituted, so that they are
//! typing of the interface and not of one handler:
//!
//! - **Opacity.** An interface value (`self.net`, or a local an operation bound) is only the
//!   receiver of an operation or the value put back into the state. Actions, and the functions
//!   actions call, read nothing else of it. Invariants and properties are checked after
//!   substitution and may read handler state.
//! - **Linearity.** Along each path, the handler value an operation returns is the receiver
//!   of the next operation on the same field, and the last one is put back into that field.
//! - **Commit.** After the first operation on a path there is no `require`, no refutable
//!   `let`, and no `one_of` or `any` over a set that may be empty; failures are results.
//!
//! [`resolve`] then replaces each interface by the model's handler everywhere and removes the
//! interfaces, so lowering sees an ordinary file.

use std::borrow::Cow;

use spock_ir::OpSite;
use std::collections::{HashMap, HashSet};

use spock_syntax::{
    Diagnostic, Span,
    ast::{
        Block, Expr, ExprKind, File, FnItem, FnKind, Ident, InterfaceItem, Item, ModelEntry,
        OpDecl, TypeExpr, TypeExprKind,
    },
};

mod visit;
mod walk;

use visit::{Subst, visit_block};
use walk::Walk;

type R<T> = Result<T, Diagnostic>;

fn err<T>(span: Span, message: impl Into<String>) -> R<T> {
    Err(Diagnostic::new(span, message))
}

/// A file with its interfaces replaced by handlers.
pub(crate) struct Resolved<'f> {
    pub file: Cow<'f, File>,
    /// `Bag::send` for each operation of each bound interface, with the operation it is.
    pub ops: Vec<(String, OpSite)>,
}

/// The file with each interface replaced by the handler `model` binds it to, or the file
/// itself when it declares no interface.
pub(crate) fn resolve<'f>(file: &'f File, model: Option<&str>) -> R<Resolved<'f>> {
    let ifaces: HashMap<&str, &InterfaceItem> = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Interface(i) => Some((i.name.text.as_str(), i)),
            _ => None,
        })
        .collect();
    let handlers = bindings(file, model)?;
    if ifaces.is_empty() {
        if let Some((iface, _)) = handlers.first() {
            return err(iface.span, format!("{} is not an interface", iface.text));
        }
        return Ok(Resolved { file: Cow::Borrowed(file), ops: Vec::new() });
    }
    let effects = Effects::new(file, &ifaces)?;
    effects.check_file()?;
    let mut map: HashMap<String, String> = HashMap::new();
    for (iface, handler) in &handlers {
        let Some(decl) = ifaces.get(iface.text.as_str()) else {
            return err(iface.span, format!("{} is not an interface", iface.text));
        };
        effects.conforms(decl, handler)?;
        map.insert(iface.text.clone(), handler.text.clone());
    }
    for (name, decl) in &ifaces {
        if effects.used.contains(*name) && !map.contains_key(*name) {
            let model = model.map(|m| format!("model {m}")).unwrap_or("the model".into());
            return err(
                decl.name.span,
                format!("{model} gives no handler for {name}: write `type {name} = Handler;`"),
            );
        }
    }
    let mut out = file.clone();
    out.items.retain(|item| !matches!(item, Item::Interface(_)));
    for item in &mut out.items {
        if let Item::Model(m) = item {
            m.entries.retain(|e| !matches!(e, ModelEntry::Handler { .. }));
        }
    }
    Subst { map: &map }.file(&mut out);
    let ops = handlers
        .iter()
        .flat_map(|(iface, handler)| {
            ifaces[iface.text.as_str()].ops.iter().map(|op| {
                let site =
                    OpSite { interface: iface.text.clone(), op: op.name.text.clone(), res: None };
                (format!("{}::{}", handler.text, op.name.text), site)
            })
        })
        .collect();
    Ok(Resolved { file: Cow::Owned(out), ops })
}

/// The `type I = H;` entries of `model` (or the file's only model) and the models it starts
/// from, the child's winning.
fn bindings<'f>(file: &'f File, model: Option<&str>) -> R<Vec<(&'f Ident, &'f Ident)>> {
    let models: Vec<_> = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Model(m) => Some(m),
            _ => None,
        })
        .collect();
    let target = match model {
        Some(name) => models.iter().find(|m| m.name.text == name).copied(),
        None if models.len() == 1 => Some(models[0]),
        None => None,
    };
    let mut out: Vec<(&Ident, &Ident)> = Vec::new();
    let mut cur = target;
    let mut seen = HashSet::new();
    while let Some(m) = cur {
        if !seen.insert(m.name.text.as_str()) {
            break; // Lowering reports the cycle.
        }
        for entry in &m.entries {
            if let ModelEntry::Handler { iface, handler, .. } = entry
                && !out.iter().any(|(i, _)| i.text == iface.text)
            {
                out.push((iface, handler));
            }
        }
        cur = m.base.as_ref().and_then(|b| models.iter().find(|m| m.name.text == b.text).copied());
    }
    Ok(out)
}

/// What the checks know of the file's interfaces.
struct Effects<'f> {
    file: &'f File,
    ifaces: &'f HashMap<&'f str, &'f InterfaceItem>,
    /// Each struct's interface-typed fields: field name to interface name.
    fields: HashMap<&'f str, HashMap<&'f str, &'f str>>,
    /// The interfaces some struct has a field of.
    used: HashSet<&'f str>,
    /// `Owner::name` of every action an `init` setting names: only these call constructors.
    inits: HashSet<String>,
}

impl<'f> Effects<'f> {
    fn new(file: &'f File, ifaces: &'f HashMap<&'f str, &'f InterfaceItem>) -> R<Self> {
        for decl in ifaces.values() {
            check_decl(decl)?;
        }
        let mut fields: HashMap<&str, HashMap<&str, &str>> = HashMap::new();
        let mut used = HashSet::new();
        for item in &file.items {
            if let Item::Struct(s) = item {
                let mut own = HashMap::new();
                for f in &s.fields {
                    if let Some(i) = iface_of(&f.ty, ifaces) {
                        own.insert(f.name.text.as_str(), i);
                        used.insert(i);
                    }
                }
                fields.insert(s.name.text.as_str(), own);
            }
        }
        let mut inits = HashSet::new();
        for item in &file.items {
            let entries = match item {
                Item::Model(m) => &m.entries,
                Item::Spec(s) => &s.entries,
                _ => continue,
            };
            for e in entries {
                if let ModelEntry::Set { key, value, .. } = e
                    && key.text == "init"
                    && let ExprKind::Path(p) = &value.kind
                {
                    inits.insert(p.text());
                }
            }
        }
        let effects = Effects { file, ifaces, fields, used, inits };
        effects.check_types()?;
        Ok(effects)
    }

    /// An interface type is a struct field's type, an op's receiver or result, or a parameter
    /// of nothing else: per-key instances (`Map<K, Net>`) are F0014's next step.
    fn check_types(&self) -> R<()> {
        let mut found = Vec::new();
        for item in &self.file.items {
            match item {
                Item::Struct(s) => {
                    for f in &s.fields {
                        if iface_of(&f.ty, self.ifaces).is_none() {
                            nested_ifaces(&f.ty, self.ifaces, &mut found);
                        }
                    }
                }
                Item::Impl(i) => {
                    for f in &i.items {
                        self.check_signature(f, &mut found);
                    }
                }
                Item::Fn(f) => self.check_signature(f, &mut found),
                Item::Const(c) => nested_ifaces(&c.ty, self.ifaces, &mut found),
                _ => {}
            }
        }
        match found.first() {
            Some(span) => err(
                *span,
                "an interface type is only a struct field's type: interface values in sets, \
                 maps, sequences, parameters and results aren't supported (F0014 rev 1)",
            ),
            None => Ok(()),
        }
    }

    fn check_signature(&self, f: &FnItem, found: &mut Vec<Span>) {
        for p in &f.params {
            nested_ifaces(&p.ty, self.ifaces, found);
            if iface_of(&p.ty, self.ifaces).is_some() {
                found.push(p.ty.span);
            }
        }
        nested_ifaces(&f.ret, self.ifaces, found);
        if iface_of(&f.ret, self.ifaces).is_some() {
            found.push(f.ret.span);
        }
    }

    /// Checks every action, and every function an action calls.
    fn check_file(&self) -> R<()> {
        let mut called: HashSet<&str> = HashSet::new();
        let mut actions = Vec::new();
        for item in &self.file.items {
            match item {
                Item::Impl(i) => {
                    for f in &i.items {
                        if f.kind == FnKind::Action {
                            actions.push((Some(&i.ty), f));
                        }
                    }
                }
                Item::Fn(f) if f.kind == FnKind::Action => actions.push((None, f)),
                _ => {}
            }
        }
        for (owner, f) in &actions {
            calls(&f.body, &mut called);
            let key = match owner {
                Some(o) => format!("{}::{}", o.text, f.name.text),
                None => f.name.text.clone(),
            };
            let mut walk =
                Walk::new(self, owner.map(|o| o.text.as_str()), self.inits.contains(&key));
            walk.action(f)?;
        }
        // The functions actions reach, by name: a name that is also an invariant's is checked
        // too, which is the conservative side.
        let mut fns: Vec<(Option<&Ident>, &FnItem)> = Vec::new();
        for item in &self.file.items {
            match item {
                Item::Impl(i) => fns.extend(
                    i.items.iter().filter(|f| f.kind == FnKind::Fn).map(|f| (Some(&i.ty), f)),
                ),
                Item::Fn(f) if f.kind == FnKind::Fn => fns.push((None, f)),
                _ => {}
            }
        }
        let mut done: HashSet<*const FnItem> = HashSet::new();
        loop {
            let mut grew = false;
            for (owner, f) in &fns {
                if called.contains(f.name.text.as_str()) && done.insert(*f as *const FnItem) {
                    calls(&f.body, &mut called);
                    let walk = Walk::new(self, owner.map(|o| o.text.as_str()), false);
                    walk.pure_block(&f.body)?;
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        Ok(())
    }

    /// `handler` has an action of each of `decl`'s ops, with the op's signature, `decl`'s name
    /// read as `handler`.
    fn conforms(&self, decl: &InterfaceItem, handler: &Ident) -> R<()> {
        let is_struct = self
            .file
            .items
            .iter()
            .any(|i| matches!(i, Item::Struct(s) if s.name.text == handler.text));
        if !is_struct {
            return err(
                handler.span,
                format!(
                    "the handler of {} is a struct; {} isn't one",
                    decl.name.text, handler.text
                ),
            );
        }
        let map = HashMap::from([(decl.name.text.clone(), handler.text.clone())]);
        let subst = Subst { map: &map };
        for op in &decl.ops {
            let found = self.file.items.iter().find_map(|item| match item {
                Item::Impl(i) if i.ty.text == handler.text => {
                    i.items.iter().find(|f| f.name.text == op.name.text)
                }
                _ => None,
            });
            let Some(f) = found else {
                return err(
                    handler.span,
                    format!(
                        "{} has no action {}, an operation of {}",
                        handler.text, op.name.text, decl.name.text
                    ),
                );
            };
            let want = |t: &TypeExpr| {
                let mut t = t.clone();
                subst.ty(&mut t);
                shape(&t)
            };
            let same = f.kind == FnKind::Action
                && f.self_param.is_some() == op.self_param.is_some()
                && f.params.len() == op.params.len()
                && f.params.iter().zip(&op.params).all(|(a, b)| shape(&a.ty) == want(&b.ty))
                && shape(&f.ret) == want(&op.ret);
            if !same {
                return err(
                    f.name.span,
                    format!(
                        "{}::{} must be the action {} of {}, with {} for {}",
                        handler.text,
                        op.name.text,
                        op.name.text,
                        decl.name.text,
                        handler.text,
                        decl.name.text
                    ),
                );
            }
        }
        Ok(())
    }

    /// The op `name` of interface `iface`.
    fn op(&self, iface: &str, name: &str) -> Option<&'f OpDecl> {
        self.ifaces.get(iface)?.ops.iter().find(|o| o.name.text == name)
    }
}

/// An op's result is the interface, or the interface and a value; a constructor is `new`.
fn check_decl(decl: &InterfaceItem) -> R<()> {
    let mut names = HashSet::new();
    for op in &decl.ops {
        if !names.insert(op.name.text.as_str()) {
            return err(
                op.name.span,
                format!("{} has two operations {}", decl.name.text, op.name.text),
            );
        }
        let is_self = |t: &TypeExpr| matches!(&t.kind, TypeExprKind::Path(p, a) if a.is_empty() && p.segments.len() == 1 && p.segments[0].text == decl.name.text);
        match op.self_param {
            None => {
                if op.name.text != "new" || !is_self(&op.ret) {
                    return err(
                        op.span,
                        format!(
                            "an operation without `self` is the constructor: `action new(..) -> {};`",
                            decl.name.text
                        ),
                    );
                }
            }
            Some(_) => {
                let ok = is_self(&op.ret)
                    || matches!(&op.ret.kind, TypeExprKind::Tuple(ts) if ts.len() == 2 && is_self(&ts[0]));
                if !ok {
                    return err(
                        op.ret.span,
                        format!(
                            "an operation returns {0}, or {0} and a result: `-> ({0}, T)`",
                            decl.name.text
                        ),
                    );
                }
            }
        }
    }
    Ok(())
}

/// The interface `t` is, if it is one.
fn iface_of<'i>(t: &TypeExpr, ifaces: &HashMap<&'i str, &InterfaceItem>) -> Option<&'i str> {
    match &t.kind {
        TypeExprKind::Path(p, args) if args.is_empty() && p.segments.len() == 1 => {
            ifaces.get_key_value(p.segments[0].text.as_str()).map(|(k, _)| *k)
        }
        _ => None,
    }
}

/// Where an interface appears inside `t`, not as `t` itself.
fn nested_ifaces(t: &TypeExpr, ifaces: &HashMap<&str, &InterfaceItem>, out: &mut Vec<Span>) {
    let parts: Vec<&TypeExpr> = match &t.kind {
        TypeExprKind::Path(_, args) => args.iter().collect(),
        TypeExprKind::Tuple(ts) => ts.iter().collect(),
        TypeExprKind::Range { .. } => Vec::new(),
    };
    for p in parts {
        if iface_of(p, ifaces).is_some() {
            out.push(p.span);
        }
        nested_ifaces(p, ifaces, out);
    }
}

/// A type as text without spans, to compare signatures.
fn shape(t: &TypeExpr) -> String {
    match &t.kind {
        TypeExprKind::Path(p, args) if args.is_empty() => p.text(),
        TypeExprKind::Path(p, args) => {
            format!("{}<{}>", p.text(), args.iter().map(shape).collect::<Vec<_>>().join(", "))
        }
        TypeExprKind::Tuple(ts) => {
            format!("({})", ts.iter().map(shape).collect::<Vec<_>>().join(", "))
        }
        TypeExprKind::Range { .. } => {
            let text = format!("{:?}", t.kind);
            let mut out = String::new();
            // Drop `span: Span { .. }` so that equal ranges written in two places compare equal.
            let mut rest = text.as_str();
            while let Some(i) = rest.find("span: Span {") {
                out.push_str(&rest[..i]);
                rest = &rest[i..];
                rest = &rest[rest.find('}').map_or(rest.len(), |j| j + 1)..];
            }
            out.push_str(rest);
            out
        }
    }
}

/// The names `block` calls or calls as methods.
fn calls<'f>(block: &'f Block, out: &mut HashSet<&'f str>) {
    let mut v = |e: &'f Expr| match &e.kind {
        ExprKind::Call { callee, .. } => {
            if let ExprKind::Path(p) = &callee.kind {
                out.insert(p.last().text.as_str());
            }
        }
        ExprKind::Method { method, .. } => {
            out.insert(method.text.as_str());
        }
        _ => {}
    };
    visit_block(block, &mut v);
}
