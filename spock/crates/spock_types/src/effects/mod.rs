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
        OpDecl, Path, Payload, SelfMode, TypeDef, TypeExpr, TypeExprKind,
    },
};

#[cfg(test)]
mod cases;
mod hygiene;
mod reach;
pub mod traits;
pub(crate) mod typed;
mod visit;
mod walk;

use visit::{Subst, visit_block, visit_expr};
use walk::Walk;

type R<T> = Result<T, Diagnostic>;

#[cfg(test)]
thread_local! {
    /// Tests of [`typed`] turn the syntactic checks off, to show the typed ones hold alone.
    pub(crate) static SKIP_SYNTACTIC: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
thread_local! {
    /// Tests of the syntactic checks turn the typed ones off, to pin what each half decides.
    pub(crate) static SKIP_TYPED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn skip_syntactic() -> bool {
    #[cfg(test)]
    return SKIP_SYNTACTIC.with(|s| s.get());
    #[cfg(not(test))]
    false
}

/// Whether the typed checks are off (tests only).
pub(crate) fn skip_typed() -> bool {
    #[cfg(test)]
    return SKIP_TYPED.with(|s| s.get());
    #[cfg(not(test))]
    false
}

fn err<T>(span: Span, message: impl Into<String>) -> R<T> {
    Err(Diagnostic::new(span, message))
}

/// A file with its interfaces replaced by handlers.
pub(crate) struct Resolved<'f> {
    pub file: Cow<'f, File>,
    /// `Bag::send` for each operation of each bound interface, with the operation it is.
    pub ops: Vec<(String, OpSite)>,
    /// `(struct, field, interface)` for each carrier field.
    pub fields: Vec<(String, String, String)>,
    /// `Bag::pending` for each read (`fn pending(&self)`) of each bound interface.
    pub reads: HashSet<String>,
    /// The interfaces (effect traits) the file declares.
    pub ifaces: HashSet<String>,
    /// The impls of the file's pure traits, which [`crate::pure::desugar`] read away.
    pub pure: Vec<crate::pure::PureImpl>,
    /// `(laws model, span, message)` for each law a laws model leaves unchecked.
    pub law_skips: Vec<(String, spock_syntax::Span, String)>,
}

impl<'f> Resolved<'f> {
    /// `file` as written, with no handler bound: what checking declarations without a model
    /// lowers.
    pub(crate) fn none(file: &'f File) -> Self {
        Resolved {
            file: Cow::Borrowed(file),
            ops: Vec::new(),
            fields: Vec::new(),
            reads: HashSet::new(),
            ifaces: HashSet::new(),
            pure: Vec::new(),
            law_skips: Vec::new(),
        }
    }
}

/// The file with each interface replaced by the handler `model` binds it to, or the file
/// itself when it declares no interface.
///
/// `named` are the bindings a model's name gives (`ring[Net=Bag]`, from `type Net = any Net;`):
/// they win over the model's entries.
pub(crate) fn resolve<'f>(
    file: &'f File,
    model: Option<&str>,
    named: &HashMap<String, String>,
) -> R<Resolved<'f>> {
    if let Some(pure) = crate::pure::desugar(file)? {
        let r = resolve_unpure(&pure.file, model, named)?;
        return Ok(Resolved {
            file: Cow::Owned(r.file.into_owned()),
            pure: pure.impls,
            law_skips: pure.skipped,
            ..r
        });
    }
    resolve_unpure(file, model, named)
}

/// [`resolve`] on a file with no pure traits.
fn resolve_unpure<'f>(
    file: &'f File,
    model: Option<&str>,
    named: &HashMap<String, String>,
) -> R<Resolved<'f>> {
    match traits::lift(file) {
        Some(lifted) => {
            let r = resolve_lifted(&lifted, model, named)?;
            Ok(Resolved { file: Cow::Owned(r.file.into_owned()), ..r })
        }
        None => resolve_lifted(file, model, named),
    }
}

/// [`resolve`] on a file whose effect traits are already read as interfaces.
fn resolve_lifted<'f>(
    file: &'f File,
    model: Option<&str>,
    named: &HashMap<String, String>,
) -> R<Resolved<'f>> {
    let ifaces: HashMap<&str, &InterfaceItem> = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Interface(i) => Some((i.name.text.as_str(), i)),
            _ => None,
        })
        .collect();
    if ifaces.is_empty() {
        return Ok(Resolved {
            file: Cow::Borrowed(file),
            ops: Vec::new(),
            fields: Vec::new(),
            reads: HashSet::new(),
            ifaces: HashSet::new(),
            pure: Vec::new(),
            law_skips: Vec::new(),
        });
    }
    let handlers = bindings(file, model, named, &ifaces);
    let effects = Effects::new(file, &ifaces)?;
    if !skip_syntactic() {
        effects.check_file()?;
    }
    let mut map: HashMap<String, String> = HashMap::new();
    for (iface, handler) in &handlers {
        let decl = ifaces[iface.text.as_str()];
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
            m.entries.retain(|e| match e {
                ModelEntry::Type { ty, .. } => !ifaces.contains_key(ty.text().as_str()),
                _ => true,
            });
        }
    }
    Subst { map: &map, unwrap_any: false }.file(&mut out);
    let ops = handlers
        .iter()
        .flat_map(|(iface, handler)| {
            ifaces[iface.text.as_str()].ops.iter().filter(|op| !op.read).map(|op| {
                let site = OpSite {
                    interface: iface.text.clone(),
                    op: op.name.text.clone(),
                    res: None,
                    ctor: op.self_param.is_none(),
                    inlined: false,
                };
                (format!("{}::{}", handler.text, op.name.text), site)
            })
        })
        .collect();
    let fields = effects
        .fields
        .iter()
        .flat_map(|(st, own)| {
            own.iter().map(|(f, i)| (st.to_string(), f.to_string(), i.to_string()))
        })
        .collect();
    let reads = handlers
        .iter()
        .flat_map(|(iface, handler)| {
            ifaces[iface.text.as_str()]
                .ops
                .iter()
                .filter(|op| op.read)
                .map(|op| format!("{}::{}", handler.text, op.name.text))
        })
        .collect();
    let ifaces = ifaces.keys().map(|i| i.to_string()).collect();
    Ok(Resolved {
        file: Cow::Owned(out),
        ops,
        fields,
        reads,
        ifaces,
        pure: Vec::new(),
        law_skips: Vec::new(),
    })
}

/// The `type I = H;` entries of `model` (or the file's only model) and the models it starts
/// from, the child's winning.
fn bindings<'f>(
    file: &'f File,
    model: Option<&str>,
    named: &HashMap<String, String>,
    ifaces: &HashMap<&str, &'f InterfaceItem>,
) -> Vec<(&'f Ident, &'f Ident)> {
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
    for (iface, handler) in named {
        let decl = ifaces.get(iface.as_str());
        let st = file.items.iter().find_map(|item| match item {
            Item::Struct(s) if s.name.text == *handler => Some(&s.name),
            _ => None,
        });
        if let (Some(decl), Some(st)) = (decl, st) {
            out.push((&decl.name, st));
        }
    }
    let mut cur = target;
    let mut seen = HashSet::new();
    while let Some(m) = cur {
        if !seen.insert(m.name.text.as_str()) {
            break; // Lowering reports the cycle.
        }
        for entry in &m.entries {
            if let Some((iface, handler)) = entry.handler()
                && ifaces.contains_key(iface.text.as_str())
                && !out.iter().any(|(i, _)| i.text == iface.text)
            {
                out.push((iface, handler));
            }
        }
        cur = m.base.as_ref().and_then(|b| models.iter().find(|m| m.name.text == b.text).copied());
    }
    out
}

/// What the checks know of the file's interfaces.
struct Effects<'f> {
    file: &'f File,
    ifaces: &'f HashMap<&'f str, &'f InterfaceItem>,
    /// Each struct's interface-typed fields: field name to interface name.
    fields: HashMap<&'f str, HashMap<&'f str, &'f str>>,
    /// The fields of `fields` that hold one instance per key (`net: Map<Node, Net>`).
    keyed: HashSet<(&'f str, &'f str)>,
    /// The interfaces some struct has a field of.
    used: HashSet<&'f str>,
    /// `Owner::name` of every action an `init` setting names: only these call constructors.
    inits: HashSet<String>,
    /// The structs with an interface field: their values carry a handler.
    carriers: HashSet<&'f str>,
    /// Every struct some model binds an interface to: only its own actions name it.
    handlers: HashSet<&'f str>,
    /// Each struct's methods, by name, with whether each is an action or a function.
    methods: HashMap<&'f str, HashMap<&'f str, FnKind>>,
}

impl<'f> Effects<'f> {
    fn new(file: &'f File, ifaces: &'f HashMap<&'f str, &'f InterfaceItem>) -> R<Self> {
        for decl in ifaces.values() {
            check_decl(decl)?;
        }
        let mut fields: HashMap<&str, HashMap<&str, &str>> = HashMap::new();
        let mut keyed: HashSet<(&str, &str)> = HashSet::new();
        let mut used: HashSet<&str> = HashSet::new();
        for item in &file.items {
            if let Item::Struct(s) = item {
                let mut own = HashMap::new();
                for f in &s.fields {
                    if let Some((i, k)) = field_iface(&f.ty, ifaces) {
                        own.insert(f.name.text.as_str(), i);
                        if k {
                            keyed.insert((s.name.text.as_str(), f.name.text.as_str()));
                        }
                        used.insert(i);
                    }
                }
                fields.insert(s.name.text.as_str(), own);
            }
        }
        let carriers = fields.iter().filter(|(_, f)| !f.is_empty()).map(|(s, _)| *s).collect();
        let mut handlers = HashSet::new();
        let mut methods: HashMap<&str, HashMap<&str, FnKind>> = HashMap::new();
        for item in &file.items {
            match item {
                Item::Model(m) => {
                    for e in &m.entries {
                        if let Some((iface, handler)) = e.handler()
                            && ifaces.contains_key(iface.text.as_str())
                        {
                            handlers.insert(handler.text.as_str());
                        }
                    }
                }
                Item::Impl(i) => {
                    let m = methods.entry(i.ty.text.as_str()).or_default();
                    for f in &i.items {
                        m.insert(f.name.text.as_str(), f.kind);
                    }
                }
                Item::Struct(s) => {
                    let m = methods.entry(s.name.text.as_str()).or_default();
                    for f in &s.derived {
                        m.insert(f.name.text.as_str(), FnKind::Fn);
                    }
                }
                _ => {}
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
        let effects =
            Effects { file, ifaces, fields, keyed, used, inits, carriers, handlers, methods };
        effects.check_types()?;
        effects.check_carriers()?;
        Ok(effects)
    }

    /// An interface type is a struct field's type (`I`, or `Map<K, I>` for one instance per
    /// key), an op's receiver or result, and nothing else.
    fn check_types(&self) -> R<()> {
        let reached = reach::reached(self.file);
        let mut found = Vec::new();
        for item in &self.file.items {
            match item {
                Item::Struct(s) if reached.contains(s.name.text.as_str()) => {
                    for f in &s.fields {
                        if field_iface(&f.ty, self.ifaces).is_none() {
                            nested_ifaces(&f.ty, self.ifaces, &mut found);
                        }
                    }
                }
                Item::Impl(i) => {
                    for f in i.items.iter().filter(|f| reached.contains(f.name.text.as_str())) {
                        self.check_signature(f, &mut found);
                    }
                }
                Item::Fn(f) if reached.contains(f.name.text.as_str()) => {
                    self.check_signature(f, &mut found)
                }
                Item::Const(c) if reached.contains(c.name.text.as_str()) => {
                    nested_ifaces(&c.ty, self.ifaces, &mut found)
                }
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

    /// A struct with an interface field is a type that carries a handler. Its values are `self`
    /// of its own methods, and the state its actions bind and yield, and nothing else: no field,
    /// parameter, constant, alias, variant or function result has a type that names it, so the
    /// handler can't be copied out, compared or read through a second name.
    fn check_carriers(&self) -> R<()> {
        let names: HashSet<&str> = self.carriers.iter().chain(&self.handlers).copied().collect();
        let reached = reach::reached(self.file);
        let refuse = |t: &TypeExpr, what: &str| -> R<()> {
            match mention(t, &names) {
                Some((span, name)) => err(span, self.carrier_message(name, what)),
                None => Ok(()),
            }
        };
        for item in &self.file.items {
            match item {
                Item::Struct(s) if reached.contains(s.name.text.as_str()) => {
                    // A handler may be built from another (`Flaky { inner: Mem }`): what it
                    // holds is its own state, which only its actions see.
                    let handler = self.handlers.contains(s.name.text.as_str());
                    for f in &s.fields {
                        if !handler && field_iface(&f.ty, self.ifaces).is_none() {
                            refuse(&f.ty, "a field's type")?;
                        }
                    }
                    for f in &s.derived {
                        refuse(&f.ret, "a derived field's type")?;
                    }
                }
                Item::Type(t) if reached.contains(t.name.text.as_str()) => match &t.def {
                    TypeDef::Atoms => {}
                    TypeDef::Alias(ty) => refuse(ty, "an alias")?,
                    TypeDef::Variant(ctors) => {
                        for c in ctors {
                            match &c.payload {
                                Payload::None => {}
                                Payload::Positional(ts) => {
                                    ts.iter().try_for_each(|t| refuse(t, "a payload's type"))?
                                }
                                Payload::Named(fs) => {
                                    fs.iter().try_for_each(|f| refuse(&f.ty, "a payload's type"))?
                                }
                            }
                        }
                    }
                },
                Item::Const(c) if reached.contains(c.name.text.as_str()) => {
                    refuse(&c.ty, "a constant's type")?
                }
                Item::Impl(i) => {
                    let handler = self.handlers.contains(i.ty.text.as_str());
                    for f in i.items.iter().filter(|f| reached.contains(f.name.text.as_str())) {
                        if handler {
                            continue; // A handler's actions take and return their own type.
                        }
                        for p in &f.params {
                            refuse(&p.ty, "a parameter's type")?;
                        }
                        if !self.yields_own(i.ty.text.as_str(), f) {
                            refuse(&f.ret, "a result type")?;
                        }
                    }
                }
                Item::Fn(f) if reached.contains(f.name.text.as_str()) => {
                    for p in &f.params {
                        refuse(&p.ty, "a parameter's type")?;
                    }
                    refuse(&f.ret, "a result type")?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Whether `f`, a method of `owner`, is an action that returns `owner`, or `owner` and a
    /// value that names no carrier: the state it steps to.
    fn yields_own(&self, owner: &str, f: &FnItem) -> bool {
        let own = |t: &TypeExpr| matches!(&t.kind, TypeExprKind::Path(p, a) if a.is_empty() && p.segments.len() == 1 && (p.segments[0].text == owner || p.segments[0].text == "Self"));
        f.kind == FnKind::Action
            && match &f.ret.kind {
                TypeExprKind::Tuple(ts) if ts.len() == 2 => own(&ts[0]),
                _ => own(&f.ret),
            }
    }

    /// Why `name`, a carrier or a handler, may not appear as `what`.
    fn carrier_message(&self, name: &str, what: &str) -> String {
        if self.handlers.contains(name) {
            format!(
                "{name} is a handler: only the model's `type I = {name};` and {name}'s own \
                 actions name it, so that the model means the same whichever handler it binds"
            )
        } else {
            let (field, iface) = self.fields[name].iter().next().expect("a carrier");
            format!(
                "{name} holds a {iface} in {field}, so it can't be {what}: a {name} is only the \
                 state its own actions take as `self` and yield"
            )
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
        // The actions a model or spec of the file names, and those they call: an action nothing
        // reaches is in no behaviour, so it is not checked (the typed check sees only the
        // lowered, reached ones too). Keys are `(owner, name)`, owner `None` for a method call
        // or a bare name, which matches any owner: the conservative side.
        let bound = self.bound();
        let mut reached: HashSet<(Option<&str>, &str)> = self.entry_names();
        let hit = |reached: &HashSet<(Option<&str>, &str)>, owner: Option<&str>, name: &str| {
            reached.contains(&(None, name)) || reached.contains(&(owner, name))
        };
        let mut walked: HashSet<*const FnItem> = HashSet::new();
        loop {
            let mut grew = false;
            for (owner, f) in &actions {
                let owner_name = owner.map(|o| o.text.as_str());
                if !hit(&reached, owner_name, &f.name.text) || !walked.insert(*f as *const FnItem) {
                    continue;
                }
                visit_block(&f.body, &mut |e| action_call(e, owner_name, &bound, &mut reached));
                calls(&f.body, &mut called);
                let key = match owner {
                    Some(o) => format!("{}::{}", o.text, f.name.text),
                    None => f.name.text.clone(),
                };
                let mut walk = Walk::new(self, owner_name, self.inits.contains(&key));
                walk.action(f)?;
                grew = true;
            }
            if !grew {
                break;
            }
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
        // A derived field reads like a stored one, in actions and on trace lines: check it
        // whoever reads it.
        for item in &self.file.items {
            if let Item::Struct(st) = item
                && self.carriers.contains(st.name.text.as_str())
            {
                for f in &st.derived {
                    calls(&f.body, &mut called);
                    Walk::new(self, Some(st.name.text.as_str()), false).pure_block(&f.body)?;
                }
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

    fn bound(&self) -> Bound<'f> {
        let mut out: Bound<'f> = HashMap::new();
        for item in &self.file.items {
            let entries = match item {
                Item::Model(m) => &m.entries,
                Item::Spec(s) => &s.entries,
                _ => continue,
            };
            for e in entries {
                if let Some((iface, handler)) = e.handler()
                    && self.ifaces.contains_key(iface.text.as_str())
                {
                    out.entry(iface.text.as_str()).or_default().push(handler.text.as_str());
                }
            }
        }
        out
    }

    /// Every name the file's models and specs mention: its `init`, `next`, fairness,
    /// properties, refinement mappings and constants.
    fn entry_names(&self) -> HashSet<(Option<&'f str>, &'f str)> {
        let bound = self.bound();
        let mut out = HashSet::new();
        for item in &self.file.items {
            let entries = match item {
                Item::Model(m) => &m.entries,
                Item::Spec(s) => &s.entries,
                _ => continue,
            };
            for entry in entries {
                match entry {
                    ModelEntry::Set { value, .. } | ModelEntry::Const { value, .. } => {
                        visit_expr(value, &mut |e| action_call(e, None, &bound, &mut out))
                    }
                    ModelEntry::Refines { refinements, .. } => {
                        for r in refinements {
                            path_keys(&r.map, None, &bound, &mut out)
                        }
                    }
                    _ => {}
                }
            }
        }
        out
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
        let subst = Subst { map: &map, unwrap_any: false };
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
                        "{} has no {} {}, {} of {}",
                        handler.text,
                        if op.read { "function" } else { "action" },
                        op.name.text,
                        if op.read { "a read" } else { "an operation" },
                        decl.name.text
                    ),
                );
            };
            let want = |t: &TypeExpr| {
                let mut t = t.clone();
                subst.ty(&mut t);
                shape(&t)
            };
            // A handler's own signature may say `Self` for itself.
            let mine = |t: &TypeExpr| {
                let mut t = t.clone();
                traits::self_to(&mut t, &handler.text);
                shape(&t)
            };
            let same = f.kind == op.kind
                && f.is_spec == op.spec
                && f.self_param.is_some() == op.self_param.is_some()
                && (!op.read || f.self_param.is_some_and(|p| p.mode == SelfMode::Borrow))
                && f.params.len() == op.params.len()
                && f.params.iter().zip(&op.params).all(|(a, b)| mine(&a.ty) == want(&b.ty))
                && mine(&f.ret) == want(&op.ret);
            if !same {
                return err(
                    f.name.span,
                    format!(
                        "{}::{} must be the {} {} of {}, with {} for {}",
                        handler.text,
                        op.name.text,
                        if op.read { "read" } else { "action" },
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
        if op.read {
            if let Some((span, _)) = mention(&op.ret, &HashSet::from([decl.name.text.as_str()])) {
                return err(
                    span,
                    format!("a read of {} gives a value, not a {}", decl.name.text, decl.name.text),
                );
            }
            continue;
        }
        if op.kind != FnKind::Action || op.spec {
            return err(
                op.name.span,
                format!(
                    "{} is an operation of {}: `action {}(self, ..)`, or a read \
                     `fn {}(&self, ..) -> T`",
                    op.name.text, decl.name.text, op.name.text, op.name.text
                ),
            );
        }
        match op.self_param {
            None => {
                if !is_self(&op.ret) {
                    return err(
                        op.span,
                        format!(
                            "an operation without `self` is the constructor: `action {}(..) -> Self;`",
                            op.name.text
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

/// The interface a struct field of type `t` holds, and whether it holds one instance per key:
/// `I`, or `Map<K, I>` with `K` naming no interface (F0014 rev 2.9, per-key instances).
fn field_iface<'i>(
    t: &TypeExpr,
    ifaces: &HashMap<&'i str, &InterfaceItem>,
) -> Option<(&'i str, bool)> {
    if let Some(i) = iface_of(t, ifaces) {
        return Some((i, false));
    }
    match &t.kind {
        TypeExprKind::Path(p, args) if p.text() == "Map" && args.len() == 2 => {
            let mut inner = Vec::new();
            nested_ifaces(&args[0], ifaces, &mut inner);
            (iface_of(&args[0], ifaces).is_none() && inner.is_empty())
                .then(|| iface_of(&args[1], ifaces).map(|i| (i, true)))
                .flatten()
        }
        _ => None,
    }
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

/// The first place `t` names one of `names`, and the name.
fn mention<'n>(t: &TypeExpr, names: &HashSet<&'n str>) -> Option<(Span, &'n str)> {
    match &t.kind {
        // A name of this file is one segment; `ring_spec::State` is another module's.
        TypeExprKind::Path(p, args) => (p.segments.len() == 1)
            .then(|| names.get(p.segments[0].text.as_str()).map(|n| (p.segments[0].span, *n)))
            .flatten()
            .or_else(|| args.iter().find_map(|a| mention(a, names))),
        TypeExprKind::AnyTrait(_, ts) | TypeExprKind::Tuple(ts) => {
            ts.iter().find_map(|a| mention(a, names))
        }
        TypeExprKind::Fn { params, ret } => {
            params.iter().chain([&**ret]).find_map(|a| mention(a, names))
        }
        TypeExprKind::Range { .. } => None,
    }
}

/// Where an interface appears inside `t`, not as `t` itself.
fn nested_ifaces(t: &TypeExpr, ifaces: &HashMap<&str, &InterfaceItem>, out: &mut Vec<Span>) {
    let parts: Vec<&TypeExpr> = match &t.kind {
        TypeExprKind::Path(_, args) | TypeExprKind::AnyTrait(_, args) => args.iter().collect(),
        TypeExprKind::Tuple(ts) => ts.iter().collect(),
        // An interface in a function type is nested too: a closure would hold or take the
        // handler, out of the effect checks' sight.
        TypeExprKind::Fn { params, ret } => params.iter().chain([&**ret]).collect(),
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
        TypeExprKind::AnyTrait(p, args) if args.is_empty() => format!("any {}", p.text()),
        TypeExprKind::AnyTrait(p, args) => {
            format!("any {}<{}>", p.text(), args.iter().map(shape).collect::<Vec<_>>().join(", "))
        }
        TypeExprKind::Tuple(ts) => {
            format!("({})", ts.iter().map(shape).collect::<Vec<_>>().join(", "))
        }
        TypeExprKind::Fn { params, ret } => {
            let params = params.iter().map(shape).collect::<Vec<_>>().join(", ");
            format!("fn({params}) -> {}", shape(ret))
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
/// Bound handlers: each interface's handler structs, as the file's models bind them.
type Bound<'f> = HashMap<&'f str, Vec<&'f str>>;

/// Records the `(owner, name)` keys of the actions a path may name: `State::step` gives
/// `State`, `Self::x` gives `owner`, an interface's (`Net::new`) each handler a model binds to
/// it, and a bare name no owner (any).
fn path_keys<'f>(
    p: &'f Path,
    owner: Option<&'f str>,
    bound: &Bound<'f>,
    out: &mut HashSet<(Option<&'f str>, &'f str)>,
) {
    match p.segments.as_slice() {
        [o, n] if o.text == "Self" => {
            out.insert((owner, n.text.as_str()));
        }
        [o, n] => {
            out.insert((Some(o.text.as_str()), n.text.as_str()));
            for h in bound.get(o.text.as_str()).into_iter().flatten() {
                out.insert((Some(*h), n.text.as_str()));
            }
        }
        _ => {
            out.insert((None, p.last().text.as_str()));
        }
    }
}

/// Records the actions `e` may name, in a body of `owner`'s.
fn action_call<'f>(
    e: &'f Expr,
    owner: Option<&'f str>,
    bound: &Bound<'f>,
    out: &mut HashSet<(Option<&'f str>, &'f str)>,
) {
    match &e.kind {
        ExprKind::Path(p) => path_keys(p, owner, bound, out),
        ExprKind::Method { method, .. } => {
            out.insert((None, method.text.as_str()));
        }
        _ => {}
    }
}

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
