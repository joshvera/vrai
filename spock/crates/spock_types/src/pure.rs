//! Pure traits: interfaces of `fn`s and laws, with no state, used as bounds and never as
//! values (`docs/pure-traits.md` in vrai).
//!
//! ```text
//! trait Crdt {
//!     fn merge(self, o: Self) -> Self;
//!     law commutative(a: Self, b: Self) { a.merge(b) == b.merge(a) }
//! }
//! impl Crdt for Bool { fn merge(self, o: Bool) -> Bool { self || o } }
//! impl<T: Crdt> Crdt for Lww<T> { fn merge(self, o: Lww<T>) -> Lww<T> { .. } }
//! ```
//!
//! A trait is pure when it has a law, or when every member is a `fn` that takes `self` by
//! value or no `self`; stateful traits stay plain unless declared with `effect`.
//!
//! [`desugar`] reads a file's pure traits away before anything else sees it, so lowering, the
//! effect checks and the Lean mirror (which reads the dump) only meet ordinary items:
//!
//! - each `impl P for X` is checked against `P` (the same `fn`s, the same signatures with
//!   `Self` read as `X`) and becomes the inherent `impl X`, which may name a built-in type
//!   (`Bool`, `Int`, `Option<T>`, `Map<K, V>`, ..). Its bounds stay on it: lowering stamps a
//!   generic impl out for an instance only when the instance meets them ([`PureImpl`]).
//! - there is at most one impl of a trait per type name (no overlap, no specialization).
//! - each law becomes a method `__law_<name>` of every impl, with the law's first parameter,
//!   which must be `Self`, as `self`.
//! - each model `M` gets a model `M_laws` that checks every law on every instance: the types the
//!   file writes that implement a trait with laws, are finite, and meet the impl's bounds. Its
//!   initial states are all the law's inputs, one variant case per (law, instance); it takes no
//!   step, and each (law, instance) is an invariant. So laws are checked by enumerating values,
//!   apart from `M`'s own search, which they don't touch.
//!
//! Limits (v1): traits with type parameters can't be pure; pure traits and their impls are
//! read in the entry file only; instances are found from the types written in the file, so an
//! alias (`type C = Lww<Bool>;`) names an instance only as `C`.

use std::collections::{HashMap, HashSet};

use spock_syntax::{
    Diagnostic, Span,
    ast::{
        AnyBody, Arg, Arm, Binder, Block, Bound, CtorDecl, Domain, Expr, ExprKind, FieldDecl, File,
        FnItem, FnKind, Ident, ImplItem, Item, ModelEntry, ModelItem, Path, Pattern, PatternKind,
        Payload, SelfMode, SelfParam, Stmt, StructItem, TraitItem, TraitKeyword, TypeDef, TypeExpr,
        TypeExprKind, TypeItem,
    },
};

type R<T> = Result<T, Diagnostic>;

fn err<T>(span: Span, message: impl Into<String>) -> R<T> {
    Err(Diagnostic::new(span, message))
}

/// An impl of a pure trait, as lowering needs it to decide whether an instance meets a bound.
#[derive(Clone, Debug)]
pub(crate) struct PureImpl {
    pub trait_name: String,
    pub item: ImplItem,
}

/// A file with its pure traits read away.
pub(crate) struct Pure {
    pub file: File,
    pub impls: Vec<PureImpl>,
    /// `(laws model, law span, message)` for each (law, instance) a laws model leaves out
    /// because its inputs are too many to enumerate.
    pub skipped: Vec<(String, Span, String)>,
}

/// The most inputs a laws model enumerates for one (law, instance).
pub(crate) const LAW_LIMIT: u128 = 1_000_000;

/// Whether `t` is a pure trait.
pub(crate) fn is_pure(t: &TraitItem) -> bool {
    t.keyword == TraitKeyword::Trait
        && (!t.laws.is_empty() || (t.type_params.is_empty() && pure_members(t)))
}

/// Explicitly opt all non-pure plain declarations in to F0014. This may change
/// acceptance, handler checks and operation traces.
pub fn spell_effects(source: &str) -> Result<String, Diagnostic> {
    let file = spock_syntax::parse(source)?;
    let mut out = source.to_owned();
    let mut starts: Vec<usize> = effects_written_trait(&file).map(|t| t.span.lo as usize).collect();
    starts.sort_unstable();
    for lo in starts.into_iter().rev() {
        let word = TraitKeyword::Trait.text();
        debug_assert_eq!(&out[lo..lo + word.len()], word);
        out.replace_range(lo..lo + word.len(), TraitKeyword::Effect.text());
    }
    Ok(out)
}

/// Non-pure plain traits eligible for the optional lint and explicit formatter conversion.
pub fn effects_written_trait(file: &File) -> impl Iterator<Item = &TraitItem> {
    file.items.iter().filter_map(|item| match item {
        Item::Trait(t) if t.keyword == TraitKeyword::Trait && !is_pure(t) => Some(t),
        _ => None,
    })
}

/// Whether every member of `t` is a `fn` that takes `self` by value or no `self`.
fn pure_members(t: &TraitItem) -> bool {
    !t.items.is_empty()
        && t.items
            .iter()
            .all(|m| m.kind == FnKind::Fn && m.self_param.is_none_or(|s| s.mode == SelfMode::Move))
}

/// The prefix of the method a law becomes.
pub(crate) const LAW_PREFIX: &str = "__law_";

/// Imported declarations bypass the entry file's pure-trait rewrite.
pub(crate) fn check_effect_laws(t: &TraitItem) -> R<()> {
    if t.keyword == TraitKeyword::Effect
        && let Some(law) = t.laws.first()
    {
        return err(
            law.name.span,
            format!(
                "{0} is an effect, which has no laws: a trait of `fn`s and laws is `trait {0}`",
                t.name.text
            ),
        );
    }
    Ok(())
}

/// `file` with its pure traits read away, or `None` when it declares none.
pub(crate) fn desugar(file: &File) -> R<Option<Pure>> {
    let traits: HashMap<&str, &TraitItem> = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Trait(t) if is_pure(t) => Some((t.name.text.as_str(), t)),
            _ => None,
        })
        .collect();
    for item in &file.items {
        if let Item::Trait(t) = item {
            if t.keyword == TraitKeyword::Effect {
                if file.items.iter().any(|i| {
                    matches!(i, Item::Trait(other)
                    if other.keyword == TraitKeyword::Trait && other.name.text == t.name.text)
                }) {
                    return err(
                        t.name.span,
                        format!("{} is declared as both trait and effect", t.name.text),
                    );
                }
                check_effect_laws(t)?;
                continue;
            }
            if !t.laws.is_empty() && !t.type_params.is_empty() {
                return err(
                    t.name.span,
                    format!("{}: a trait with laws can't have type parameters", t.name.text),
                );
            }
            if !t.laws.is_empty() && !pure_members(t) {
                return err(
                    t.laws[0].name.span,
                    format!(
                        "{} has laws, so it is pure: its members are `fn`s that take `self` or no `self`, not `action`s or `&self` reads",
                        t.name.text
                    ),
                );
            }
        }
    }
    let bounded = file.items.iter().find_map(|item| match item {
        Item::Impl(i) if !i.bounds.is_empty() => Some(i),
        _ => None,
    });
    if traits.is_empty() {
        if let Some(i) = bounded {
            return err(
                i.bounds[0].param.span,
                "a bound names a pure trait: a trait of `fn`s and laws",
            );
        }
        return Ok(None);
    }
    let mut d = Desugar { file, traits, impls: Vec::new() };
    d.check_uses()?;
    let mut out = file.clone();
    let mut heads: HashSet<(String, String)> = HashSet::new();
    for item in &mut out.items {
        let Item::Impl(i) = item else { continue };
        for b in &i.bounds {
            if !i.type_params.iter().any(|p| p.text == b.param.text) {
                return err(
                    b.param.span,
                    format!("{} is not a type parameter of this impl", b.param.text),
                );
            }
            for t in &b.traits {
                if t.segments.len() != 1 || !d.traits.contains_key(t.text().as_str()) {
                    return err(t.span, format!("{} is not a pure trait of this file", t.text()));
                }
            }
        }
        let Some(tr) = i.trait_path.as_ref().filter(|p| p.segments.len() == 1) else {
            if let Some(b) = i.bounds.first() {
                return err(
                    b.param.span,
                    "bounds go on an impl of a pure trait: `impl<T: Crdt> Crdt for Lww<T>`",
                );
            }
            continue;
        };
        let Some(&decl) = d.traits.get(tr.text().as_str()) else {
            if let Some(b) = i.bounds.first() {
                return err(
                    b.param.span,
                    "bounds go on an impl of a pure trait: `impl<T: Crdt> Crdt for Lww<T>`",
                );
            }
            continue;
        };
        if !i.trait_args.is_empty() {
            return err(tr.span, format!("{} takes no type arguments", decl.name.text));
        }
        if !heads.insert((decl.name.text.clone(), i.ty.text.clone())) {
            return err(
                i.ty.span,
                format!(
                    "a second impl of {} for {}: a type has at most one impl of a trait",
                    decl.name.text, i.ty.text
                ),
            );
        }
        conforms(decl, i)?;
        let self_ty = impl_type(i);
        for law in &decl.laws {
            i.items.push(law_method(law, &self_ty)?);
        }
        d.impls.push(PureImpl { trait_name: decl.name.text.clone(), item: i.clone() });
        i.trait_path = None;
        // Lowering keeps the bounds: it stamps an impl out only for instances that meet them.
    }
    let models: Vec<ModelItem> = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Model(m) => Some(m.clone()),
            _ => None,
        })
        .collect();
    let cases = d.cases();
    let mut skipped = Vec::new();
    out.items.retain(
        |item| !matches!(item, Item::Trait(t) if d.traits.contains_key(t.name.text.as_str())),
    );
    if !cases.is_empty() {
        let names: HashSet<String> = models.iter().map(|m| m.name.text.clone()).collect();
        for m in &models {
            let name = format!("{}_laws", m.name.text);
            if names.contains(&name) {
                return err(
                    m.name.span,
                    format!("{name} is the model that checks {}'s laws: rename it", m.name.text),
                );
            }
        }
        out.items.extend(law_items(&d, &cases, &models, &mut skipped));
    }
    Ok(Some(Pure { file: out, impls: d.impls, skipped }))
}

struct Desugar<'f> {
    file: &'f File,
    traits: HashMap<&'f str, &'f TraitItem>,
    impls: Vec<PureImpl>,
}

/// A (law, instance) the generated model checks.
struct Case {
    ctor: String,
    law: FnItem,
    instance: TypeExpr,
}

impl<'f> Desugar<'f> {
    /// Refuses `any P` and `type P = ..` for a pure trait `P`: it is a bound, never a value.
    fn check_uses(&self) -> R<()> {
        let mut bad = None;
        let mut visit = |t: &TypeExpr| {
            if let TypeExprKind::AnyTrait(p, _) = &t.kind
                && self.traits.contains_key(p.text().as_str())
                && bad.is_none()
            {
                bad = Some((p.span, p.text()));
            }
        };
        for item in &self.file.items {
            item_types(item, &mut visit);
        }
        if let Some((span, name)) = bad {
            return err(
                span,
                format!(
                    "{name} is a pure trait: a bound (`impl<T: {name}> ..`), not a value type (`any {name}`)"
                ),
            );
        }
        for item in &self.file.items {
            if let Item::Model(m) = item {
                for e in &m.entries {
                    if let ModelEntry::Type { ty, span, .. } = e
                        && self.traits.contains_key(ty.text().as_str())
                    {
                        return err(
                            *span,
                            format!("{} is a pure trait: a model doesn't bind it", ty.text()),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// The impl of `tr` that `t` is an instance of, with the impl's type parameters bound,
    /// when `t` meets the impl's bounds.
    fn implements(&self, t: &TypeExpr, tr: &str, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        let TypeExprKind::Path(p, args) = &t.kind else { return false };
        if p.segments.len() != 1 {
            return false;
        }
        self.impls.iter().any(|imp| {
            imp.trait_name == tr
                && imp.item.ty.text == p.last().text
                && imp.item.ty_args.len() == args.len()
                && match bind(&imp.item.type_params, &imp.item.ty_args, args) {
                    Some(subst) => imp.item.bounds.iter().all(|b| {
                        b.traits.iter().all(|bt| {
                            subst
                                .get(&b.param.text)
                                .is_some_and(|a| self.implements(a, &bt.text(), depth + 1))
                        })
                    }),
                    None => false,
                }
        })
    }

    /// Whether `t` has finitely many values, from the declarations of the file.
    fn finite(&self, t: &TypeExpr, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match &t.kind {
            TypeExprKind::Range { .. } => true,
            TypeExprKind::Fn { .. } | TypeExprKind::AnyTrait(..) => false,
            TypeExprKind::Tuple(ts) => ts.iter().all(|t| self.finite(t, depth + 1)),
            TypeExprKind::Path(p, args) => {
                if p.segments.len() != 1 {
                    return false;
                }
                let all = |ts: &[TypeExpr]| ts.iter().all(|t| self.finite(t, depth + 1));
                match p.last().text.as_str() {
                    "Bool" => args.is_empty(),
                    "Option" | "Set" | "Map" => !args.is_empty() && all(args),
                    _ => {
                        for item in &self.file.items {
                            match item {
                                Item::Type(ti) if ti.name.text == p.last().text => {
                                    let subst = params_to(&ti.type_params, args);
                                    return match &ti.def {
                                        TypeDef::Atoms => true,
                                        TypeDef::Alias(a) => {
                                            self.finite(&subst_ty(a, &subst), depth + 1)
                                        }
                                        TypeDef::Variant(ctors) => {
                                            ctors.iter().all(|c| match &c.payload {
                                                Payload::None => true,
                                                Payload::Positional(ts) => ts.iter().all(|t| {
                                                    self.finite(&subst_ty(t, &subst), depth + 1)
                                                }),
                                                Payload::Named(fs) => fs.iter().all(|f| {
                                                    self.finite(&subst_ty(&f.ty, &subst), depth + 1)
                                                }),
                                            })
                                        }
                                    };
                                }
                                Item::Struct(s) if s.name.text == p.last().text => {
                                    let subst = params_to(&s.type_params, args);
                                    return s
                                        .fields
                                        .iter()
                                        .all(|f| self.finite(&subst_ty(&f.ty, &subst), depth + 1));
                                }
                                _ => {}
                            }
                        }
                        false
                    }
                }
            }
        }
    }

    /// Every (law, instance): the types written in the file's non-generic items that implement
    /// a trait with laws and have finitely many values, in the order the file writes them.
    fn cases(&self) -> Vec<Case> {
        let mut written: Vec<TypeExpr> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut collect = |t: &TypeExpr| {
            let text = ty_text(t);
            if seen.insert(text) {
                written.push(t.clone());
            }
        };
        for item in &self.file.items {
            let generic = match item {
                Item::Struct(s) => !s.type_params.is_empty(),
                Item::Type(t) => !t.type_params.is_empty(),
                Item::Impl(i) => !i.type_params.is_empty(),
                Item::Trait(_) => true,
                _ => false,
            };
            if !generic {
                item_types(item, &mut collect);
            }
        }
        // Impls of built-in types with no type parameters are instances even if no field
        // names them (`impl Crdt for Bool`), as are non-generic impl targets.
        for imp in &self.impls {
            if imp.item.type_params.is_empty() {
                collect(&impl_type(&imp.item));
            }
        }
        let mut cases = Vec::new();
        let mut ctors: HashSet<String> = HashSet::new();
        for (name, decl) in sorted(&self.traits) {
            if decl.laws.is_empty() {
                continue;
            }
            for t in &written {
                if !self.implements(t, name, 0) || !self.finite(t, 0) {
                    continue;
                }
                for law in &decl.laws {
                    let mut ctor =
                        format!("{}_{}_{}", name, law.name.text, ident_text(&ty_text(t)));
                    while !ctors.insert(ctor.clone()) {
                        ctor.push('_');
                    }
                    cases.push(Case { ctor, law: law.clone(), instance: t.clone() });
                }
            }
        }
        cases
    }
}

fn sorted<'a, V>(m: &'a HashMap<&'a str, V>) -> Vec<(&'a str, &'a V)> {
    let mut v: Vec<(&str, &V)> = m.iter().map(|(k, v)| (*k, v)).collect();
    v.sort_by_key(|(k, _)| *k);
    v
}

/// Binds an impl's type parameters by matching its pattern `ty_args` against `args`.
fn bind(
    params: &[Ident],
    pats: &[TypeExpr],
    args: &[TypeExpr],
) -> Option<HashMap<String, TypeExpr>> {
    let names: HashSet<&str> = params.iter().map(|p| p.text.as_str()).collect();
    let mut subst: HashMap<String, TypeExpr> = HashMap::new();
    for (pat, arg) in pats.iter().zip(args) {
        if let TypeExprKind::Path(p, pargs) = &pat.kind
            && p.segments.len() == 1
            && pargs.is_empty()
            && names.contains(p.last().text.as_str())
        {
            match subst.get(&p.last().text) {
                Some(prev) if ty_text(prev) != ty_text(arg) => return None,
                Some(_) => {}
                None => {
                    subst.insert(p.last().text.clone(), arg.clone());
                }
            }
        } else if ty_text(pat) != ty_text(arg) {
            return None;
        }
    }
    Some(subst)
}

fn params_to(params: &[Ident], args: &[TypeExpr]) -> HashMap<String, TypeExpr> {
    params.iter().zip(args).map(|(p, a)| (p.text.clone(), a.clone())).collect()
}

/// `t` with its type parameters replaced.
fn subst_ty(t: &TypeExpr, subst: &HashMap<String, TypeExpr>) -> TypeExpr {
    if subst.is_empty() {
        return t.clone();
    }
    let kind = match &t.kind {
        TypeExprKind::Path(p, args) if args.is_empty() && p.segments.len() == 1 => {
            if let Some(r) = subst.get(&p.last().text) {
                return r.clone();
            }
            t.kind.clone()
        }
        TypeExprKind::Path(p, args) => {
            TypeExprKind::Path(p.clone(), args.iter().map(|a| subst_ty(a, subst)).collect())
        }
        TypeExprKind::AnyTrait(p, args) => {
            TypeExprKind::AnyTrait(p.clone(), args.iter().map(|a| subst_ty(a, subst)).collect())
        }
        TypeExprKind::Tuple(ts) => {
            TypeExprKind::Tuple(ts.iter().map(|a| subst_ty(a, subst)).collect())
        }
        TypeExprKind::Fn { params, ret } => TypeExprKind::Fn {
            params: params.iter().map(|p| subst_ty(p, subst)).collect(),
            ret: Box::new(subst_ty(ret, subst)),
        },
        TypeExprKind::Range { .. } => t.kind.clone(),
    };
    TypeExpr { kind, span: t.span }
}

/// The type an impl is for: `Lww<T>`, `Bool`.
fn impl_type(i: &ImplItem) -> TypeExpr {
    let path = Path { segments: vec![i.ty.clone()], span: i.ty.span };
    TypeExpr { kind: TypeExprKind::Path(path, i.ty_args.clone()), span: i.ty.span }
}

/// The type as written, without spans: `Map<Alias, Lww<Bool>>`.
pub(crate) fn ty_text(t: &TypeExpr) -> String {
    let list = |ts: &[TypeExpr]| ts.iter().map(ty_text).collect::<Vec<_>>().join(", ");
    match &t.kind {
        TypeExprKind::Path(p, args) if args.is_empty() => p.text(),
        TypeExprKind::Path(p, args) => format!("{}<{}>", p.text(), list(args)),
        TypeExprKind::AnyTrait(p, args) if args.is_empty() => format!("any {}", p.text()),
        TypeExprKind::AnyTrait(p, args) => format!("any {}<{}>", p.text(), list(args)),
        TypeExprKind::Fn { params, ret } => format!("fn({}) -> {}", list(params), ty_text(ret)),
        TypeExprKind::Tuple(ts) => format!("({})", list(ts)),
        TypeExprKind::Range { lo, hi, inclusive } => {
            format!("{}{}{}", expr_text(lo), if *inclusive { "..=" } else { ".." }, expr_text(hi))
        }
    }
}

fn expr_text(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Int(i) => i.to_string(),
        ExprKind::Path(p) => p.text(),
        ExprKind::Unary { operand, .. } => format!("-{}", expr_text(operand)),
        _ => "_".into(),
    }
}

/// `Map<Alias, Lww<Bool>>` as a name part: `Map_Alias_Lww_Bool`.
fn ident_text(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(c);
        } else if !out.ends_with('_') && !out.is_empty() {
            out.push('_');
        }
    }
    out.trim_end_matches('_').to_owned()
}

/// Checks that `imp` gives exactly `decl`'s `fn`s, with its signatures, `Self` read as the
/// impl's type.
fn conforms(decl: &TraitItem, imp: &ImplItem) -> R<()> {
    let target = impl_type(imp);
    let mut self_map = HashMap::new();
    self_map.insert("Self".to_owned(), target.clone());
    let norm = |t: &TypeExpr| ty_text(&subst_ty(t, &self_map));
    for f in &imp.items {
        let Some(m) = decl.items.iter().find(|m| m.name.text == f.name.text) else {
            return err(
                f.name.span,
                format!("{} is not a member of {}", f.name.text, decl.name.text),
            );
        };
        let what = format!("{}::{} for {}", decl.name.text, m.name.text, ty_text(&target));
        if f.kind != m.kind || f.is_spec != m.is_spec {
            return err(
                f.name.span,
                format!(
                    "{what}: the trait declares it `{}`",
                    if m.is_spec { "spec fn" } else { "fn" }
                ),
            );
        }
        let mode = |s: Option<SelfParam>| s.map(|s| s.mode);
        if mode(f.self_param) != mode(m.self_param) {
            return err(f.name.span, format!("{what}: `self` differs from the trait's"));
        }
        if f.params.len() != m.params.len() {
            return err(
                f.name.span,
                format!("{what} takes {} parameters, as the trait says", m.params.len()),
            );
        }
        for (fp, mp) in f.params.iter().zip(&m.params) {
            if norm(&fp.ty) != norm(&mp.ty) {
                return err(
                    fp.ty.span,
                    format!("{what}: {} is a {} in the trait", fp.name.text, norm(&mp.ty)),
                );
            }
        }
        if norm(&f.ret) != norm(&m.ret) {
            return err(f.ret.span, format!("{what} returns a {} in the trait", norm(&m.ret)));
        }
    }
    for m in &decl.items {
        if !imp.items.iter().any(|f| f.name.text == m.name.text) {
            return err(
                imp.ty.span,
                format!("this impl of {} has no {}", decl.name.text, m.name.text),
            );
        }
    }
    Ok(())
}

/// `law name(a: Self, b: Self) { cond }` as the method `fn __law_name(self, b: X) -> Bool {
/// let a = self; cond }` of the impl for `X`.
fn law_method(law: &FnItem, self_ty: &TypeExpr) -> R<FnItem> {
    let first = law.params.first().filter(|p| ty_text(&p.ty) == "Self");
    let Some(first) = first else {
        return err(
            law.name.span,
            format!("law {}: its first parameter is a `Self`", law.name.text),
        );
    };
    let mut self_map = HashMap::new();
    self_map.insert("Self".to_owned(), self_ty.clone());
    let span = law.span;
    let mut params = law.params[1..].to_vec();
    for p in &mut params {
        p.ty = subst_ty(&p.ty, &self_map);
    }
    let mut body = law.body.clone();
    body.stmts.insert(
        0,
        Stmt::Let {
            pattern: Pattern { kind: PatternKind::Path(path1(&first.name)), span: first.name.span },
            ty: None,
            value: Expr { kind: ExprKind::SelfValue, span: first.name.span },
            span: first.span,
        },
    );
    Ok(FnItem {
        type_params: Vec::new(),
        is_spec: false,
        kind: FnKind::Fn,
        name: Ident { text: format!("{LAW_PREFIX}{}", law.name.text), span: law.name.span },
        self_param: Some(SelfParam { mode: SelfMode::Move, span }),
        params,
        ret: law.ret.clone(),
        body,
        span,
    })
}

fn path1(i: &Ident) -> Path {
    Path { segments: vec![i.clone()], span: i.span }
}

fn ident(text: &str, span: Span) -> Ident {
    Ident { text: text.to_owned(), span }
}

fn ex(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn block(tail: Expr) -> Block {
    let span = tail.span;
    Block { stmts: Vec::new(), tail: Box::new(tail), span }
}

/// The names of the generated state type and its one field's variant type.
const STATE: &str = "Laws";
const CASE: &str = "Laws__Case";

/// The items that check the laws: the state type, its impl, and one model per model of the
/// file that has a (law, instance) with few enough inputs.
fn law_items(
    d: &Desugar<'_>,
    cases: &[Case],
    models: &[ModelItem],
    skipped: &mut Vec<(String, Span, String)>,
) -> Vec<Item> {
    let file = d.file;
    let span = cases[0].law.span;
    let st = ident(STATE, span);
    let st_ty = TypeExpr { kind: TypeExprKind::Path(path1(&st), Vec::new()), span };
    let case = ident(CASE, span);
    let case_ty = TypeExpr { kind: TypeExprKind::Path(path1(&case), Vec::new()), span };
    let case_field = ident("case", span);
    let wrap = |e: Expr| {
        let s = e.span;
        ex(
            ExprKind::Struct {
                path: path1(&st),
                type_args: Vec::new(),
                fields: vec![(case_field.clone(), Some(e))],
                base: None,
            },
            s,
        )
    };
    // type Laws__Case = | Crdt_commutative_Bool(Bool, Bool) | ..
    let ctors = cases
        .iter()
        .map(|c| CtorDecl {
            name: ident(&c.ctor, c.law.span),
            payload: Payload::Positional(vec![c.instance.clone(); c.law.params.len()]),
            span: c.law.span,
        })
        .collect();
    let ty_item = Item::Type(TypeItem {
        name: case.clone(),
        type_params: Vec::new(),
        def: TypeDef::Variant(ctors),
        span,
    });
    let st_item = Item::Struct(StructItem {
        name: st.clone(),
        type_params: Vec::new(),
        fields: vec![FieldDecl { name: case_field.clone(), ty: case_ty, span }],
        derived: Vec::new(),
        span,
    });
    // `any a: T, b: T { Laws { case: Crdt_commutative_T(a, b) } }`, one per case.
    let arms: Vec<Expr> = cases
        .iter()
        .map(|c| {
            let s = c.law.span;
            let names: Vec<Ident> = c.law.params.iter().map(|p| p.name.clone()).collect();
            let binders = names
                .iter()
                .map(|n| Binder {
                    pattern: Pattern { kind: PatternKind::Path(path1(n)), span: n.span },
                    domain: Domain::Type(c.instance.clone()),
                    span: s,
                })
                .collect();
            let args = names
                .iter()
                .map(|n| Arg { name: None, value: ex(ExprKind::Path(path1(n)), n.span) })
                .collect();
            let call = ex(
                ExprKind::Call {
                    callee: Box::new(ex(ExprKind::Path(path1(&ident(&c.ctor, s))), s)),
                    args,
                },
                s,
            );
            ex(ExprKind::Any { binders, body: AnyBody::Block(block(wrap(call))) }, s)
        })
        .collect();
    let next = FnItem {
        type_params: Vec::new(),
        is_spec: false,
        kind: FnKind::Action,
        name: ident("next", span),
        self_param: Some(SelfParam { mode: SelfMode::Move, span }),
        params: Vec::new(),
        ret: st_ty.clone(),
        body: block(ex(ExprKind::SelfValue, span)),
        span,
    };
    // fn Crdt_commutative_Bool(self) -> Bool { match self.case { Case(a, b) => a.__law_commutative(b), _ => true } }
    let bool_ty =
        TypeExpr { kind: TypeExprKind::Path(path1(&ident("Bool", span)), Vec::new()), span };
    let mut fns = vec![next];
    for c in cases {
        let s = c.law.span;
        let names: Vec<Ident> = c.law.params.iter().map(|p| p.name.clone()).collect();
        let pat = Pattern {
            kind: PatternKind::Positional(
                path1(&ident(&c.ctor, s)),
                names
                    .iter()
                    .map(|n| Pattern { kind: PatternKind::Path(path1(n)), span: n.span })
                    .collect(),
            ),
            span: s,
        };
        let call = ex(
            ExprKind::Method {
                receiver: Box::new(ex(ExprKind::Path(path1(&names[0])), s)),
                method: ident(&format!("{LAW_PREFIX}{}", c.law.name.text), c.law.name.span),
                args: names[1..]
                    .iter()
                    .map(|n| Arg { name: None, value: ex(ExprKind::Path(path1(n)), n.span) })
                    .collect(),
            },
            s,
        );
        let mut arms = vec![Arm { guard: None, pattern: pat, body: call, span: s }];
        if cases.len() > 1 {
            arms.push(Arm {
                guard: None,
                pattern: Pattern { kind: PatternKind::Wild, span: s },
                body: ex(ExprKind::Bool(true), s),
                span: s,
            });
        }
        let scrutinee = ex(
            ExprKind::Field {
                base: Box::new(ex(ExprKind::SelfValue, s)),
                field: case_field.clone(),
            },
            s,
        );
        let body = ex(ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, s);
        fns.push(FnItem {
            type_params: Vec::new(),
            is_spec: false,
            kind: FnKind::Fn,
            name: ident(&c.ctor, c.law.name.span),
            self_param: Some(SelfParam { mode: SelfMode::Move, span: s }),
            params: Vec::new(),
            ret: bool_ty.clone(),
            body: block(body),
            span: s,
        });
    }
    let fn_path = |name: &str| {
        let p = Path { segments: vec![st.clone(), ident(name, span)], span };
        ex(ExprKind::Path(p), span)
    };
    let mut laws_models = Vec::new();
    for m in models {
        let mut entries = bindings(m, file);
        let laws_name = format!("{}_laws", m.name.text);
        let sizes = Sizes::of(&entries, file);
        let keep: Vec<usize> = (0..cases.len())
            .filter(|&i| {
                let c = &cases[i];
                let n = c.law.params.len() as u32;
                let inputs = d.size(&c.instance, &sizes, 0).and_then(|v| v.checked_pow(n));
                match inputs {
                    Some(k) if k <= LAW_LIMIT => true,
                    _ => {
                        let how = match inputs {
                            Some(k) => format!("{k} inputs"),
                            None => "too many inputs to count".into(),
                        };
                        skipped.push((
                            laws_name.clone(),
                            c.law.span,
                            format!(
                                "law {} isn't checked for {} in model {laws_name}: {how}, more than {LAW_LIMIT}",
                                c.law.name.text,
                                ty_text(&c.instance)
                            ),
                        ));
                        false
                    }
                }
            })
            .collect();
        if keep.is_empty() {
            continue;
        }
        // action init_mc() -> Laws { any { .. the kept cases' arms .. } }
        let init_name = format!("init_{}", m.name.text);
        fns.push(FnItem {
            type_params: Vec::new(),
            is_spec: false,
            kind: FnKind::Action,
            name: ident(&init_name, m.name.span),
            self_param: None,
            params: Vec::new(),
            ret: st_ty.clone(),
            body: block(ex(
                ExprKind::Any {
                    binders: Vec::new(),
                    body: AnyBody::Arms(keep.iter().map(|&i| arms[i].clone()).collect()),
                },
                span,
            )),
            span,
        });
        let at = m.name.span;
        entries.push(ModelEntry::Set {
            key: ident("init", at),
            value: fn_path(&init_name),
            span: at,
        });
        entries.push(ModelEntry::Set { key: ident("next", at), value: fn_path("next"), span: at });
        let invs = keep.iter().map(|&i| fn_path(&cases[i].ctor)).collect();
        entries.push(ModelEntry::Set {
            key: ident("invariants", at),
            value: ex(ExprKind::Seq(invs), at),
            span: at,
        });
        laws_models.push(Item::Model(ModelItem {
            name: ident(&laws_name, at),
            base: None,
            entries,
            span: m.span,
        }));
    }
    let impl_item = Item::Impl(ImplItem {
        type_params: Vec::new(),
        bounds: Vec::<Bound>::new(),
        trait_path: None,
        trait_args: Vec::new(),
        ty: st.clone(),
        ty_args: Vec::new(),
        items: fns,
        span,
    });
    let mut out = vec![ty_item, st_item, impl_item];
    out.extend(laws_models);
    out
}

/// How many values the model's atom types have, and its and the file's integer constants.
struct Sizes {
    atoms: HashMap<String, u128>,
    consts: HashMap<String, i64>,
}

impl Sizes {
    fn of(entries: &[ModelEntry], file: &File) -> Sizes {
        let mut atoms = HashMap::new();
        let mut consts = HashMap::new();
        for item in &file.items {
            if let Item::Const(c) = item
                && let Some(v) = c.value.as_ref().and_then(int_of)
            {
                consts.insert(c.name.text.clone(), v);
            }
        }
        for e in entries {
            match e {
                ModelEntry::Atoms { ty, atoms: a, .. } => {
                    atoms.insert(ty.text.clone(), a.len() as u128);
                }
                ModelEntry::Const { name, value, .. } => {
                    if let Some(v) = int_of(value) {
                        consts.insert(name.text.clone(), v);
                    }
                }
                _ => {}
            }
        }
        Sizes { atoms, consts }
    }

    fn int(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            ExprKind::Path(p) if p.segments.len() == 1 => self.consts.get(&p.last().text).copied(),
            _ => int_of(e),
        }
    }
}

fn int_of(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(i) => Some(*i),
        ExprKind::Unary { operand, .. } => int_of(operand).map(|i| -i),
        _ => None,
    }
}

impl Desugar<'_> {
    /// How many values `t` has in a model with `sizes`, or `None` when that isn't known or is
    /// past `u128`. A map's values are its partial functions, `(|V| + 1)^|K|`.
    fn size(&self, t: &TypeExpr, sizes: &Sizes, depth: usize) -> Option<u128> {
        if depth > 32 {
            return None;
        }
        let rec = |t: &TypeExpr| self.size(t, sizes, depth + 1);
        let prod = |ts: &mut dyn Iterator<Item = Option<u128>>| {
            let mut acc = 1u128;
            for n in ts {
                acc = acc.checked_mul(n?)?;
            }
            Some(acc)
        };
        match &t.kind {
            TypeExprKind::Range { lo, hi, inclusive } => {
                let (lo, hi) = (sizes.int(lo)?, sizes.int(hi)?);
                let n = hi - lo + i64::from(*inclusive);
                Some(n.max(0) as u128)
            }
            TypeExprKind::Fn { .. } | TypeExprKind::AnyTrait(..) => None,
            TypeExprKind::Tuple(ts) => prod(&mut ts.iter().map(rec)),
            TypeExprKind::Path(p, args) => {
                if p.segments.len() != 1 {
                    return None;
                }
                let name = p.last().text.as_str();
                match (name, args.as_slice()) {
                    ("Bool", []) => Some(2),
                    ("Option", [a]) => rec(a)?.checked_add(1),
                    ("Set", [a]) => 2u128.checked_pow(u32::try_from(rec(a)?).ok()?),
                    ("Map", [k, v]) => {
                        rec(v)?.checked_add(1)?.checked_pow(u32::try_from(rec(k)?).ok()?)
                    }
                    _ => {
                        if let Some(n) = sizes.atoms.get(name) {
                            return Some(*n);
                        }
                        for item in &self.file.items {
                            match item {
                                Item::Type(ti) if ti.name.text == name => {
                                    let subst = params_to(&ti.type_params, args);
                                    return match &ti.def {
                                        TypeDef::Atoms => None,
                                        TypeDef::Alias(a) => rec(&subst_ty(a, &subst)),
                                        TypeDef::Variant(cs) => {
                                            cs.iter().try_fold(0u128, |acc, c| {
                                                let n = match &c.payload {
                                                    Payload::None => Some(1),
                                                    Payload::Positional(ts) => prod(
                                                        &mut ts
                                                            .iter()
                                                            .map(|t| rec(&subst_ty(t, &subst))),
                                                    ),
                                                    Payload::Named(fs) => prod(
                                                        &mut fs
                                                            .iter()
                                                            .map(|f| rec(&subst_ty(&f.ty, &subst))),
                                                    ),
                                                };
                                                acc.checked_add(n?)
                                            })
                                        }
                                    };
                                }
                                Item::Struct(st) if st.name.text == name => {
                                    let subst = params_to(&st.type_params, args);
                                    return prod(
                                        &mut st
                                            .fields
                                            .iter()
                                            .map(|f| rec(&subst_ty(&f.ty, &subst))),
                                    );
                                }
                                _ => {}
                            }
                        }
                        None
                    }
                }
            }
        }
    }
}

/// A model's atoms, constants and type bindings, its bases' first.
fn bindings(m: &ModelItem, file: &File) -> Vec<ModelEntry> {
    let mut chain = vec![m];
    let mut cur = m;
    while let Some(base) = &cur.base {
        let Some(b) = file.items.iter().find_map(|item| match item {
            Item::Model(b) if b.name.text == base.text => Some(b),
            _ => None,
        }) else {
            break;
        };
        if chain.iter().any(|c| c.name.text == b.name.text) {
            break;
        }
        chain.push(b);
        cur = b;
    }
    let mut out: Vec<ModelEntry> = Vec::new();
    for model in chain.iter().rev() {
        for e in &model.entries {
            let key = match e {
                ModelEntry::Atoms { ty, .. } => format!("type {}", ty.text),
                ModelEntry::Type { ty, .. } => format!("type {}", ty.text()),
                ModelEntry::Const { name, .. } => format!("const {}", name.text),
                _ => continue,
            };
            out.retain(|o| {
                let k = match o {
                    ModelEntry::Atoms { ty, .. } => format!("type {}", ty.text),
                    ModelEntry::Type { ty, .. } => format!("type {}", ty.text()),
                    ModelEntry::Const { name, .. } => format!("const {}", name.text),
                    _ => String::new(),
                };
                k != key
            });
            out.push(e.clone());
        }
    }
    out
}

/// Calls `f` on every type expression of `item`, nested ones included.
fn item_types(item: &Item, f: &mut impl FnMut(&TypeExpr)) {
    let mut ty = |t: &TypeExpr| walk_ty(t, f);
    match item {
        Item::Struct(s) => {
            s.fields.iter().for_each(|fd| ty(&fd.ty));
            s.derived.iter().for_each(|d| func_types(d, f));
        }
        Item::Type(t) => match &t.def {
            TypeDef::Atoms => {}
            TypeDef::Alias(a) => ty(a),
            TypeDef::Variant(cs) => {
                for c in cs {
                    match &c.payload {
                        Payload::None => {}
                        Payload::Positional(ts) => ts.iter().for_each(&mut ty),
                        Payload::Named(fs) => fs.iter().for_each(|fd| ty(&fd.ty)),
                    }
                }
            }
        },
        Item::Impl(i) => i.items.iter().for_each(|fi| func_types(fi, f)),
        Item::Trait(t) => {
            for m in &t.items {
                m.params.iter().for_each(|p| walk_ty(&p.ty, f));
                walk_ty(&m.ret, f);
            }
        }
        Item::Fn(fi) => func_types(fi, f),
        Item::Const(c) => ty(&c.ty),
        _ => {}
    }
}

fn walk_ty(t: &TypeExpr, f: &mut impl FnMut(&TypeExpr)) {
    f(t);
    match &t.kind {
        TypeExprKind::Path(_, args)
        | TypeExprKind::AnyTrait(_, args)
        | TypeExprKind::Tuple(args) => args.iter().for_each(|a| walk_ty(a, f)),
        TypeExprKind::Fn { params, ret } => {
            params.iter().chain([ret.as_ref()]).for_each(|ty| walk_ty(ty, f))
        }
        TypeExprKind::Range { .. } => {}
    }
}

fn func_types(fi: &FnItem, f: &mut impl FnMut(&TypeExpr)) {
    fi.params.iter().for_each(|p| walk_ty(&p.ty, f));
    walk_ty(&fi.ret, f);
    block_types(&fi.body, f);
}

fn block_types(b: &Block, f: &mut impl FnMut(&TypeExpr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    walk_ty(t, f);
                }
                expr_types(value, f);
            }
            Stmt::Require { cond, .. } => expr_types(cond, f),
            Stmt::RequireLet { value, .. } => expr_types(value, f),
        }
    }
    expr_types(&b.tail, f);
}

fn binder_types(bs: &[Binder], f: &mut impl FnMut(&TypeExpr)) {
    for b in bs {
        match &b.domain {
            Domain::Type(t) => walk_ty(t, f),
            Domain::In(e) => expr_types(e, f),
        }
    }
}

fn expr_types(e: &Expr, f: &mut impl FnMut(&TypeExpr)) {
    match &e.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Path(_)
        | ExprKind::SelfValue
        | ExprKind::Hole => {}
        ExprKind::GenericPath { type_args, .. } => type_args.iter().for_each(|t| walk_ty(t, f)),
        ExprKind::Tuple(xs) | ExprKind::Set(xs) | ExprKind::Seq(xs) => {
            xs.iter().for_each(|x| expr_types(x, f))
        }
        ExprKind::SetOf { value, binders, filter } | ExprKind::SeqOf { value, binders, filter } => {
            binder_types(binders, f);
            expr_types(value, f);
            if let Some(x) = filter {
                expr_types(x, f);
            }
        }
        ExprKind::Map(kvs) => kvs.iter().for_each(|(k, v)| {
            expr_types(k, f);
            expr_types(v, f);
        }),
        ExprKind::MapOf { key, value, binders } => {
            binder_types(binders, f);
            expr_types(key, f);
            expr_types(value, f);
        }
        ExprKind::Struct { type_args, fields, base, .. } => {
            type_args.iter().for_each(|t| walk_ty(t, f));
            fields.iter().filter_map(|(_, v)| v.as_ref()).for_each(|v| expr_types(v, f));
            if let Some(b) = base {
                expr_types(b, f);
            }
        }
        ExprKind::Call { callee, args } => {
            expr_types(callee, f);
            args.iter().for_each(|a| expr_types(&a.value, f));
        }
        ExprKind::Method { receiver, args, .. } => {
            expr_types(receiver, f);
            args.iter().for_each(|a| expr_types(&a.value, f));
        }
        ExprKind::Field { base, .. } | ExprKind::Component { base, .. } => expr_types(base, f),
        ExprKind::Index { base, index } => {
            expr_types(base, f);
            expr_types(index, f);
        }
        ExprKind::Try(operand) | ExprKind::Unary { operand, .. } => expr_types(operand, f),
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Range { lo: lhs, hi: rhs, .. } => {
            expr_types(lhs, f);
            expr_types(rhs, f);
        }
        ExprKind::If { cond, then, otherwise } => {
            expr_types(cond, f);
            block_types(then, f);
            if let Some(o) = otherwise {
                expr_types(o, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_types(scrutinee, f);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    expr_types(guard, f);
                }
                expr_types(&arm.body, f);
            }
        }
        ExprKind::Block(b) | ExprKind::Within { body: b, .. } => block_types(b, f),
        ExprKind::Quant { binders, body, .. } => {
            binder_types(binders, f);
            block_types(body, f);
        }
        ExprKind::Any { binders, body } => {
            binder_types(binders, f);
            match body {
                AnyBody::Arms(xs) => xs.iter().for_each(|x| expr_types(x, f)),
                AnyBody::Block(b) => block_types(b, f),
            }
        }
        ExprKind::Random { set, outcome, .. } => {
            expr_types(set, f);
            block_types(outcome, f);
        }
        ExprKind::Closure { params, ret, body, .. } => {
            params.iter().filter_map(|p| p.ty.as_ref()).chain(ret).for_each(|ty| walk_ty(ty, f));
            expr_types(body, f);
        }
    }
}
