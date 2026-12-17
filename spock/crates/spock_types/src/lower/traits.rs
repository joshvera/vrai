//! Traits, opaque `any Trait` fields, multi-impl model expansion, and linearity (`&self` vs `self`).
//!
//! A trait declares an opaque interface of `fn`, `spec fn`, and `action` methods. A struct field
//! typed `any Net` hides the concrete implementing struct from actions and enforces linear threading
//! on `self`-consuming methods (while `&self` borrows read-only). When a model does not pin
//! `type Net = Concrete;`, the checker expands the model across every `impl Net` in scope,
//! monomorphizing each instance directly into `spock_ir` with zero IR or backend changes.

use crate::lower::dependencies::{Dependencies, Dependency};
use std::collections::{HashMap, HashSet};

use spock_ir::{self as ir, ActionId, FnId, LocalId, Step, Ty, Type, TypeDefKind, TypeId};
use spock_syntax::{
    Diagnostic, Files, SourceRoot, Span,
    ast::{self, FnKind, Item, SelfMode, TypeExpr, TypeExprKind},
};

use super::{ActiveImpls, Body, Callable, IntoSyntax, Lowerer, R, TypeName, Unit, err};
use crate::lower::defunc::FnOpacity;

/// Abstract opacity shape of a lowered expression or local.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Opaque {
    None,
    /// An opaque `any Trait` value (keyed by qualified trait name, e.g. `"Net"`).
    Trait(String),
    /// At least one path is opaque, but there is no common interface on all paths.
    Ambiguous,
    /// A tuple whose components may hold opaque trait values, e.g. `(any Net, Sent)`.
    Tuple(Vec<Opaque>),
}

impl Opaque {
    /// Join actual alternatives. A public branch weakens every private component
    /// of its sibling, even when the public tuple has no recorded shape.
    pub(super) fn join(self, other: Self) -> Self {
        crate::grow_stack(|| match (self, other) {
            (Self::None, Self::None) => Self::None,
            (Self::Trait(a), Self::Trait(b)) if a == b => Self::Trait(a),
            (Self::Tuple(a), Self::Tuple(b)) if a.len() == b.len() => {
                Self::Tuple(a.into_iter().zip(b).map(|(left, right)| left.join(right)).collect())
            }
            (Self::Tuple(items), Self::None) | (Self::None, Self::Tuple(items)) => {
                Self::Tuple(items.into_iter().map(|item| item.join(Self::None)).collect())
            }
            _ => Self::Ambiguous,
        })
    }

    pub(super) fn receiver_trait(self, span: Span) -> R<Option<String>> {
        match self {
            Self::Trait(key) => Ok(Some(key)),
            Self::Ambiguous => err(span, "method receiver has no definite opaque interface"),
            Self::None | Self::Tuple(_) => Ok(None),
        }
    }

    // Preserve the separate rules for definite Vrai effect handlers. An ambiguous
    // value never gets that exemption, even when one path is an effect.
    fn needs_interface(&self, lowerer: &Lowerer<'_>) -> bool {
        match self {
            Self::Ambiguous => true,
            Self::Tuple(parts) => parts.iter().any(|part| part.needs_interface(lowerer)),
            Self::None => false,
            Self::Trait(key) => !lowerer.is_effect(key),
        }
    }

    pub(super) fn is_opaque(&self) -> bool {
        match self {
            Opaque::None => false,
            Opaque::Trait(_) | Opaque::Ambiguous => true,
            Opaque::Tuple(items) => items.iter().any(Opaque::is_opaque),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct TraitMethodSig {
    pub is_spec: bool,
    pub kind: FnKind,
    pub self_mode: Option<SelfMode>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub ret_opaque: Opaque,
    /// Callable key of the bound implementation's method: `<Concrete as Trait>::method`.
    pub impl_key: String,
}

#[derive(Clone)]
pub(super) struct TraitImpl<'a> {
    pub unit: usize,
    pub ty_key: String,
    // Source spelling for selection. Lowered names can contain synthetic closure IDs.
    pub selection_name: Option<String>,
    pub ty_id: TypeId,
    pub item: &'a ast::ImplItem,
}

pub(super) struct TraitDef<'a> {
    pub unit: usize,
    pub item: &'a ast::TraitItem,
    pub impls: Vec<TraitImpl<'a>>,
    pub bound: Option<TypeId>,
    pub bound_key: Option<String>,
    pub methods: HashMap<String, TraitMethodSig>,
}

/// Parses an expanded model name like `ring[Net<Node, Token>=GoodNet, Disk=CrashDisk]` into
/// `("ring", [("Net<Node, Token>", "GoodNet"), ("Disk", "CrashDisk")])`.
pub(crate) fn parse_model_spec(spec: &str) -> (&str, Vec<(&str, &str)>) {
    let Some((base, rest)) = spec.split_once('[') else {
        return (spec, Vec::new());
    };
    let Some(inner) = rest.strip_suffix(']') else {
        return (spec, Vec::new());
    };
    // Either side can contain inclusive ranges inside type arguments.
    // Only a top-level '=' separates an interface from its implementation.
    let mut key = None;
    let mut bindings = Vec::new();
    // bound_text groups conditionals and complex expressions in parentheses.
    // Comparisons inside them cannot open or close a type argument list. Tuples
    // also shield their contents, including nested generic types and commas.
    let mut angles = 0usize;
    let mut parens = 0usize;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '(' => parens += 1,
            ')' => parens = parens.saturating_sub(1),
            _ if parens != 0 => continue,
            '<' => angles += 1,
            '>' if !inner[..i].ends_with('-') => angles = angles.saturating_sub(1),
            '=' if angles == 0 && key.is_none() => {
                key = Some(inner[start..i].trim());
                start = i + 1;
            }
            ',' if angles == 0 => {
                if let Some(tr) = key.take() {
                    bindings.push((tr, inner[start..i].trim()));
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    if let Some(tr) = key {
        bindings.push((tr, inner[start..].trim()));
    }
    (base, bindings)
}

/// Expand unpinned plain traits and explicitly requested effects across implementations
/// in the entry file and its imports. Fall back to single-file expansion if a module
/// cannot be read so lowering reports the diagnostic per model.
pub(crate) fn expand_models_graph(
    file: &ast::File,
    path: &str,
    root: &SourceRoot,
    files: &dyn Files,
) -> Vec<String> {
    let Ok(graph) = crate::files::read_graph(file, path, root, files) else {
        return expand_models(file);
    };
    let Ok(units) = super::units(file, path, &graph) else {
        return expand_models(file);
    };
    expand_models_units(&units)
}

/// As above, with only the entry file in scope.
pub(crate) fn expand_models(file: &ast::File) -> Vec<String> {
    let single = Unit {
        file,
        path: String::new(),
        index: 0,
        prefix: String::new(),
        used: None,
        uses: HashMap::new(),
        imported_items: HashMap::new(),
        active_impls: ActiveImpls::All,
    };
    let units = [single];
    if validate_enumerations(&units).is_err() {
        // Keep invalid models visible by their original names for lowering diagnostics.
        return file
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Model(m) => Some(m.name.text.clone()),
                _ => None,
            })
            .collect();
    }
    expand_models_units(&units)
}

fn resolved_name(units: &[Unit<'_>], start: usize, path: &ast::Path) -> (usize, String) {
    let (unit, rest) = crate::lower::resolve_path_in_units(units, start, path);
    (unit, format!("{}{}", units[unit].prefix, rest.join("::")))
}

fn qualify_in_units(units: &[Unit<'_>], start: usize, path: &ast::Path) -> String {
    resolved_name(units, start, path).1
}

pub(super) fn ast_type_label(units: &[Unit<'_>], unit: usize, t: &TypeExpr) -> String {
    let mut labels = TypeLabels::default();
    let id = labels.intern(units, unit, t, &HashMap::new());
    labels.render(id)
}

/// Keep the written argument alongside its lowered Ty so model names
/// retain aliases after substitution. Repeated arguments share a node
/// until an interface actually needs its display name.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct LabelId(usize);

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Label {
    Named(String, Vec<LabelId>),
    Tuple(Vec<LabelId>),
    Function(Vec<LabelId>, LabelId),
    // Retain the written trait argument even when the module prefix is
    // absent from the built-in's concrete identity.
    BitVec(String, ir::bitvec::BitVecType),
}

#[derive(Default)]
pub(super) struct TypeLabels {
    ids: HashMap<Label, LabelId>,
    nodes: Vec<Label>,
    resolved: HashMap<LabelId, LabelId>,
    active: HashSet<String>,
    aliases: HashMap<String, (usize, usize)>,
}

impl TypeLabels {
    fn instance(
        &mut self,
        units: &[Unit<'_>],
        unit: usize,
        base: String,
        args: &[TypeExpr],
        subst: &HashMap<String, LabelId>,
    ) -> (String, Instance) {
        let written: Vec<_> = args.iter().map(|a| self.intern(units, unit, a, subst)).collect();
        let display = self.display(&base, &written);
        let args = written.into_iter().map(|id| self.resolve(units, id)).collect();
        (display, Instance { base, args })
    }

    fn display(&self, base: &str, args: &[LabelId]) -> String {
        if args.is_empty() {
            return base.to_owned();
        }
        let labels: Vec<_> = args.iter().map(|&id| self.render(id)).collect();
        format!("{base}<{}>", labels.join(", "))
    }

    // Render the same resolved source arguments for discovery and lookup,
    // independently of the order in which lowering allocates function types.
    fn implementation_name(
        &mut self,
        units: &[Unit<'_>],
        unit: usize,
        imp: &ast::ImplItem,
        subst: &HashMap<String, LabelId>,
    ) -> String {
        let key = format!("{}{}", units[unit].prefix, imp.ty.text);
        let args: Vec<_> = imp
            .ty_args
            .iter()
            .map(|arg| {
                let written = self.intern(units, unit, arg, subst);
                self.resolve(units, written)
            })
            .collect();
        self.display(&key, &args)
    }

    pub(super) fn intern(
        &mut self,
        units: &[Unit<'_>],
        unit: usize,
        t: &TypeExpr,
        subst: &HashMap<String, LabelId>,
    ) -> LabelId {
        let mut child = |ty: &TypeExpr| self.intern(units, unit, ty, subst);
        let node = match &t.kind {
            TypeExprKind::Path(path, args) => {
                if args.is_empty()
                    && path.segments.len() == 1
                    && let Some(&actual) = subst.get(&path.last().text)
                {
                    return actual;
                }
                let (target, base) = if path.segments.len() == 1
                    && matches!(
                        path.last().text.as_str(),
                        "Bool" | "Int" | "Nat" | "Set" | "Seq" | "Option" | "Map"
                    ) {
                    (unit, path.last().text.clone())
                } else {
                    resolved_name(units, unit, path)
                };
                // As in lowering, a selective import can bind a bit-vector spelling.
                // Only a name resolved in the current unit can denote the built-in.
                if target == unit
                    && args.is_empty()
                    && path.segments.len() == 1
                    && let Ok(fixed) = path.last().text.parse::<ir::bitvec::BitVecType>()
                {
                    Label::BitVec(base, fixed)
                } else {
                    Label::Named(base, args.iter().map(child).collect())
                }
            }
            TypeExprKind::AnyTrait(path, args) => {
                let base = qualify_in_units(units, unit, path);
                Label::Named(format!("any {base}"), args.iter().map(child).collect())
            }
            TypeExprKind::Tuple(items) => Label::Tuple(items.iter().map(child).collect()),
            TypeExprKind::Range { lo, hi, inclusive } => {
                // Use the same closed bounds as pins, fields and impls.
                let qualify = |path: &ast::Path| qualify_in_units(units, unit, path);
                let lo = crate::lower::bound_text(lo, None, &qualify);
                let hi = crate::lower::bound_text(hi, (!inclusive).then_some(1), &qualify);
                Label::Named(format!("{lo}..={hi}"), Vec::new())
            }
            TypeExprKind::Fn { params, ret } => {
                Label::Function(params.iter().map(&mut child).collect(), child(ret))
            }
        };
        self.node(node)
    }

    fn node(&mut self, node: Label) -> LabelId {
        *self.ids.entry(node).or_insert_with_key(|node| {
            let id = LabelId(self.nodes.len());
            self.nodes.push(node.clone());
            id
        })
    }

    // Written labels remain available for display. Compare arguments by
    // expanding only transparent aliases, in their declaration scopes.
    // Keep the result interned too: a substitution can repeat a large tree.
    fn resolve(&mut self, units: &[Unit<'_>], id: LabelId) -> LabelId {
        if let Some(&resolved) = self.resolved.get(&id) {
            return resolved;
        }
        let resolved = crate::grow_stack(|| {
            let original = self.nodes[id.0].clone();
            let mut children = |args: Vec<LabelId>| {
                args.into_iter().map(|arg| self.resolve(units, arg)).collect::<Vec<_>>()
            };
            let node = match original {
                Label::Named(name, args) => {
                    let args = children(args);
                    if let Some(&(unit, index)) = self.aliases.get(&name)
                        && let Item::Type(alias) = &units[unit].file.items[index]
                        && let ast::TypeDef::Alias(target) = &alias.def
                        && alias.type_params.len() == args.len()
                        // Invalid cycles are diagnosed by lowering.
                        && self.active.insert(name.clone())
                    {
                        let subst =
                            alias.type_params.iter().map(|p| p.text.clone()).zip(args).collect();
                        let target = self.intern(units, unit, target, &subst);
                        let result = self.resolve(units, target);
                        self.active.remove(&name);
                        return result;
                    }
                    Label::Named(name, args)
                }
                Label::BitVec(_, fixed) => Label::BitVec(fixed.to_string(), fixed),
                Label::Tuple(args) => Label::Tuple(children(args)),
                Label::Function(args, ret) => {
                    Label::Function(children(args), self.resolve(units, ret))
                }
            };
            self.node(node)
        });
        self.resolved.insert(id, resolved);
        resolved
    }

    pub(super) fn render(&self, id: LabelId) -> String {
        let list = |args: &[LabelId]| {
            args.iter().map(|&arg| self.render(arg)).collect::<Vec<_>>().join(", ")
        };
        crate::grow_stack(|| match &self.nodes[id.0] {
            Label::Named(name, args) if args.is_empty() => name.clone(),
            Label::Named(name, args) => format!("{name}<{}>", list(args)),
            Label::BitVec(written, _) => written.clone(),
            Label::Tuple(items) => format!("({})", list(items)),
            Label::Function(params, ret) => {
                format!("fn({}) -> {}", list(params), self.render(*ret))
            }
        })
    }
}

/// Unlike a display label, a binding identity cannot contain unresolved path components.
/// Module instances with different givens are different units even for the same source.
fn interface_id<'a>(
    units: &[Unit<'a>],
    mut index: usize,
    path: &ast::Path,
) -> Option<(usize, &'a str)> {
    let (last, modules) = path.segments.split_last()?;
    for module in modules {
        index = *units[index].uses.get(&module.text)?;
    }
    let mut name = &last.text;
    if let Some((unit, original)) = units[index].imported_items.get(name) {
        index = *unit;
        name = original;
    }
    units[index].file.items.iter().find_map(|item| match item {
        Item::Trait(t) if t.name.text == *name => Some((index, t.name.text.as_str())),
        _ => None,
    })
}

/// Resolve both sides while the original declarations and aliases are still present.
/// A later model-name binding must never turn a mismatched RHS into a valid pin.
pub(super) fn validate_enumerations(units: &[Unit<'_>]) -> R<()> {
    for (index, unit) in units.iter().enumerate() {
        for item in &unit.file.items {
            let Item::Model(model) = item else { continue };
            for entry in &model.entries {
                let ast::ModelEntry::Type { ty, ty_args, target, .. } = entry else { continue };
                let TypeExprKind::AnyTrait(rhs, args) = &target.kind else { continue };
                let left = interface_id(units, index, ty);
                if left.is_none()
                    || left != interface_id(units, index, rhs)
                    || !ty_args
                        .iter()
                        .map(|a| ast_type_label(units, index, a))
                        .eq(args.iter().map(|a| ast_type_label(units, index, a)))
                {
                    return Err(Diagnostic::new(
                        target.span,
                        format!(
                            "enumeration of {} must name the same interface on both sides",
                            ty.text()
                        ),
                    )
                    .in_file(&unit.path));
                }
            }
        }
    }
    Ok(())
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Instance {
    base: String,
    args: Vec<LabelId>,
}

struct ModelTraits<'a> {
    model: &'a ast::ModelItem,
    used: Vec<(String, Instance)>,
    pinned: HashSet<Instance>,
    each: HashSet<String>,
}

struct Inventory<'a> {
    plain: HashSet<String>,
    impls: HashMap<String, Vec<(usize, &'a ast::ImplItem, String)>>,
    models: Vec<ModelTraits<'a>>,
}

// Loading a selected model needs its spellings before any generic alias
// or struct can hit the monomorphization cache. Never expand the product here.
fn discover<'a>(
    units: &[Unit<'a>],
    names: &mut TypeLabels,
    selected: Option<&str>,
) -> Inventory<'a> {
    let mut plain = HashSet::new();
    // base_trait_key -> list of (imp_unit, impl_item, short_ty_key)
    let mut impls_by_trait: HashMap<String, Vec<(usize, &ast::ImplItem, String)>> = HashMap::new();
    let mut carriers = HashMap::new();
    let mut specs: HashMap<String, (usize, &ast::SpecItem)> = HashMap::new();
    let mut fn_rets: HashMap<String, (usize, &TypeExpr)> = HashMap::new();
    let mut model_map: HashMap<&str, &ast::ModelItem> = HashMap::new();
    let mut model_list: Vec<&ast::ModelItem> = Vec::new();

    for (u_idx, unit) in units.iter().enumerate() {
        let q = |name: &str| format!("{}{name}", unit.prefix);
        for (index, item) in unit.file.items.iter().enumerate() {
            match item {
                Item::Trait(t) if t.keyword == ast::TraitKeyword::Trait => {
                    plain.insert(q(&t.name.text));
                }
                Item::Struct(s) => {
                    carriers.insert(
                        q(&s.name.text),
                        Carrier {
                            unit: u_idx,
                            params: &s.type_params,
                            members: s.fields.iter().map(|f| &f.ty).collect(),
                        },
                    );
                }
                Item::Type(t) => {
                    let ast::TypeDef::Alias(target) = &t.def else { continue };
                    names.aliases.insert(q(&t.name.text), (u_idx, index));
                    carriers.insert(
                        q(&t.name.text),
                        Carrier { unit: u_idx, params: &t.type_params, members: vec![target] },
                    );
                }
                Item::Spec(s) => {
                    specs.insert(q(&s.name.text), (u_idx, s));
                }
                Item::Model(m) if u_idx == 0 => {
                    model_map.insert(m.name.text.as_str(), m);
                    model_list.push(m);
                }
                Item::Fn(f) => {
                    fn_rets.insert(q(&f.name.text), (u_idx, &f.ret));
                }
                Item::Impl(i) => {
                    if let Some(tr) = &i.trait_path {
                        if unit.active_impls.allows(&i.ty.text) {
                            let tr_key = qualify_in_units(units, u_idx, tr);
                            impls_by_trait.entry(tr_key).or_default().push((
                                u_idx,
                                i,
                                q(&i.ty.text),
                            ));
                        }
                    } else {
                        for f in &i.items {
                            fn_rets.insert(
                                q(&format!("{}::{}", i.ty.text, f.name.text)),
                                (u_idx, &f.ret),
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut models = Vec::new();
    for m in model_list {
        if selected.is_some_and(|name| name != m.name.text) {
            continue;
        }
        let (init_expr, pinned, each) = resolve_model_traits(units, names, m, &model_map, &specs);
        let mut used = Vec::new();
        if (!impls_by_trait.is_empty() || selected.is_some())
            && let Some((init_unit, init_expr)) = init_expr
        {
            let root_struct = match &init_expr.kind {
                ast::ExprKind::Path(path) => {
                    let qpath = qualify_in_units(units, init_unit, path);
                    fn_rets
                        .get(&qpath)
                        .and_then(|(ru, ret)| match &ret.kind {
                            TypeExprKind::Path(p, args) => {
                                Some((qualify_in_units(units, *ru, p), *ru, args.as_slice()))
                            }
                            _ => None,
                        })
                        .or_else(|| {
                            qpath
                                .rsplit_once("::")
                                .map(|(prefix, _)| (prefix.to_owned(), init_unit, &[][..]))
                        })
                }
                ast::ExprKind::GenericPath { path, type_args, .. } => Some((
                    qualify_in_units(units, init_unit, path),
                    init_unit,
                    type_args.as_slice(),
                )),
                _ => None,
            };
            if let Some((name, unit, args)) = root_struct {
                used = collect_carrier_traits(units, names, &carriers, name, unit, args);
            }
        }
        models.push(ModelTraits { model: m, used, pinned, each });
    }
    Inventory { plain, impls: impls_by_trait, models }
}

fn expand_models_units(units: &[Unit<'_>]) -> Vec<String> {
    let mut names = TypeLabels::default();
    let Inventory { plain, impls, models } = discover(units, &mut names, None);
    let mut out = Vec::new();
    for ModelTraits { model, used, pinned, each } in models {
        let mut slots = HashMap::new();
        let mut displays = Vec::new();
        let mut options = Vec::new();
        for (display, instance) in used {
            let base = Instance { base: instance.base.clone(), args: Vec::new() };
            if pinned.contains(&instance)
                || pinned.contains(&base)
                // An effect opt-in names the written spelling(s) to display.
                || !(plain.contains(&instance.base)
                    || each.contains(&display)
                    || each.contains(&instance.base))
            {
                continue;
            }
            // Keep every spelling in field order but branch only once per
            // resolved instance, even for non-adjacent equivalent arguments.
            if let Some(&slot) = slots.get(&instance) {
                displays.push((display, slot));
                continue;
            }
            let slot = slots.len();
            displays.push((display, slot));
            // A short name is sufficient only among the implementations of
            // this particular instance. Keep the impl substitution for collisions.
            let mut matches = Vec::new();
            let mut counts = HashMap::new();
            for (iu, imp, key) in impls.get(&instance.base).into_iter().flatten() {
                if let Some(subst) = impl_substitution(units, &mut names, *iu, imp, &instance.args)
                {
                    *counts.entry(key).or_insert(0usize) += 1;
                    matches.push((*iu, *imp, key, subst));
                }
            }
            let mut matching = Vec::new();
            for (unit, imp, key, subst) in matches {
                let choice = if counts.get(key) == Some(&1) {
                    key.clone()
                } else {
                    names.implementation_name(units, unit, imp, &subst)
                };
                if !matching.contains(&choice) {
                    matching.push(choice);
                }
            }
            slots.insert(instance, slot);
            options.push(matching);
        }
        if options.is_empty() || options.iter().any(Vec::is_empty) {
            out.push(model.name.text.clone());
            continue;
        }
        let mut combos = vec![Vec::new()];
        for impls in &options {
            let mut next = Vec::new();
            for combo in &combos {
                for key in impls {
                    let mut choices = combo.clone();
                    choices.push(key);
                    next.push(choices);
                }
            }
            combos = next;
        }
        for combo in combos {
            let suffix: Vec<_> =
                displays.iter().map(|(name, slot)| format!("{name}={}", combo[*slot])).collect();
            out.push(format!("{}[{}]", model.name.text, suffix.join(", ")));
        }
    }
    out
}

fn impl_substitution(
    units: &[Unit<'_>],
    names: &mut TypeLabels,
    imp_unit: usize,
    imp: &ast::ImplItem,
    arg_labels: &[LabelId],
) -> Option<HashMap<String, LabelId>> {
    if imp.trait_args.len() != arg_labels.len() {
        return None;
    }
    let params: HashSet<&str> = imp.type_params.iter().map(|p| p.text.as_str()).collect();
    let mut bound: HashMap<String, LabelId> = HashMap::new();
    // Discovery runs before lowering, so decompose resolved labels in the same
    // left-to-right order as match_pattern decomposes the receiver's types.
    let mut pending: Vec<_> = imp.trait_args.iter().zip(arg_labels.iter().copied()).rev().collect();
    while let Some((pat, actual)) = pending.pop() {
        let Some((head, args)) = crate::lower::pure_impls::parameterized_path(pat, &params) else {
            let pat_label = names.intern(units, imp_unit, pat, &bound);
            if names.resolve(units, pat_label) != actual {
                return None;
            }
            continue;
        };
        if args.is_empty() {
            if *bound.entry(head.to_owned()).or_insert(actual) != actual {
                return None;
            }
            continue;
        }
        let Label::Named(base, parts) = &names.nodes[actual.0] else { return None };
        let same_head = match head {
            "Set" | "Seq" | "Map" | "Option" => base == head,
            _ => *base == format!("{}{head}", units[imp_unit].prefix),
        };
        if !same_head || args.len() != parts.len() {
            return None;
        }
        pending.extend(args.iter().zip(parts.iter().copied()).rev());
    }
    (bound.len() == imp.type_params.len()).then_some(bound)
}

fn resolve_model_traits<'a>(
    units: &[Unit<'a>],
    names: &mut TypeLabels,
    model: &'a ast::ModelItem,
    models: &HashMap<&'a str, &'a ast::ModelItem>,
    specs: &HashMap<String, (usize, &'a ast::SpecItem)>,
) -> (Option<(usize, &'a ast::Expr)>, HashSet<Instance>, HashSet<String>) {
    let mut chain = Vec::new();
    let mut seen = HashSet::new();
    let mut cur = Some(model);
    while let Some(m) = cur {
        if !seen.insert(m.name.text.as_str()) {
            break;
        }
        chain.push(m);
        cur = m.base.as_ref().and_then(|b| models.get(b.text.as_str()).copied());
    }
    chain.reverse();
    let mut init_expr: Option<(usize, &'a ast::Expr)> = None;
    let mut pinned = HashSet::new();
    let mut each = HashSet::new();
    for m in chain {
        for entry in &m.entries {
            match entry {
                ast::ModelEntry::Type { ty, ty_args, target, .. } => {
                    let base = qualify_in_units(units, 0, ty);
                    let (display, key) = names.instance(units, 0, base, ty_args, &HashMap::new());
                    if matches!(target.kind, TypeExprKind::AnyTrait(..)) {
                        pinned.remove(&key);
                        each.insert(display);
                    } else {
                        each.remove(&display);
                        pinned.insert(key);
                    }
                }
                ast::ModelEntry::Set { key, value, .. } if key.text == "init" => {
                    init_expr = Some((0, value));
                }
                ast::ModelEntry::Spec { spec, .. } => {
                    let qspec = qualify_in_units(units, 0, spec);
                    if let Some((su, sp)) = specs.get(&qspec) {
                        for se in &sp.entries {
                            if let ast::ModelEntry::Set { key, value, .. } = se
                                && key.text == "init"
                            {
                                init_expr = Some((*su, value));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    (init_expr, pinned, each)
}

/// Discovery precedes lowering. Follow alias targets and struct fields
/// in their declaration units, substituting arguments from the use site.
struct Carrier<'a> {
    unit: usize,
    params: &'a [ast::Ident],
    members: Vec<&'a TypeExpr>,
}

fn collect_carrier_traits(
    units: &[Unit<'_>],
    names: &mut TypeLabels,
    carriers: &HashMap<String, Carrier<'_>>,
    root: String,
    root_unit: usize,
    root_args: &[TypeExpr],
) -> Vec<(String, Instance)> {
    use std::rc::Rc;
    enum Visit<'a> {
        Enter(String, Vec<LabelId>),
        Member(usize, &'a TypeExpr, Rc<HashMap<String, LabelId>>),
        Leave(String),
    }

    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut active = HashSet::new();
    let empty = HashMap::new();
    let labels = root_args.iter().map(|t| names.intern(units, root_unit, t, &empty)).collect();
    let mut todo = vec![Visit::Enter(root, labels)];
    while let Some(work) = todo.pop() {
        match work {
            Visit::Leave(name) => {
                active.remove(&name);
            }
            Visit::Enter(name, args) => {
                let Some(decl) = carriers.get(&name) else { continue };
                // Visit each instance once. A cycle, including one that
                // changes arguments, remains a lowering diagnostic.
                if active.contains(&name) || !seen.insert((name.clone(), args.clone())) {
                    continue;
                }
                active.insert(name.clone());
                todo.push(Visit::Leave(name));
                let subst = Rc::new(decl.params.iter().map(|p| p.text.clone()).zip(args).collect());
                for ty in decl.members.iter().rev() {
                    todo.push(Visit::Member(decl.unit, ty, Rc::clone(&subst)));
                }
            }
            Visit::Member(unit, ty, subst) => {
                let member = |t| Visit::Member(unit, t, Rc::clone(&subst));
                match &ty.kind {
                    TypeExprKind::AnyTrait(path, args) => {
                        let base = qualify_in_units(units, unit, path);
                        let (display, instance) = names.instance(units, unit, base, args, &subst);
                        if !out.iter().any(|(d, _)| d == &display) {
                            out.push((display, instance));
                        }
                    }
                    TypeExprKind::Path(path, args) => {
                        if path.segments.len() == 1
                            && args.is_empty()
                            && subst.contains_key(&path.last().text)
                        {
                            continue;
                        }
                        todo.extend(args.iter().rev().map(member));
                        let name = qualify_in_units(units, unit, path);
                        if carriers.contains_key(&name) {
                            let ids =
                                args.iter().map(|a| names.intern(units, unit, a, &subst)).collect();
                            todo.push(Visit::Enter(name, ids));
                        }
                    }
                    TypeExprKind::Tuple(items) => todo.extend(items.iter().rev().map(member)),
                    TypeExprKind::Range { .. } => {}
                    TypeExprKind::Fn { params, ret } => {
                        todo.push(member(ret));
                        todo.extend(params.iter().rev().map(member));
                    }
                }
            }
        }
    }
    out
}

impl Lowerer<'_> {
    pub(super) fn instance_choices(
        &mut self,
        base: &str,
        args: &[TypeExpr],
        key: &str,
    ) -> (Vec<String>, Option<Instance>) {
        if self.trait_bindings.is_empty() {
            return (Vec::new(), None);
        }
        let (display, instance) = self.type_labels.instance(
            &self.units,
            self.cur,
            base.to_owned(),
            args,
            &self.label_subst,
        );
        let mut choices = self.generic_bindings.get(&instance).cloned().unwrap_or_default();
        for (spelling, choice) in &self.trait_bindings {
            if (spelling == key || spelling == &display || spelling == base)
                && !choices.contains(choice)
            {
                choices.push(choice.clone());
            }
        }
        // Only full implementation choices need a second, source-level name.
        // Include later spellings that can first occur on a cached constructor.
        let full = self.trait_bindings.iter().any(|(_, name)| name.contains('<'));
        (choices, full.then_some(instance))
    }

    pub(super) fn selection_name(
        &mut self,
        instance: &Instance,
        unit: usize,
        imp: &ast::ImplItem,
    ) -> Option<String> {
        if imp.ty_args.is_empty() {
            return None;
        }
        let subst =
            impl_substitution(&self.units, &mut self.type_labels, unit, imp, &instance.args)?;
        Some(self.type_labels.implementation_name(&self.units, unit, imp, &subst))
    }
}

/// What [`Lowerer::trait_effects`] finds.
#[derive(Default)]
pub(super) struct TraitEffects {
    /// Each operation's action, with the operation it is.
    pub ops: Vec<(ActionId, ir::OpSite)>,
    /// The IR names of the reads (`<Bag as Net>::pending`).
    pub reads: HashSet<String>,
    /// `(struct, field index, trait)` for each field that holds a trait's instance.
    pub fields: Vec<(TypeId, u32, String)>,
    /// The structs that implement one of those traits, bound or not.
    pub impls: HashSet<TypeId>,
}

/// `(K, Net, args)` for `Map<K, any Net<args>>`: a field of one instance per key.
pub(super) fn keyed_any(t: &TypeExpr) -> Option<(&TypeExpr, &ast::Path, &[TypeExpr])> {
    match &t.kind {
        TypeExprKind::Path(p, args)
            if p.segments.len() == 1 && p.segments[0].text == "Map" && args.len() == 2 =>
        {
            match &args[1].kind {
                TypeExprKind::AnyTrait(path, targs) => Some((&args[0], path, targs)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn trait_impl_key(ty_key: &str, trait_key: &str, method: &str) -> String {
    format!("<{ty_key} as {trait_key}>::{method}")
}

impl<'a> Lowerer<'a> {
    /// Registers every `trait` item across all units (generic traits go to `generic_traits`).
    pub(super) fn declare_traits(&mut self) -> R<()> {
        for unit in 0..self.units.len() {
            self.in_unit(unit, |this| {
                let file = this.unit().file;
                for item in &file.items {
                    let Item::Trait(tr) = item else { continue };
                    crate::pure::check_effect_laws(tr)?;
                    let key = this.q(&tr.name.text);
                    if this.traits.contains_key(&key)
                        || this.generic_traits.contains_key(&key)
                        || this.types.contains_key(&key)
                        || this.generic_types.contains_key(&key)
                        || this.generic_structs.contains_key(&key)
                    {
                        return err(tr.name.span, format!("{key} is declared twice"));
                    }
                    let mut seen_methods = HashSet::new();
                    for m in &tr.items {
                        if !seen_methods.insert(m.name.text.as_str()) {
                            return err(
                                m.name.span,
                                format!("trait {} declares {} twice", tr.name.text, m.name.text),
                            );
                        }
                    }
                    if !tr.type_params.is_empty() {
                        let mut seen_params = HashSet::new();
                        for p in &tr.type_params {
                            if !seen_params.insert(p.text.as_str()) {
                                return err(
                                    p.span,
                                    format!("type parameter {} is declared twice", p.text),
                                );
                            }
                        }
                        this.generic_traits.insert(key, (tr, unit));
                    } else {
                        this.traits.insert(
                            key,
                            TraitDef {
                                unit,
                                item: tr,
                                impls: Vec::new(),
                                bound: None,
                                bound_key: None,
                                methods: HashMap::new(),
                            },
                        );
                    }
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Collects all `impl Trait for Struct` items across all units and binds each trait to the
    /// concrete struct chosen by the model (pinned `type Trait = Concrete;`, expanded
    /// `[Trait=Concrete]`, sole implementation, or an abstract placeholder when checking
    /// declarations without a model).
    pub(super) fn bind_traits(&mut self) -> R<()> {
        // 1. Collect all `impl Trait for Type` blocks (and register generic trait impl templates).
        for unit in 0..self.units.len() {
            self.in_unit(unit, |this| {
                let file = this.unit().file;
                for item in &file.items {
                    let Item::Impl(imp) = item else { continue };
                    let Some(trait_path) = &imp.trait_path else { continue };
                    let trait_key = this.qualify(trait_path);
                    if this.generic_traits.contains_key(&trait_key) {
                        this.generic_trait_impls.entry(trait_key).or_default().push((unit, imp));
                        continue;
                    }
                    if !imp.type_params.is_empty() || !imp.trait_args.is_empty() {
                        return err(
                            trait_path.span,
                            format!("trait {} takes no type arguments", trait_path.text()),
                        );
                    }
                    if !this.traits.contains_key(&trait_key) {
                        return err(
                            trait_path.span,
                            format!("there's no trait {}", trait_path.text()),
                        );
                    }
                    let ty_key = this.q(&imp.ty.text);
                    let Some(TypeName::Def(ty_id)) = this.types.get(&ty_key).copied() else {
                        return err(imp.ty.span, format!("there's no struct {}", imp.ty.text));
                    };
                    if !matches!(this.program.def(ty_id).kind, TypeDefKind::Struct(_)) {
                        return err(
                            imp.ty.span,
                            format!("only structs can implement a trait, not {}", imp.ty.text),
                        );
                    }
                    let def = this.traits.get_mut(&trait_key).expect("trait exists");
                    if def.impls.iter().any(|existing| existing.ty_id == ty_id) {
                        return err(
                            imp.span,
                            format!("{} already implements {}", imp.ty.text, trait_path.text()),
                        );
                    }
                    def.impls.push(TraitImpl {
                        unit,
                        ty_key,
                        selection_name: None,
                        ty_id,
                        item: imp,
                    });
                }
                Ok(())
            })?;
        }

        // 2. Validate model `type Trait = Target;` pins.
        let entries = self.model.as_ref().map(|m| m.entries.clone()).unwrap_or_default();
        let mut pins: HashMap<String, (&'a TypeExpr, Span)> = HashMap::new();
        for entry in entries {
            if let ast::ModelEntry::Type { ty, ty_args, target, span } = entry {
                if matches!(target.kind, TypeExprKind::AnyTrait(..)) {
                    continue; // `type T = any T;`: the model name binds it (`m[T=Impl]`).
                }
                let key = self.in_unit(0, |this| Ok(this.qualify(ty)))?;
                if self.generic_traits.contains_key(&key) {
                    // Validated and applied when each generic trait instance is instantiated.
                    continue;
                }
                if !ty_args.is_empty() || !self.traits.contains_key(&key) {
                    return err(
                        ty.span,
                        format!(
                            "{} isn't a trait (to give an abstract type atoms, write `type {} = {{..}};`)",
                            ty.text(),
                            ty.text()
                        ),
                    );
                }
                pins.insert(key, (target, *span));
            }
        }

        // 3. Validate `[Trait=Impl]` model-name bindings.
        let mut name_bindings = HashMap::new();
        for (tr_name, choice) in &self.trait_bindings {
            let base = tr_name.split_once('<').map(|(b, _)| b).unwrap_or(tr_name.as_str());
            if self.traits.contains_key(tr_name) {
                name_bindings.insert(tr_name.clone(), choice.clone());
            } else if !self.generic_traits.contains_key(base) {
                return err(Span::default(), format!("there's no trait {tr_name}"));
            }
        }

        if let Some(model) = &self.model
            && self.trait_bindings.iter().any(|(k, _)| k.contains('<'))
        {
            let inventory = discover(&self.units, &mut self.type_labels, Some(&model.name.text));
            let mut spellings =
                inventory.models.into_iter().flat_map(|m| m.used).collect::<HashMap<_, _>>();
            // A pin can name the same instance with yet another alias.
            for entry in &model.entries {
                if let ast::ModelEntry::Type { ty, ty_args, .. } = entry
                    && !ty_args.is_empty()
                {
                    let base = qualify_in_units(&self.units, 0, ty);
                    let (display, key) =
                        self.type_labels.instance(&self.units, 0, base, ty_args, &HashMap::new());
                    spellings.insert(display, key);
                }
            }
            // Keep repeated keys too. A short and a full implementation name
            // can agree, so compare concrete IDs when matching the impls.
            for (display, choice) in &self.trait_bindings {
                if let Some(instance) = spellings.get(display) {
                    let choices = self.generic_bindings.entry(instance.clone()).or_default();
                    if !choices.contains(choice) {
                        choices.push(choice.to_owned());
                    }
                }
            }
        }

        // 4. Bind each trait to its selected concrete struct (if resolvable).
        let trait_keys: Vec<String> = self.traits.keys().cloned().collect();
        for key in trait_keys {
            if let Some((target, span)) = pins.get(&key).copied() {
                let target_ty = self.in_unit(0, |this| this.ty(target))?;
                let Type::Def(ty_id) = *self.program.ty(target_ty) else {
                    return err(
                        span,
                        format!("{} must be a struct implementing {key}", self.show(target_ty)),
                    );
                };
                let def = self.traits.get_mut(&key).expect("trait");
                let Some(found) = def.impls.iter().find(|i| i.ty_id == ty_id) else {
                    return err(
                        span,
                        format!("{} does not implement trait {key}", self.program.def(ty_id).name),
                    );
                };
                def.bound = Some(ty_id);
                def.bound_key = Some(found.ty_key.clone());
            } else if let Some(impl_name) = name_bindings.get(&key) {
                let def = self.traits.get_mut(&key).expect("trait");
                let Some(found) = def.impls.iter().find(|i| i.ty_key == *impl_name) else {
                    let avail: Vec<&str> = def.impls.iter().map(|i| i.ty_key.as_str()).collect();
                    return err(
                        Span::default(),
                        format!(
                            "{impl_name} does not implement trait {key}; implementations are {}",
                            avail.join(", ")
                        ),
                    );
                };
                def.bound = Some(found.ty_id);
                def.bound_key = Some(found.ty_key.clone());
            } else {
                let active: Vec<TraitImpl<'a>> = self.traits[&key]
                    .impls
                    .iter()
                    .filter(|i| self.units[i.unit].active_impls.allows(&i.item.ty.text))
                    .cloned()
                    .collect();
                if active.len() == 1 {
                    let only = active[0].clone();
                    let def = self.traits.get_mut(&key).expect("trait");
                    def.bound = Some(only.ty_id);
                    def.bound_key = Some(only.ty_key);
                } else if self.allow_abstract && active.is_empty() {
                    // Authoring without a model: synthesize an abstract placeholder so trait
                    // callers typecheck cleanly even before any `impl` is written.
                    let span = self.traits[&key].item.span;
                    let id = TypeId(self.program.types.len() as u32);
                    self.program.types.push(ir::TypeDef {
                        name: format!("any {key}"),
                        kind: TypeDefKind::Abstract,
                        span: self.sp(span),
                    });
                    let def = self.traits.get_mut(&key).expect("trait");
                    def.bound = Some(id);
                } else if self.allow_abstract && self.model.is_none() && !active.is_empty() {
                    // Declarations only, with no model: any implementation types the callers.
                    // A model binds one itself (pinned, named, or the only one), never the
                    // first of several.
                    let first = active[0].clone();
                    let def = self.traits.get_mut(&key).expect("trait");
                    def.bound = Some(first.ty_id);
                    def.bound_key = Some(first.ty_key);
                }
            }
        }
        Ok(())
    }

    /// Resolves `any Trait` or `any Trait<..>` in type position to the concrete bound struct's `Ty`.
    pub(super) fn resolve_any_trait(
        &mut self,
        path: &ast::Path,
        args: &[TypeExpr],
        span: Span,
    ) -> R<Ty> {
        let key = self.qualify(path);
        if !args.is_empty() || self.generic_traits.contains_key(&key) {
            let (_, ty) = self.instantiate_generic_trait(path, args, span)?;
            return Ok(ty);
        }
        let Some(def) = self.traits.get(&key) else {
            return err(path.span, format!("there's no trait {}", path.text()));
        };
        if let Some(id) = def.bound {
            return Ok(self.intern(Type::Def(id)));
        }
        let active: Vec<&TraitImpl<'a>> = def
            .impls
            .iter()
            .filter(|i| self.units[i.unit].active_impls.allows(&i.item.ty.text))
            .collect();
        if active.is_empty() {
            return err(span, format!("trait {} has no implementations in scope", path.text()));
        }
        let choices: Vec<String> = active.iter().map(|i| format!("{key}={}", i.ty_key)).collect();
        let model_name = self.model.as_ref().map(|m| m.name.text.as_str()).unwrap_or("model");
        err(
            span,
            format!(
                "trait {} has multiple implementations and a model binds one: pin it with `type {key} = ..;`, choose one with `--model {model_name}[{}]`, or check each with `type {key} = any {key};`",
                path.text(),
                choices.join("` / `")
            ),
        )
    }

    /// Only tuples have component-wise opacity. A container or function
    /// around Self would otherwise erase the interface on extraction.
    pub(super) fn check_trait_result(ret: &TypeExpr) -> R<()> {
        let mut stack = vec![(ret, false)];
        while let Some((ty, nested)) = stack.pop() {
            match &ty.kind {
                TypeExprKind::Path(path, _)
                    if nested && path.segments.len() == 1 && path.last().text == "Self" =>
                {
                    return err(
                        ty.span,
                        "opaque `Self` in a trait result must occur directly or in a tuple",
                    );
                }
                TypeExprKind::Tuple(items) => stack.extend(items.iter().map(|t| (t, nested))),
                TypeExprKind::Path(_, args) | TypeExprKind::AnyTrait(_, args) => {
                    stack.extend(args.iter().map(|t| (t, true)));
                }
                TypeExprKind::Fn { params, ret } => {
                    stack.push((ret, true));
                    stack.extend(params.iter().map(|t| (t, true)));
                }
                TypeExprKind::Range { .. } => {}
            }
        }
        Ok(())
    }

    /// Computes the abstract `Opaque` shape of a `TypeExpr`, treating `Self` as `self_opaque`.
    pub(super) fn type_expr_opaque(&mut self, t: &TypeExpr, self_opaque: Option<&str>) -> Opaque {
        match &t.kind {
            TypeExprKind::AnyTrait(path, args) => {
                if args.is_empty() {
                    Opaque::Trait(self.qualify(path))
                } else if let Ok((inst_key, _)) = self.instantiate_generic_trait(path, args, t.span)
                {
                    Opaque::Trait(inst_key)
                } else {
                    Opaque::Trait(self.qualify(path))
                }
            }
            TypeExprKind::Path(path, args)
                if path.segments.len() == 1 && args.is_empty() && path.last().text == "Self" =>
            {
                match self_opaque {
                    Some(tr) => Opaque::Trait(tr.to_owned()),
                    None => Opaque::None,
                }
            }
            TypeExprKind::Path(path, args) if self.alias_path(path, args) => {
                let key = self.qualify(path);
                if args.is_empty() {
                    self.alias_tys.get(&key).map_or(Opaque::None, |(_, shape)| shape.clone())
                } else {
                    self.generic_type_instance(&key, args, t.span)
                        .map_or(Opaque::Ambiguous, |(_, shape)| shape)
                }
            }
            TypeExprKind::Tuple(items) => {
                let parts: Vec<Opaque> =
                    items.iter().map(|i| self.type_expr_opaque(i, self_opaque)).collect();
                if parts.iter().any(Opaque::is_opaque) {
                    Opaque::Tuple(parts)
                } else {
                    Opaque::None
                }
            }
            _ => Opaque::None,
        }
    }

    fn alias_path(&self, path: &ast::Path, args: &[TypeExpr]) -> bool {
        if args.is_empty() {
            !(path.segments.len() == 1 && self.ty_subst.contains_key(&path.last().text))
                && matches!(
                    self.types.get(&self.qualify(path)),
                    Some(crate::lower::TypeName::Alias(..))
                )
        } else {
            self.generic_types
                .get(&self.qualify(path))
                .is_some_and(|(item, _)| matches!(item.def, ast::TypeDef::Alias(_)))
        }
    }

    /// Only direct and tuple components contribute opacity to an alias.
    /// Follow declaration bodies without instantiating each nested argument
    /// again. Type arguments have their own container checks at the use site.
    fn alias_has_opaque_component(&self, path: &ast::Path) -> bool {
        let mut names = vec![self.qualify(path)];
        let mut seen = HashSet::new();
        while let Some(name) = names.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let (unit, target, params) = match self.types.get(&name) {
                Some(crate::lower::TypeName::Alias(target, unit)) => (*unit, *target, &[][..]),
                _ => {
                    let Some(&(item, unit)) = self.generic_types.get(&name) else { continue };
                    let ast::TypeDef::Alias(target) = &item.def else { continue };
                    (unit, target, item.type_params.as_slice())
                }
            };
            let mut todo = vec![target];
            while let Some(ty) = todo.pop() {
                match &ty.kind {
                    TypeExprKind::AnyTrait(..) => return true,
                    TypeExprKind::Tuple(parts) => todo.extend(parts),
                    TypeExprKind::Path(p, args) => {
                        // Only a bare name can substitute a type parameter.
                        if !args.is_empty()
                            || p.segments.len() != 1
                            || !params.iter().any(|t| t.text == p.last().text)
                        {
                            names.push(qualify_in_units(&self.units, unit, p));
                        }
                    }
                    TypeExprKind::Range { .. } | TypeExprKind::Fn { .. } => {}
                }
            }
        }
        false
    }

    /// Registers field `idx` of struct `id` when it holds a trait's instance: `any Net` (one
    /// instance, opaque to Leo's checks), or `Map<K, any Net>` (one instance per key, F0014
    /// §1, which only the typed checks of `effects::typed` see). Any other type may not hold
    /// an `any Trait`.
    pub(super) fn carrier_field(&mut self, id: TypeId, idx: u32, decl: &ast::FieldDecl) -> R<()> {
        match self.type_expr_opaque(&decl.ty, None) {
            Opaque::Trait(key) => {
                self.field_opaque.insert((id, idx), key.clone());
                self.carrier_fields.entry(id).or_default().push((idx, decl.name.text.clone(), key));
                Ok(())
            }
            _ => match keyed_any(&decl.ty) {
                Some((key_ty, path, targs)) => {
                    self.forbid_any_trait_nested(key_ty, "`Map`")?;
                    let key = self.trait_instance_key(path, targs, decl.ty.span)?;
                    self.keyed_fields.push((id, idx, key));
                    Ok(())
                }
                None => self.forbid_any_trait_nested(&decl.ty, "a composite type"),
            },
        }
    }

    /// `Net` for `any Net`, `Net<Node>` for `any Net<Node>` (instantiating it).
    fn trait_instance_key(&mut self, path: &ast::Path, args: &[TypeExpr], span: Span) -> R<String> {
        if args.is_empty() {
            Ok(self.qualify(path))
        } else {
            self.instantiate_generic_trait(path, args, span).map(|(key, _)| key)
        }
    }

    /// Rejects `any Trait` inside containers (`Set`, `Map`, `Seq`, `Option`) or variant payloads
    /// where linear/opaque values could be duplicated or inspected.
    pub(super) fn forbid_any_trait_nested(&self, t: &TypeExpr, where_ctx: &str) -> R<()> {
        if self.traits.is_empty() && self.generic_traits.is_empty() {
            return Ok(());
        }
        let mut stack = vec![t];
        while let Some(cur) = stack.pop() {
            match &cur.kind {
                TypeExprKind::AnyTrait(path, _) => {
                    return err(
                        cur.span,
                        format!(
                            "`any {}` cannot appear inside {where_ctx}; store it directly in a struct field",
                            path.text()
                        ),
                    );
                }
                TypeExprKind::Path(path, args) if self.alias_path(path, args) => {
                    if self.alias_has_opaque_component(path) {
                        return err(
                            cur.span,
                            format!(
                                "opaque interface alias `{}` cannot appear inside {where_ctx}",
                                path.text()
                            ),
                        );
                    }
                }
                TypeExprKind::Path(_, args) | TypeExprKind::Tuple(args) => {
                    stack.extend(args.iter());
                }
                TypeExprKind::Range { .. } => {}
                TypeExprKind::Fn { params, ret } => {
                    stack.extend(params.iter());
                    stack.push(ret);
                }
            }
        }
        Ok(())
    }

    /// Declares trait method signatures and verifies every `impl Trait for Struct` conforms to
    /// its trait (even non-selected impls, so broken impls are always caught).
    pub(super) fn check_trait_impls(&mut self) -> R<()> {
        let trait_keys: Vec<String> = self.traits.keys().cloned().collect();
        for trait_key in trait_keys {
            let (trait_unit, trait_item, impls, bound_id, bound_key) = {
                let def = &self.traits[&trait_key];
                if !def.item.type_params.is_empty() {
                    // Generic trait instances are checked and populated during instantiation.
                    continue;
                }
                (def.unit, def.item, def.impls.clone(), def.bound, def.bound_key.clone())
            };

            // Both trait paths must validate the same declared interfaces, including
            // implementations other than the selected one.
            for imp in &impls {
                self.check_single_trait_impl(
                    &trait_key,
                    trait_unit,
                    trait_item,
                    &HashMap::new(),
                    imp,
                )?;
            }

            // Populate `methods` table for the bound implementation (used for dispatch & opacity).
            if let Some(bound_id) = bound_id {
                let bound_ty = self.intern(Type::Def(bound_id));
                let mut methods = HashMap::new();
                self.in_unit(trait_unit, |this| {
                    let prev_self = this.self_ty.replace(bound_ty);
                    let res = (|| {
                        for m in &trait_item.items {
                            let mut params = Vec::new();
                            if m.self_param.is_some() {
                                params.push(bound_ty);
                            }
                            for p in &m.params {
                                params.push(this.ty(&p.ty)?);
                            }
                            let ret = this.ty(&m.ret)?;
                            let ret_opaque = this.type_expr_opaque(&m.ret, Some(&trait_key));
                            let impl_key = bound_key
                                .as_deref()
                                .map(|bk| trait_impl_key(bk, &trait_key, &m.name.text))
                                .unwrap_or_default();
                            methods.insert(
                                m.name.text.clone(),
                                TraitMethodSig {
                                    is_spec: m.is_spec,
                                    kind: m.kind,
                                    self_mode: m.self_param.map(|s| s.mode),
                                    params,
                                    ret,
                                    ret_opaque,
                                    impl_key,
                                },
                            );
                        }
                        Ok(())
                    })();
                    this.self_ty = prev_self;
                    res
                })?;
                self.traits.get_mut(&trait_key).expect("trait").methods = methods;
            }
        }
        Ok(())
    }

    /// Resolves `ConcreteStruct::method` or `concrete_val.method(...)` against trait
    /// implementations of `ty_key` when no inherent method exists.
    pub(super) fn concrete_trait_callable(
        &self,
        ty_key: &str,
        method: &str,
        span: Span,
    ) -> R<Option<Callable<'a>>> {
        let mut found: Vec<(&str, Callable<'a>)> = Vec::new();
        for (trait_key, def) in &self.traits {
            if !def.impls.iter().any(|imp| imp.ty_key == ty_key) {
                continue;
            }
            let key = trait_impl_key(ty_key, trait_key, method);
            if let Some(c) = self.callables.get(&key) {
                found.push((trait_key.as_str(), c.clone()));
            }
        }
        match found.len() {
            0 => Ok(None),
            1 => Ok(Some(found.into_iter().next().expect("one").1)),
            _ => {
                let names: Vec<&str> = found.into_iter().map(|(t, _)| t).collect();
                err(
                    span,
                    format!(
                        "`{ty_key}::{method}` is implemented by multiple traits ({})",
                        names.join(", ")
                    ),
                )
            }
        }
    }

    pub(super) fn signature_opacity(&mut self, params: &[ast::Param], ret: &TypeExpr) -> FnOpacity {
        FnOpacity {
            params: params.iter().map(|p| self.type_expr_opaque(&p.ty, None)).collect(),
            ret: self.type_expr_opaque(ret, None),
        }
    }

    pub(super) fn record_signature(&mut self, callable: &Callable<'_>, f: &ast::FnItem) {
        let shape = self.signature_opacity(&f.params, &f.ret);
        if !shape.has_interface() {
            return;
        }
        match callable {
            Callable::Fn { id, .. } => {
                self.fn_shapes.insert(*id, shape);
            }
            Callable::Action { id, .. } => {
                self.action_shapes.insert(*id, shape);
            }
            Callable::Formula { .. } => {}
        }
    }

    pub(super) fn check_provenance(&self, b: &Body, value: &ir::Expr, at: &str) -> R<()> {
        self.check_binding(b, value, &Opaque::None, at)
    }

    pub(super) fn check_binding(
        &self,
        b: &Body,
        value: &ir::Expr,
        expected: &Opaque,
        at: &str,
    ) -> R<()> {
        let got = self.expr_opaque(b, value);
        self.check_shape(&got, expected, value.span.into_syntax(), at)
    }

    pub(super) fn check_shape(
        &self,
        got: &Opaque,
        expected: &Opaque,
        span: Span,
        at: &str,
    ) -> R<()> {
        if got != expected && (got.needs_interface(self) || expected.needs_interface(self)) {
            return err(span, format!("{at} does not match the declared opaque interface"));
        }
        Ok(())
    }

    pub(super) fn fn_result_opaque(&self, id: FnId) -> Opaque {
        self.dispatcher_results
            .get(&id)
            .map(|dispatcher| &dispatcher.result)
            .or_else(|| self.fn_ret_opaque.get(&id))
            .or_else(|| self.fn_shapes.get(&id).map(|s| &s.ret))
            .cloned()
            .unwrap_or(Opaque::None)
    }

    pub(super) fn action_result_opaque(&self, id: ActionId) -> Opaque {
        self.action_shapes.get(&id).map_or(Opaque::None, |s| s.ret.clone())
    }

    pub(super) fn check_concrete_args(&self, params: &[Opaque], span: Span) -> R<()> {
        for expected in params {
            self.check_shape(&Opaque::None, expected, span, "callback argument")?;
        }
        Ok(())
    }

    pub(super) fn check_action_return(&self, b: &Body, value: &ir::Expr) -> R<()> {
        self.check_binding(b, value, &b.action_return, "action return value")
    }

    pub(super) fn check_return(&self, b: &Body, id: FnId, value: &ir::Expr) -> R<()> {
        let expected = self.fn_shapes.get(&id).map_or(&Opaque::None, |s| &s.ret);
        self.check_binding(b, value, expected, "return value")
    }

    /// Computes the `Opaque` shape of a lowered expression in `b`.
    pub(super) fn expr_opaque(&self, b: &Body, e: &ir::Expr) -> Opaque {
        if self.field_opaque.is_empty()
            && self.const_shapes.is_empty()
            && b.local_opaque.is_empty()
            && b.selected_results.is_empty()
            && self.fn_ret_opaque.is_empty()
            && self.dispatcher_results.is_empty()
            && self.fn_shapes.is_empty()
        {
            return Opaque::None;
        }
        crate::grow_stack(|| match &e.kind {
            ir::ExprKind::Const(id) => self.const_shapes.get(id).cloned().unwrap_or(Opaque::None),
            ir::ExprKind::Local(id) => b.local_opaque.get(id).cloned().unwrap_or(Opaque::None),
            ir::ExprKind::Field(base, field_idx) => {
                if let Type::Def(struct_id) = *self.program.ty(base.ty)
                    && let Some(tr) = self.field_opaque.get(&(struct_id, *field_idx))
                {
                    return Opaque::Trait(tr.clone());
                }
                Opaque::None
            }
            ir::ExprKind::Component(base, idx) => match self.expr_opaque(b, base) {
                Opaque::Tuple(mut items) if (*idx as usize) < items.len() => {
                    items.swap_remove(*idx as usize)
                }
                _ => Opaque::None,
            },
            ir::ExprKind::Tuple(items) => {
                let parts: Vec<Opaque> = items.iter().map(|i| self.expr_opaque(b, i)).collect();
                if parts.iter().any(Opaque::is_opaque) {
                    Opaque::Tuple(parts)
                } else {
                    Opaque::None
                }
            }
            ir::ExprKind::Call(fn_id, _) => self.fn_result_opaque(*fn_id),
            ir::ExprKind::Let { local, body, .. } => {
                b.selected_results.get(local).cloned().unwrap_or_else(|| self.expr_opaque(b, body))
            }
            ir::ExprKind::If { then, otherwise, .. } => {
                self.expr_opaque(b, then).join(self.expr_opaque(b, otherwise))
            }
            ir::ExprKind::Match { arms, .. } => arms
                .iter()
                .map(|(_, arm)| self.expr_opaque(b, arm))
                .reduce(Opaque::join)
                .unwrap_or(Opaque::None),
            _ => Opaque::None,
        })
    }

    /// Propagates `spec fn` usage across the function call graph (including defunctionalized
    /// closure and fn-ref arms) and rejects any `action` that calls or constructs one.
    pub(super) fn check_spec_fn_isolation(&self, deps: &Dependencies) -> R<()> {
        if self.spec_fns.is_empty() {
            return Ok(());
        }
        let reaches_spec =
            deps.propagate(self.spec_fns.iter().map(|&id| (Dependency::Function(id), ())));
        for action in &self.program.actions {
            let mut violation: Option<(ir::Span, String)> = None;
            action.body.visit(
                &mut |e| {
                    if violation.is_some() {
                        return;
                    }
                    let Some(target) = Dependency::reference(e) else { return };
                    if !reaches_spec.contains_key(&target) {
                        return;
                    }
                    let message = match target {
                        Dependency::Function(id) => format!(
                            "`{}` uses a `spec fn` and cannot be called in action `{}`",
                            self.program.fns[id.index()].name, action.name
                        ),
                        Dependency::Constant(id) => format!(
                            "`{}` uses a `spec fn` and cannot be used in action `{}`",
                            self.program.consts[id.index()].name, action.name
                        ),
                        Dependency::Arm(..) => format!(
                            "a closure or function value that calls a `spec fn` cannot be used in action `{}`",
                            action.name
                        ),
                        Dependency::Action(_) | Dependency::Domain(_) => return,
                    };
                    violation = Some((e.span, message));
                },
                &mut |_| {},
            );
            if let Some((span, msg)) = violation {
                let file = &self.program.files[span.file as usize];
                return Err(Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg).in_file(file));
            }
        }
        for &(id, ty, span) in &deps.action_domains {
            if reaches_spec.contains_key(&Dependency::Domain(ty)) {
                let action = &self.program.actions[id.index()];
                let msg =
                    format!("a type domain in action `{}` depends on a `spec fn`", action.name);
                return Err(Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg)
                    .in_file(&self.program.files[span.file as usize]));
            }
        }
        Ok(())
    }

    pub(super) fn record_constructor(&mut self, owner: Dependency, body: &Body) {
        if let Some(span) = body.trait_ctor_span {
            self.trait_ctors.push((owner, span));
        }
    }

    /// Rejects any selected trait constructor reachable from a model's next action.
    pub(super) fn check_trait_ctors_init_only(&self, next: ActionId, deps: &Dependencies) -> R<()> {
        let sources = self.trait_ctors.iter().map(|&(owner, span)| (owner, (owner, span)));
        let affected = deps.propagate(sources);
        let violation = affected.get(&Dependency::Action(next)).or_else(|| {
            if !affected.keys().any(|key| matches!(key, Dependency::Arm(..)))
                || !self.program.actions[next.index()]
                    .locals
                    .first()
                    .is_some_and(|state| self.ty_contains_fn(state.ty))
            {
                return None;
            }
            let called = self.stored_calls();
            called
                .iter()
                .filter_map(|key| affected.get(key))
                .min_by_key(|(_, span)| (span.file, span.lo))
        });
        let Some(&(origin, span)) = violation else {
            return Ok(());
        };
        let name = match origin {
            Dependency::Action(id) => &self.program.actions[id.index()].name,
            Dependency::Function(id) => &self.program.fns[id.index()].name,
            Dependency::Constant(id) => &self.program.consts[id.index()].name,
            Dependency::Arm(..) => "closure",
            Dependency::Domain(_) => "type domain",
        };
        let file = &self.program.files[span.file as usize];
        Err(Diagnostic::new(
            Span { lo: span.lo, hi: span.hi },
            format!(
                "trait constructor called in `{name}` is only allowed during `init`, not `next`"
            ),
        )
        .in_file(file))
    }

    /// Checks linear use-once and must-use discipline on `any Trait` values inside an action body,
    /// and records every direct consuming opaque trait call for inter-procedural commit-rule checking.
    pub(super) fn check_action_linearity(
        &mut self,
        action_id: ActionId,
        action_name: &str,
        self_mode: Option<SelfMode>,
        body: &Body,
        step: &Step,
    ) -> R<()> {
        if self.field_opaque.is_empty() && body.local_opaque.is_empty() {
            return Ok(());
        }
        let mut state = LinState::default();
        // Register linear handles carried by parameters.
        let param_count = body.param_count;
        for i in 0..param_count {
            let id = LocalId(i as u32);
            let is_borrowed = i == 0 && self_mode == Some(SelfMode::Borrow);
            self.register_local_linearity(id, body, is_borrowed, &mut state);
        }
        self.check_step_lin(action_id, action_name, body, step, &mut state)
    }

    /// Both a generic declaration and each monomorphization keep the original keyword.
    pub(super) fn is_effect(&self, key: &str) -> bool {
        self.traits
            .get(key)
            .map(|d| d.item)
            .or_else(|| self.generic_traits.get(key).map(|(t, _)| *t))
            .is_some_and(|item| item.keyword == ast::TraitKeyword::Effect)
    }

    /// Only explicit effects contribute field tags, handler types, reads and operations.
    /// Keep the original carrier tables intact for upstream opacity, linearity and commit.
    pub(super) fn trait_effects(&self, resolved: &crate::effects::Resolved<'_>) -> R<TraitEffects> {
        let mut out = TraitEffects::default();
        for (st, fields) in &self.carrier_fields {
            for (idx, _, tr) in fields {
                out.fields.push((*st, *idx, tr.clone()));
            }
        }
        for (st, idx, tr) in &self.keyed_fields {
            out.fields.push((*st, *idx, tr.clone()));
        }
        out.fields.retain(|(_, _, key)| self.is_effect(key));
        out.fields.sort();
        let used: HashSet<&str> = out.fields.iter().map(|(_, _, tr)| tr.as_str()).collect();
        let mut keys: Vec<&String> =
            self.traits.keys().filter(|k| used.contains(k.as_str())).collect();
        keys.sort();
        for key in keys {
            let def = &self.traits[key];
            out.impls.extend(def.impls.iter().map(|i| i.ty_id));
            let mut methods: Vec<(&String, &TraitMethodSig)> = def.methods.iter().collect();
            methods.sort_by_key(|(name, _)| name.as_str());
            for (name, sig) in methods {
                match self.callables.get(&sig.impl_key) {
                    Some(Callable::Action { id, .. }) => {
                        if sig.self_mode == Some(SelfMode::Borrow) {
                            out.reads.insert(self.program.actions[id.index()].name.clone());
                        } else {
                            let site = ir::OpSite {
                                interface: key.clone(),
                                op: name.clone(),
                                res: None,
                                ctor: sig.self_mode.is_none(),
                                inlined: false,
                            };
                            out.ops.push((*id, site));
                        }
                    }
                    Some(Callable::Fn { id, .. }) => {
                        out.reads.insert(self.program.fns[id.index()].name.clone());
                    }
                    _ => {}
                }
            }
        }
        // Add local lifted effects to the same inventory as generic/imported ones.
        for (name, site) in &resolved.ops {
            if let Some(Callable::Action { id, .. }) = self.callables.get(name) {
                out.ops.push((*id, site.clone()));
            }
        }
        for (st, field, iface) in &resolved.fields {
            for (id, def) in self.program.types.iter().enumerate() {
                if let TypeDefKind::Struct(fs) = &def.kind
                    && def.name == *st
                    && let Some(i) = fs.iter().position(|f| f.name == *field)
                {
                    out.fields.push((TypeId(id as u32), i as u32, iface.clone()));
                }
            }
        }
        Ok(out)
    }

    /// Enforces the inter-procedural commit rule across all lowered actions: once a path executes
    /// a `self`-consuming opaque trait action (directly or via a helper action), no subsequent
    /// step on that path may fail (`require`, `require let`, `one_of(set)`, empty `any {}`, or
    /// calling any helper/trait action that can itself fail).
    pub(super) fn check_commit_rules(&self) -> R<()> {
        if self.opaque_effect_binds.is_empty() {
            return Ok(());
        }
        let n = self.program.actions.len();

        // 1. Fixed-point: which actions perform a consuming opaque trait effect?
        let mut performs_effect = vec![false; n];
        for &(caller, _) in &self.opaque_effect_binds {
            performs_effect[caller.index()] = true;
        }
        loop {
            let mut changed = false;
            for i in 0..n {
                if performs_effect[i] {
                    continue;
                }
                let mut found = false;
                self.program.actions[i].body.visit(&mut |_| {}, &mut |callee| {
                    if performs_effect[callee.index()] {
                        found = true;
                    }
                });
                if found {
                    performs_effect[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // 2. Fixed-point: which actions can yield zero successors (stop/block)?
        let mut can_stop = vec![false; n];
        for (i, action) in self.program.actions.iter().enumerate() {
            if step_directly_can_stop(&action.body) {
                can_stop[i] = true;
            }
        }
        loop {
            let mut changed = false;
            for i in 0..n {
                if can_stop[i] {
                    continue;
                }
                let mut found = false;
                self.program.actions[i].body.visit(&mut |_| {}, &mut |callee| {
                    if can_stop[callee.index()] {
                        found = true;
                    }
                });
                if found {
                    can_stop[i] = true;
                    changed = true;
                }
            }
            // If any active impl of a trait method can stop, treat every impl of that method as
            // potentially stopping so callers cannot rely on one impl being total.
            for (tr_key, def) in &self.traits {
                for m in &def.item.items {
                    if m.kind != FnKind::Action {
                        continue;
                    }
                    let mut ids = Vec::new();
                    let mut any_stops = false;
                    for imp in &def.impls {
                        if !self.units[imp.unit].active_impls.allows(&imp.item.ty.text) {
                            continue;
                        }
                        let key = trait_impl_key(&imp.ty_key, tr_key, &m.name.text);
                        if let Some(Callable::Action { id, .. }) = self.callables.get(&key) {
                            ids.push(*id);
                            if can_stop[id.index()] {
                                any_stops = true;
                            }
                        }
                    }
                    if any_stops {
                        for id in ids {
                            if !can_stop[id.index()] {
                                can_stop[id.index()] = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // 3. Walk every action body and reject any potentially-failing step after commit.
        for (i, action) in self.program.actions.iter().enumerate() {
            let caller = ActionId(i as u32);
            self.check_commit_step(caller, &action.body, None, &performs_effect, &can_stop)?;
        }
        Ok(())
    }

    fn check_commit_step(
        &self,
        caller: ActionId,
        step: &Step,
        committed: Option<(&str, ir::Span)>,
        performs_effect: &[bool],
        can_stop: &[bool],
    ) -> R<()> {
        let fail_at = |span: ir::Span, msg: String| {
            let file = &self.program.files[span.file as usize];
            Err(Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg).in_file(file))
        };
        match step {
            Step::Yield(_) => Ok(()),
            Step::Stop => {
                if let Some((op, span)) = committed {
                    return fail_at(
                        span,
                        format!(
                            "cannot guard with `require` after consuming trait action `{op}`; handle its result explicitly with `match` or `if`"
                        ),
                    );
                }
                Ok(())
            }
            Step::Let { then, .. } => {
                self.check_commit_step(caller, then, committed, performs_effect, can_stop)
            }
            Step::OneOf { domain, then, .. } => {
                if let ir::Domain::Set(set_expr) = domain
                    && !nonempty_literal(set_expr)
                    && let Some((op, _)) = committed
                {
                    return fail_at(
                        set_expr.span,
                        format!(
                            "cannot choose from a set (`one_of`) after consuming trait action `{op}`: an empty set would discard the effect"
                        ),
                    );
                }
                self.check_commit_step(caller, then, committed, performs_effect, can_stop)
            }
            Step::Random { domain, .. } => {
                if let ir::Domain::Set(set_expr) = domain
                    && !nonempty_literal(set_expr)
                    && let Some((op, _)) = committed
                {
                    return fail_at(
                        set_expr.span,
                        format!(
                            "cannot choose from a set (`random`) after consuming trait action `{op}`: an empty set would discard the effect"
                        ),
                    );
                }
                Ok(())
            }
            Step::Any(branches) => {
                if branches.is_empty()
                    && let Some((op, span)) = committed
                {
                    return fail_at(
                        span,
                        format!(
                            "cannot use an empty `any` after consuming trait action `{op}`: it would discard the effect"
                        ),
                    );
                }
                for branch in branches {
                    self.check_commit_step(caller, branch, committed, performs_effect, can_stop)?;
                }
                Ok(())
            }
            Step::If { then, otherwise, .. } => {
                self.check_commit_step(caller, then, committed, performs_effect, can_stop)?;
                self.check_commit_step(caller, otherwise, committed, performs_effect, can_stop)
            }
            Step::Match { arms, .. } => {
                for (_, arm) in arms {
                    self.check_commit_step(caller, arm, committed, performs_effect, can_stop)?;
                }
                Ok(())
            }
            Step::Bind { action, args, then, .. } => {
                let callee_name = self.program.actions[action.index()].name.as_str();
                let call_span = args
                    .first()
                    .map(|a| a.span)
                    .unwrap_or(self.program.actions[caller.index()].span);
                if let Some((op, _)) = committed
                    && can_stop[action.index()]
                {
                    return fail_at(
                        call_span,
                        format!(
                            "cannot call `{callee_name}` after consuming trait action `{op}`: `{callee_name}` may fail (`require` or `one_of`) and discard the effect"
                        ),
                    );
                }
                let next_committed = if committed.is_some() {
                    committed
                } else if self.opaque_effect_binds.contains(&(caller, *action))
                    || performs_effect[action.index()]
                {
                    Some((callee_name, call_span))
                } else {
                    None
                };
                self.check_commit_step(caller, then, next_committed, performs_effect, can_stop)
            }
        }
    }

    fn register_local_linearity(
        &self,
        id: LocalId,
        body: &Body,
        borrowed: bool,
        state: &mut LinState,
    ) {
        let local = &body.locals[id.index()];
        let name = local.name.clone();
        let span = local.span;
        if let Some(op) = body.local_opaque.get(&id) {
            match op {
                Opaque::Trait(_) | Opaque::Ambiguous => {
                    if borrowed {
                        state.borrowed.insert(LinKey::Local(id), (name, span));
                    } else {
                        state.live.insert(LinKey::Local(id), (name, span));
                    }
                    return;
                }
                Opaque::Tuple(items) => {
                    for (idx, item) in items.iter().enumerate() {
                        if item.is_opaque() {
                            let label = format!("{name}.{idx}");
                            if borrowed {
                                state.borrowed.insert(LinKey::Comp(id, idx as u32), (label, span));
                            } else {
                                state.live.insert(LinKey::Comp(id, idx as u32), (label, span));
                            }
                        }
                    }
                    return;
                }
                Opaque::None => {}
            }
        }
        if let Type::Def(struct_id) = *self.program.ty(local.ty)
            && let Some(fields) = self.carrier_fields.get(&struct_id)
        {
            for (fidx, fname, _) in fields {
                let label = format!("{name}.{fname}");
                if borrowed {
                    state.borrowed.insert(LinKey::Field(id, *fidx), (label, span));
                } else {
                    state.live.insert(LinKey::Field(id, *fidx), (label, span));
                }
            }
        }
    }

    fn check_step_lin(
        &mut self,
        action_id: ActionId,
        action_name: &str,
        body: &Body,
        step: &Step,
        state: &mut LinState,
    ) -> R<()> {
        match step {
            Step::Stop => {
                if let Some((op_name, span)) = &state.committed {
                    return err(
                        Span { lo: span.lo, hi: span.hi },
                        format!(
                            "cannot guard with `require` after consuming trait action `{op_name}`; handle its result explicitly with `match` or `if`"
                        ),
                    );
                }
                Ok(())
            }
            Step::Yield(e) => {
                self.check_expr_lin(body, e, LinUse::Move, state)?;
                if let Some((_, (name, span))) = state.live.iter().min_by_key(|(_, (_, s))| s.lo) {
                    return err(
                        Span { lo: span.lo, hi: span.hi },
                        format!(
                            "linear value `{name}` is dropped in `{action_name}`; consume it or return it in the state"
                        ),
                    );
                }
                Ok(())
            }
            Step::Let { local, value, then } => {
                self.check_expr_lin(body, value, LinUse::Move, state)?;
                self.register_local_linearity(*local, body, false, state);
                self.check_step_lin(action_id, action_name, body, then, state)
            }
            Step::Bind { local, action, args, then } => {
                let recv_mode =
                    self.action_self_mode.get(action).copied().unwrap_or(SelfMode::Move);
                let commits = self.trait_actions.contains(action)
                    && !self.ghost_ops.contains(action)
                    && recv_mode == SelfMode::Move
                    && args.first().is_some_and(|a| self.expr_opaque(body, a).is_opaque());
                let commit_span = args.first().map(|a| a.span).unwrap_or_default();
                for (i, arg) in args.iter().enumerate() {
                    let mode = if i == 0 && recv_mode == SelfMode::Borrow {
                        LinUse::Borrow
                    } else {
                        LinUse::Move
                    };
                    self.check_expr_lin(body, arg, mode, state)?;
                }
                if commits {
                    self.opaque_effect_binds.insert((action_id, *action));
                    if state.committed.is_none() {
                        let op_name = self.program.actions[action.index()].name.clone();
                        state.committed = Some((op_name, commit_span));
                    }
                }
                self.register_local_linearity(*local, body, false, state);
                self.check_step_lin(action_id, action_name, body, then, state)
            }
            Step::OneOf { domain, then, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_step_lin(action_id, action_name, body, then, state)
            }
            Step::Random { domain, outcome, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_expr_lin(body, outcome, LinUse::Move, state)?;
                if let Some((_, (name, span))) = state.live.iter().min_by_key(|(_, (_, s))| s.lo) {
                    return err(
                        Span { lo: span.lo, hi: span.hi },
                        format!(
                            "linear value `{name}` is dropped in `{action_name}`; consume it or return it in the state"
                        ),
                    );
                }
                Ok(())
            }
            Step::If { cond, then, otherwise } => {
                self.check_expr_lin(body, cond, LinUse::Borrow, state)?;
                let mut then_state = state.clone();
                self.check_step_lin(action_id, action_name, body, then, &mut then_state)?;
                self.check_step_lin(action_id, action_name, body, otherwise, state)
            }
            Step::Match { scrutinee, arms } => {
                self.check_expr_lin(body, scrutinee, LinUse::Borrow, state)?;
                for (_, arm) in arms {
                    let mut arm_state = state.clone();
                    self.check_step_lin(action_id, action_name, body, arm, &mut arm_state)?;
                }
                Ok(())
            }
            Step::Any(branches) => {
                for branch in branches {
                    let mut br_state = state.clone();
                    self.check_step_lin(action_id, action_name, body, branch, &mut br_state)?;
                }
                Ok(())
            }
        }
    }

    fn use_key(
        &self,
        key: LinKey,
        label: &str,
        span: ir::Span,
        mode: LinUse,
        state: &mut LinState,
    ) -> R<()> {
        let syn_span = Span { lo: span.lo, hi: span.hi };
        if state.moved.contains_key(&key) {
            return err(syn_span, format!("use of moved value `{label}`"));
        }
        match mode {
            LinUse::Borrow => Ok(()),
            LinUse::Move => {
                if state.borrowed.contains_key(&key) {
                    return err(syn_span, format!("cannot move `{label}`: borrowed via `&self`"));
                }
                if state.live.remove(&key).is_some() {
                    state.moved.insert(key, span);
                }
                Ok(())
            }
        }
    }

    fn check_expr_lin(
        &self,
        body: &Body,
        e: &ir::Expr,
        mode: LinUse,
        state: &mut LinState,
    ) -> R<()> {
        use ir::ExprKind as K;
        match &e.kind {
            K::Local(id) => {
                let lname = &body.locals[id.index()].name;
                if let Some(op) = body.local_opaque.get(id) {
                    match op {
                        Opaque::Trait(_) | Opaque::Ambiguous => {
                            return self.use_key(LinKey::Local(*id), lname, e.span, mode, state);
                        }
                        Opaque::Tuple(items) => {
                            for (idx, item) in items.iter().enumerate() {
                                if item.is_opaque() {
                                    self.use_key(
                                        LinKey::Comp(*id, idx as u32),
                                        &format!("{lname}.{idx}"),
                                        e.span,
                                        mode,
                                        state,
                                    )?;
                                }
                            }
                            return Ok(());
                        }
                        Opaque::None => {}
                    }
                }
                if let Type::Def(struct_id) = *self.program.ty(e.ty)
                    && let Some(fields) = self.carrier_fields.get(&struct_id)
                {
                    for (fidx, fname, _) in fields {
                        self.use_key(
                            LinKey::Field(*id, *fidx),
                            &format!("{lname}.{fname}"),
                            e.span,
                            mode,
                            state,
                        )?;
                    }
                }
                Ok(())
            }
            K::Field(base, fidx) => {
                if let K::Local(id) = base.kind
                    && let Type::Def(struct_id) = *self.program.ty(base.ty)
                {
                    if self.field_opaque.contains_key(&(struct_id, *fidx)) {
                        let lname = &body.locals[id.index()].name;
                        let fname = match &self.program.def(struct_id).kind {
                            TypeDefKind::Struct(fs) => fs[*fidx as usize].name.as_str(),
                            _ => "",
                        };
                        return self.use_key(
                            LinKey::Field(id, *fidx),
                            &format!("{lname}.{fname}"),
                            e.span,
                            mode,
                            state,
                        );
                    }
                    // Accessing a non-trait field of a carrier local does not touch its trait
                    // fields (partial moves on `self.net` still allow reading `self.has`).
                    return Ok(());
                }
                self.check_expr_lin(body, base, LinUse::Borrow, state)
            }
            K::Component(base, cidx) => {
                if let K::Local(id) = base.kind
                    && let Some(Opaque::Tuple(items)) = body.local_opaque.get(&id)
                {
                    if items.get(*cidx as usize).is_some_and(Opaque::is_opaque) {
                        let lname = &body.locals[id.index()].name;
                        return self.use_key(
                            LinKey::Comp(id, *cidx),
                            &format!("{lname}.{cidx}"),
                            e.span,
                            mode,
                            state,
                        );
                    }
                    // Reading a non-opaque sibling component (e.g. `res` in `(net2, res)`)
                    // does not touch the opaque component.
                    return Ok(());
                }
                self.check_expr_lin(body, base, mode, state)
            }
            K::Call(fn_id, args) => {
                let recv_mode = self.fn_self_mode.get(fn_id).copied().unwrap_or(SelfMode::Borrow);
                for (i, arg) in args.iter().enumerate() {
                    let arg_mode = if i == 0 && recv_mode == SelfMode::Move {
                        LinUse::Move
                    } else {
                        LinUse::Borrow
                    };
                    self.check_expr_lin(body, arg, arg_mode, state)?;
                }
                Ok(())
            }
            K::Struct(_, fields) | K::Tuple(fields) => {
                for f in fields {
                    self.check_expr_lin(body, f, LinUse::Move, state)?;
                }
                Ok(())
            }
            K::Update { base, updates } => {
                let mut overwritten: HashSet<u32> = HashSet::new();
                for (path, val) in updates {
                    for step in path {
                        if let ir::PathStep::Index(idx) = step {
                            self.check_expr_lin(body, idx, LinUse::Borrow, state)?;
                        }
                    }
                    if let [ir::PathStep::Field(fidx)] = path.as_slice() {
                        overwritten.insert(*fidx);
                    }
                    self.check_expr_lin(body, val, LinUse::Move, state)?;
                }
                if let K::Local(id) = base.kind
                    && let Type::Def(struct_id) = *self.program.ty(base.ty)
                    && let Some(fields) = self.carrier_fields.get(&struct_id)
                {
                    let lname = &body.locals[id.index()].name;
                    for (fidx, fname, _) in fields {
                        if !overwritten.contains(fidx) {
                            self.use_key(
                                LinKey::Field(id, *fidx),
                                &format!("{lname}.{fname}"),
                                e.span,
                                mode,
                                state,
                            )?;
                        }
                    }
                    return Ok(());
                }
                self.check_expr_lin(body, base, mode, state)
            }
            K::Enabled(action_id, args) => {
                if self.trait_actions.contains(action_id) {
                    return err(
                        Span { lo: e.span.lo, hi: e.span.hi },
                        "`enabled(..)` cannot inspect an opaque trait action inside an action",
                    );
                }
                for a in args {
                    self.check_expr_lin(body, a, LinUse::Borrow, state)?;
                }
                Ok(())
            }
            K::If { cond, then, otherwise } => {
                self.check_expr_lin(body, cond, LinUse::Borrow, state)?;
                let mut s1 = state.clone();
                self.check_expr_lin(body, then, mode, &mut s1)?;
                let mut s2 = state.clone();
                self.check_expr_lin(body, otherwise, mode, &mut s2)?;
                s1.merge_branch(&s2);
                *state = s1;
                Ok(())
            }
            K::Match { scrutinee, arms } => {
                self.check_expr_lin(body, scrutinee, LinUse::Borrow, state)?;
                let mut merged: Option<LinState> = None;
                for (_, arm) in arms {
                    let mut s = state.clone();
                    self.check_expr_lin(body, arm, mode, &mut s)?;
                    match &mut merged {
                        None => merged = Some(s),
                        Some(m) => m.merge_branch(&s),
                    }
                }
                if let Some(s) = merged {
                    *state = s;
                }
                Ok(())
            }
            // The identity binding transfers the call result without acquiring
            // a second linear handle or changing the caller's borrow mode.
            K::Let { local, value, .. } if body.selected_results.contains_key(local) => {
                self.check_expr_lin(body, value, mode, state)
            }
            K::Let { local, value, body: then } => {
                self.check_expr_lin(body, value, LinUse::Move, state)?;
                self.register_local_linearity(*local, body, false, state);
                self.check_expr_lin(body, then, mode, state)
            }
            K::Unary(_, x) => self.check_expr_lin(body, x, LinUse::Borrow, state),
            K::Binary(_, a, b) | K::Index(a, b) => {
                self.check_expr_lin(body, a, LinUse::Borrow, state)?;
                self.check_expr_lin(body, b, LinUse::Borrow, state)
            }
            K::Set(xs) | K::Seq(xs) | K::Ctor(_, _, xs) | K::Builtin(_, xs) => {
                for x in xs {
                    self.check_expr_lin(body, x, LinUse::Borrow, state)?;
                }
                Ok(())
            }
            K::Map(pairs) => {
                for (k, v) in pairs {
                    self.check_expr_lin(body, k, LinUse::Borrow, state)?;
                    self.check_expr_lin(body, v, LinUse::Borrow, state)?;
                }
                Ok(())
            }
            K::SetOf { binders, filter, value } | K::SeqOf { binders, filter, value } => {
                for (_, dom) in binders {
                    self.check_domain_lin(body, dom, state)?;
                }
                if let Some(f) = filter {
                    self.check_expr_lin(body, f, LinUse::Borrow, state)?;
                }
                self.check_expr_lin(body, value, LinUse::Borrow, state)
            }
            K::SumOf { binders, value } => {
                for (_, dom) in binders {
                    self.check_domain_lin(body, dom, state)?;
                }
                self.check_expr_lin(body, value, LinUse::Borrow, state)
            }
            K::MapOf { domain, value, .. } => {
                // `{ k -> h for k: Node }` puts `h` in the map: one instance per key (F0014
                // §1), whose copies the typed checks of `effects::typed` follow.
                self.check_domain_lin(body, domain, state)?;
                self.check_expr_lin(body, value, mode, state)
            }
            K::Quant { binders, body: qbody, .. } => {
                for (_, dom) in binders {
                    self.check_domain_lin(body, dom, state)?;
                }
                self.check_expr_lin(body, qbody, LinUse::Borrow, state)
            }
            K::Choose { domain, body: pred, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_expr_lin(body, pred, LinUse::Borrow, state)
            }
            K::Bool(_)
            | K::Int(_)
            | K::BitVec(_)
            | K::Float(_)
            | K::Rational(_)
            | K::Char(_)
            | K::Str(_)
            | K::Atom(_, _)
            | K::Const(_) => Ok(()),
        }
    }

    fn check_domain_lin(&self, body: &Body, dom: &ir::Domain, state: &mut LinState) -> R<()> {
        match dom {
            ir::Domain::Set(e) | ir::Domain::Seq(e) => {
                self.check_expr_lin(body, e, LinUse::Borrow, state)
            }
            ir::Domain::Type(_) => Ok(()),
        }
    }

    /// Populates `Program::{traits, opaque_fields, total_actions}` after lowering and recursion
    /// checks finish so backends can exploit trait opacity, linearity, and commit-rule totality.
    pub(super) fn populate_trait_metadata(&mut self) {
        self.program.traits.clear();
        self.program.opaque_fields.clear();

        let mut trait_keys: Vec<String> = self
            .traits
            .iter()
            .filter(|(_, def)| def.item.type_params.is_empty() && def.bound.is_some())
            .map(|(k, _)| k.clone())
            .collect();
        trait_keys.sort();

        let mut key_to_idx: HashMap<String, u32> = HashMap::new();
        for key in trait_keys {
            let def = &self.traits[&key];
            let Some(impl_type) = def.bound else { continue };
            let mut actions = Vec::new();
            let mut fns = Vec::new();
            let mut spec_fns = Vec::new();
            let mut method_names: Vec<&String> = def.methods.keys().collect();
            method_names.sort();
            for mname in method_names {
                let sig = &def.methods[mname];
                match self.callables.get(&sig.impl_key) {
                    Some(Callable::Action { id, .. }) => {
                        let mode = match sig.self_mode {
                            Some(SelfMode::Borrow) => ir::SelfMode::Borrow,
                            Some(SelfMode::Move) | None => ir::SelfMode::Move,
                        };
                        actions.push((*id, mode));
                    }
                    Some(Callable::Fn { id, .. }) => {
                        if sig.is_spec {
                            spec_fns.push(*id);
                        } else {
                            fns.push(*id);
                        }
                    }
                    Some(Callable::Formula { .. }) | None => {}
                }
            }
            let idx = self.program.traits.len() as u32;
            key_to_idx.insert(key.clone(), idx);
            self.program.traits.push(ir::TraitMeta {
                name: key,
                impl_type,
                actions,
                fns,
                spec_fns,
            });
        }

        let state_id = self.program.state;
        if state_id.index() < self.program.types.len() {
            let state_field_count = self.program.state_fields().len();
            for fidx in 0..state_field_count {
                if let Some(tr_key) = self.field_opaque.get(&(state_id, fidx as u32))
                    && let Some(&tidx) = key_to_idx.get(tr_key)
                {
                    self.program.opaque_fields.push((fidx as u32, tidx));
                }
            }
        }

        self.program.total_actions = self.program.compute_total_actions();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinUse {
    Move,
    Borrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LinKey {
    Local(LocalId),
    Field(LocalId, u32),
    Comp(LocalId, u32),
}

#[derive(Clone, Default)]
struct LinState {
    live: HashMap<LinKey, (String, ir::Span)>,
    borrowed: HashMap<LinKey, (String, ir::Span)>,
    moved: HashMap<LinKey, ir::Span>,
    /// Set once a `self`-consuming opaque trait action runs on this path (forbids later `require`).
    committed: Option<(String, ir::Span)>,
}

impl LinState {
    fn merge_branch(&mut self, other: &LinState) {
        for (k, v) in &other.moved {
            self.moved.entry(*k).or_insert(*v);
        }
        for (k, v) in &other.live {
            self.live.entry(*k).or_insert_with(|| v.clone());
        }
        if self.committed.is_none() {
            self.committed = other.committed.clone();
        }
    }
}

/// Whether `step` can directly yield zero successors without calling another action.
fn step_directly_can_stop(root: &Step) -> bool {
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        match step {
            Step::Stop => return true,
            Step::OneOf { domain: ir::Domain::Set(set), .. }
            | Step::Random { domain: ir::Domain::Set(set), .. }
                if !nonempty_literal(set) =>
            {
                return true;
            }
            Step::Any(branches) if branches.is_empty() => return true,
            Step::Yield(_) | Step::Random { .. } => {}
            Step::Let { then, .. } | Step::OneOf { then, .. } | Step::Bind { then, .. } => {
                stack.push(then);
            }
            Step::If { then, otherwise, .. } => {
                stack.push(then);
                stack.push(otherwise);
            }
            Step::Match { arms, .. } => {
                for (_, arm) in arms {
                    stack.push(arm);
                }
            }
            Step::Any(branches) => {
                for b in branches {
                    stack.push(b);
                }
            }
        }
    }
    false
}

/// Whether `e` is a set written out with at least one element (`{a, b}`): a choice from it
/// can't fail.
fn nonempty_literal(e: &ir::Expr) -> bool {
    matches!(&e.kind, ir::ExprKind::Set(xs) if !xs.is_empty())
}
