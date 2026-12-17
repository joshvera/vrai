//! First-order monomorphized generics for `type` (variants and aliases), `struct`, `trait`, and
//! `impl`. Every instantiation is driven by explicit type arguments (or expected context), stamped
//! out as a concrete `spock_ir` type/callable with zero type inference and zero IR changes.

use crate::lower::dependencies::Dependency;
use std::collections::{HashMap, HashSet};

use spock_ir::{self as ir, ActionId, FnId, Ty, Type, TypeDefKind, TypeId};
use spock_syntax::{
    Diagnostic, Span,
    ast::{self, FnItem, FnKind, SelfMode, TypeExpr, TypeExprKind},
};

use super::{
    Callable, Ctx, Lowerer, R, err,
    traits::{TraitDef, TraitImpl, TraitMethodSig, trait_impl_key},
};
use crate::lower::{
    defunc::FnOpacity,
    traits::{LabelId, Opaque},
};

/// Upper bound on monomorphized instances of a single generic item (prevents infinite
/// instantiation on polymorphic recursion).
const MAX_MONO_INSTANCES: usize = 128;
/// Upper bound on total type-tree nodes in a single generic instantiation's type arguments
/// (catches exponential polymorphic recursion like `f((x, x))` before `mangle` blows up).
const MAX_MONO_TYPE_NODES: usize = 256;

/// A monomorphized method or free-function body queued for lowering after its signature is registered.
pub(super) struct MonoBody<'a> {
    pub unit: usize,
    pub owner_ty: Option<Ty>,
    pub key: String,
    pub item: &'a FnItem,
    pub subst: HashMap<String, Ty>,
}

impl<'a> Lowerer<'a> {
    pub(super) fn mangle(&self, base_key: &str, args: &[Ty]) -> String {
        if args.is_empty() {
            base_key.to_owned()
        } else {
            let parts: Vec<String> = args.iter().map(|t| self.program.show(*t)).collect();
            format!("{base_key}<{}>", parts.join(", "))
        }
    }

    pub(super) fn with_subst<T>(
        &mut self,
        subst: HashMap<String, Ty>,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        self.with_labels(subst, HashMap::new(), f)
    }

    fn with_labels<T>(
        &mut self,
        subst: HashMap<String, Ty>,
        written: HashMap<String, LabelId>,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let prev = std::mem::replace(&mut self.ty_subst, subst);
        let labels = std::mem::replace(&mut self.label_subst, written);
        let res = f(self);
        self.label_subst = labels;
        self.ty_subst = prev;
        res
    }

    // Resolve written arguments in the caller's scope before entering the
    // declaration. The same substitutions drive model discovery.
    fn argument_labels(
        &mut self,
        params: &[ast::Ident],
        args: &[TypeExpr],
    ) -> HashMap<String, LabelId> {
        params
            .iter()
            .zip(args)
            .map(|(p, a)| {
                let id = self.type_labels.intern(&self.units, self.cur, a, &self.label_subst);
                (p.text.clone(), id)
            })
            .collect()
    }

    /// Instantiates a generic `type` alias or variant (`type Result<T, E> = ...`).
    pub(super) fn instantiate_generic_type(
        &mut self,
        key: &str,
        args: &[TypeExpr],
        span: Span,
    ) -> R<Ty> {
        self.generic_type_instance(key, args, span).map(|(ty, _)| ty)
    }

    pub(super) fn generic_type_instance(
        &mut self,
        key: &str,
        args: &[TypeExpr],
        span: Span,
    ) -> R<(Ty, Opaque)> {
        let &(item, unit) = self.generic_types.get(key).expect("generic type exists");
        if args.len() != item.type_params.len() {
            return err(
                span,
                format!(
                    "{} takes {} type arguments, not {}",
                    item.name.text,
                    item.type_params.len(),
                    args.len()
                ),
            );
        }
        let mut arg_tys = Vec::with_capacity(args.len());
        for a in args {
            self.forbid_any_trait_nested(a, &format!("`{}`", item.name.text))?;
            arg_tys.push(self.ty(a)?);
        }
        self.instantiate_generic_type_tys(key, &arg_tys, args, span, item, unit)
    }

    fn ty_node_count(&self, ty: Ty, remaining: &mut usize) {
        if *remaining == 0 {
            return;
        }
        *remaining -= 1;
        match self.program.ty(ty) {
            Type::Tuple(ts) => {
                for &t in ts {
                    self.ty_node_count(t, remaining);
                }
            }
            Type::Set(t) | Type::Seq(t) => self.ty_node_count(*t, remaining),
            Type::Map(k, v) => {
                self.ty_node_count(*k, remaining);
                self.ty_node_count(*v, remaining);
            }

            Type::Def(id) => {
                // Count nested monomorphized type name length as a proxy for recursion depth.
                let name_len = self.program.def(*id).name.len();
                *remaining = remaining.saturating_sub(name_len / 16);
            }
            _ => {}
        }
    }

    fn check_mono_limits(
        &self,
        display_name: &str,
        key: &str,
        arg_tys: &[Ty],
        is_type: bool,
        span: Span,
    ) -> R<()> {
        let count = if is_type {
            self.mono_types.keys().filter(|(k, _)| k == key).count()
        } else {
            self.mono_fns.keys().filter(|(k, _)| k == key).count()
        };
        let mut remaining = MAX_MONO_TYPE_NODES;
        for &t in arg_tys {
            self.ty_node_count(t, &mut remaining);
        }
        if count >= MAX_MONO_INSTANCES || remaining == 0 {
            return err(
                span,
                format!(
                    "monomorphization limit exceeded for `{display_name}`; polymorphic recursion is not supported"
                ),
            );
        }
        Ok(())
    }

    fn instantiate_generic_type_tys(
        &mut self,
        key: &str,
        arg_tys: &[Ty],
        args: &[TypeExpr],
        span: Span,
        item: &'a ast::TypeItem,
        unit: usize,
    ) -> R<(Ty, Opaque)> {
        let cache_key = (key.to_owned(), arg_tys.to_vec());
        if let Some(instance) = self.mono_types.get(&cache_key) {
            return Ok(instance.clone());
        }
        self.check_mono_limits(&item.name.text, key, arg_tys, true, span)?;
        if !self.mono_type_stack.insert(cache_key.clone()) {
            return err(span, format!("type {} is defined in terms of itself", item.name.text));
        }
        let subst: HashMap<String, Ty> = item
            .type_params
            .iter()
            .zip(arg_tys.iter())
            .map(|(p, &t)| (p.text.clone(), t))
            .collect();
        let labels = self.argument_labels(&item.type_params, args);
        let res = self.in_unit(unit, |this| {
            this.with_labels(subst, labels, |this| match &item.def {
                ast::TypeDef::Alias(target) => {
                    let ty = this.ty(target)?;
                    Ok((ty, this.type_expr_opaque(target, None)))
                }
                ast::TypeDef::Variant(decls) => {
                    let id = TypeId(this.program.types.len() as u32);
                    let mangled = this.mangle(key, arg_tys);
                    this.program.types.push(ir::TypeDef {
                        name: mangled,
                        kind: TypeDefKind::Variant(Vec::new()),
                        span: this.sp(item.span),
                    });
                    let ty = this.intern(Type::Def(id));
                    this.mono_types.insert(cache_key.clone(), (ty, Opaque::None));
                    this.mono_origin.insert(id, (key.to_owned(), arg_tys.to_vec()));
                    let mut ctors = Vec::new();
                    for decl in decls {
                        if ctors.iter().any(|c: &ir::Ctor| c.name == decl.name.text) {
                            return err(
                                decl.name.span,
                                format!(
                                    "{} has two constructors {}",
                                    item.name.text, decl.name.text
                                ),
                            );
                        }
                        let fields = match &decl.payload {
                            ast::Payload::None => Vec::new(),
                            ast::Payload::Named(fields) => {
                                for f in fields {
                                    this.forbid_any_trait_nested(&f.ty, "a variant payload")?;
                                }
                                this.fields(fields)?
                            }
                            ast::Payload::Positional(types) => {
                                let mut fields = Vec::new();
                                for (i, t) in types.iter().enumerate() {
                                    this.forbid_any_trait_nested(t, "a variant payload")?;
                                    let fty = this.ty(t)?;
                                    fields.push(ir::Field {
                                        name: i.to_string(),
                                        ty: fty,
                                        span: this.sp(t.span),
                                    });
                                }
                                fields
                            }
                        };
                        ctors.push(ir::Ctor {
                            name: decl.name.text.clone(),
                            fields,
                            span: this.sp(decl.span),
                        });
                    }
                    this.program.types[id.index()].kind = TypeDefKind::Variant(ctors);
                    Ok((ty, Opaque::None))
                }
                ast::TypeDef::Atoms => err(item.span, "abstract types cannot have type parameters"),
            })
        });
        self.mono_type_stack.remove(&cache_key);
        let instance = res?;
        self.mono_types.insert(cache_key, instance.clone());
        Ok(instance)
    }

    /// Instantiates a generic `struct` (`struct Bag<Node, Msg> { .. }`).
    pub(super) fn instantiate_generic_struct(
        &mut self,
        key: &str,
        args: &[TypeExpr],
        span: Span,
    ) -> R<Ty> {
        let &(item, unit) = self.generic_structs.get(key).expect("generic struct exists");
        if args.len() != item.type_params.len() {
            return err(
                span,
                format!(
                    "{} takes {} type arguments, not {}",
                    item.name.text,
                    item.type_params.len(),
                    args.len()
                ),
            );
        }
        let mut arg_tys = Vec::with_capacity(args.len());
        for a in args {
            self.forbid_any_trait_nested(a, &format!("`{}`", item.name.text))?;
            arg_tys.push(self.ty(a)?);
        }
        self.instantiate_generic_struct_tys(key, &arg_tys, args, span, item, unit)
    }

    fn instantiate_generic_struct_tys(
        &mut self,
        key: &str,
        arg_tys: &[Ty],
        args: &[TypeExpr],
        span: Span,
        item: &'a ast::StructItem,
        unit: usize,
    ) -> R<Ty> {
        let cache_key = (key.to_owned(), arg_tys.to_vec());
        if let Some(&(ty, _)) = self.mono_types.get(&cache_key) {
            return Ok(ty);
        }
        self.check_mono_limits(&item.name.text, key, arg_tys, true, span)?;
        if !self.mono_type_stack.insert(cache_key.clone()) {
            return err(span, format!("struct {} contains itself", item.name.text));
        }
        let subst: HashMap<String, Ty> = item
            .type_params
            .iter()
            .zip(arg_tys.iter())
            .map(|(p, &t)| (p.text.clone(), t))
            .collect();
        let labels = self.argument_labels(&item.type_params, args);
        let res = self.in_unit(unit, |this| {
            this.with_labels(subst, labels, |this| {
                let id = TypeId(this.program.types.len() as u32);
                let mangled = this.mangle(key, arg_tys);
                this.program.types.push(ir::TypeDef {
                    name: mangled,
                    kind: TypeDefKind::Struct(Vec::new()),
                    span: this.sp(item.span),
                });
                let ty = this.intern(Type::Def(id));
                this.mono_types.insert(cache_key.clone(), (ty, Opaque::None));
                this.mono_origin.insert(id, (key.to_owned(), arg_tys.to_vec()));
                let fields = this.fields(&item.fields)?;
                for (idx, decl) in item.fields.iter().enumerate() {
                    this.carrier_field(id, idx as u32, decl)?;
                }
                this.program.types[id.index()].kind = TypeDefKind::Struct(fields);
                Ok(ty)
            })
        });
        self.mono_type_stack.remove(&cache_key);
        res
    }

    /// Monomorphizes all inherent `impl<..> Struct<..>` methods for a concrete `struct_id` on demand.
    pub(super) fn ensure_mono_impl(&mut self, struct_id: TypeId) -> R<()> {
        if !self.mono_impls_done.insert(struct_id) {
            return Ok(());
        }
        let Some((base_key, arg_tys)) = self.mono_origin.get(&struct_id).cloned() else {
            return Ok(());
        };
        let Some(impls) = self.generic_impls.get(&base_key).cloned() else {
            return Ok(());
        };
        let struct_ty = self.intern(Type::Def(struct_id));
        let struct_name = self.program.def(struct_id).name.clone();
        for (imp_unit, imp) in impls {
            let Some(subst) =
                self.match_type_args(&imp.type_params, &imp.ty_args, &arg_tys, imp_unit)?
            else {
                continue;
            };
            // A bound the instance doesn't meet: the impl doesn't apply (pure traits).
            if let Some(why) = self.unmet_bound(imp_unit, imp, &subst)? {
                self.bound_misses.insert(struct_id, why);
                continue;
            }
            self.in_unit(imp_unit, |this| {
                this.with_subst(subst.clone(), |this| {
                    let prev_self = this.self_ty.replace(struct_ty);
                    let res = (|| {
                        for f in &imp.items {
                            let key = format!("{struct_name}::{}", f.name.text);
                            if this.callables.contains_key(&key) {
                                return err(f.name.span, format!("{key} is defined twice"));
                            }
                            this.declare_mono_callable(key.clone(), struct_ty, None, f)?;
                            this.pending_mono_bodies.push(MonoBody {
                                unit: imp_unit,
                                owner_ty: Some(struct_ty),
                                key,
                                item: f,
                                subst: subst.clone(),
                            });
                        }
                        Ok(())
                    })();
                    this.self_ty = prev_self;
                    res
                })
            })?;
        }
        Ok(())
    }

    /// Matches a generic `impl`'s pattern type args (e.g. `<Node, Msg>` or `<Int, M>`) against
    /// concrete `arg_tys`, returning the binding map for `type_params` if every slot matches.
    fn match_type_args(
        &mut self,
        type_params: &[ast::Ident],
        pat_args: &[TypeExpr],
        concrete_args: &[Ty],
        unit: usize,
    ) -> R<Option<HashMap<String, Ty>>> {
        if pat_args.len() != concrete_args.len() {
            return Ok(None);
        }
        let param_set: HashSet<&str> = type_params.iter().map(|p| p.text.as_str()).collect();
        let mut subst: HashMap<String, Ty> = HashMap::new();
        for (pat, &concrete) in pat_args.iter().zip(concrete_args.iter()) {
            if !self.match_one_type_arg(&param_set, pat, concrete, unit, &mut subst)? {
                return Ok(None);
            }
        }
        if subst.len() != type_params.len() {
            return Ok(None);
        }
        Ok(Some(subst))
    }

    fn match_one_type_arg(
        &mut self,
        param_set: &HashSet<&str>,
        pat: &TypeExpr,
        concrete: Ty,
        unit: usize,
        subst: &mut HashMap<String, Ty>,
    ) -> R<bool> {
        if let TypeExprKind::Path(path, args) = &pat.kind
            && path.segments.len() == 1
            && args.is_empty()
            && param_set.contains(path.last().text.as_str())
        {
            let name = path.last().text.clone();
            if let Some(&prev) = subst.get(&name) {
                return Ok(prev == concrete);
            }
            subst.insert(name, concrete);
            return Ok(true);
        }
        Ok(self.impl_pattern_ty(unit, subst, pat)? == concrete)
    }

    // A cache miss can happen inside an unrelated specialization. Only parameters
    // bound so far in this impl are in scope. Its receiver is not known yet.
    pub(super) fn impl_pattern_ty(
        &mut self,
        unit: usize,
        subst: &HashMap<String, Ty>,
        pat: &TypeExpr,
    ) -> R<Ty> {
        self.in_unit(unit, |this| {
            let caller_self = this.self_ty.take();
            let result = this.with_subst(subst.clone(), |this| this.ty(pat));
            this.self_ty = caller_self;
            result
        })
    }

    // A short name may refer to several monomorphizations. Use exactly the
    // same lookup for pins, named selections and later calls on a cached trait.
    fn named_impl<'i>(
        &self,
        impls: &'i [TraitImpl<'a>],
        name: &str,
        instance: &str,
        span: Span,
    ) -> R<Option<&'i TraitImpl<'a>>> {
        let mut matches = impls.iter().filter(|imp| {
            imp.ty_key == name
                || imp.selection_name.as_deref() == Some(name)
                || name.strip_prefix(&self.units[imp.unit].prefix) == Some(&imp.item.ty.text)
        });
        let found = matches.next();
        if matches.next().is_some() {
            return err(
                span,
                format!(
                    "ambiguous implementation {name} for {instance}; specify its type arguments"
                ),
            );
        }
        Ok(found)
    }

    /// Instantiates a generic trait `Net<Node, Token>` into a concrete `TraitDef` entry in
    /// `self.traits["Net<Node, Token>"]`, returning `(inst_key, bound_struct_ty)`.
    pub(super) fn instantiate_generic_trait(
        &mut self,
        path: &ast::Path,
        args: &[TypeExpr],
        span: Span,
    ) -> R<(String, Ty)> {
        let base_key = self.qualify(path);
        let Some(&(trait_item, trait_unit)) = self.generic_traits.get(&base_key) else {
            if self.traits.contains_key(&base_key) {
                return err(span, format!("trait {} takes no type arguments", path.text()));
            }
            return err(path.span, format!("there's no trait {}", path.text()));
        };
        if args.len() != trait_item.type_params.len() {
            return err(
                span,
                format!(
                    "trait {} takes {} type arguments, not {}",
                    path.text(),
                    trait_item.type_params.len(),
                    args.len()
                ),
            );
        }
        let mut arg_tys = Vec::with_capacity(args.len());
        for a in args {
            self.forbid_any_trait_nested(a, &format!("`{}`", path.text()))?;
            arg_tys.push(self.ty(a)?);
        }
        let inst_key = self.mangle(&base_key, &arg_tys);
        let (choices, instance) = self.instance_choices(&base_key, args, &inst_key);
        if let Some(def) = self.traits.get(&inst_key) {
            // A constructor outside the carrier can introduce a new written
            // spelling after this instance has already selected its impl.
            for choice in &choices {
                let found = self.named_impl(&def.impls, choice, &inst_key, span)?;
                if found.is_none_or(|imp| Some(imp.ty_id) != def.bound) {
                    return err(span, format!("conflicting implementations for {inst_key}"));
                }
            }
            let bound_ty = self.bound_ty_of_trait(&inst_key, span)?;
            return Ok((inst_key, bound_ty));
        }

        // 1. Find all matching `impl<..> Net<..> for Target<..>` templates.
        let templates = self.generic_trait_impls.get(&base_key).cloned().unwrap_or_default();
        let mut matched: Vec<(TraitImpl<'a>, HashMap<String, Ty>)> = Vec::new();
        for (imp_unit, imp) in templates {
            let Some(impl_subst) =
                self.match_type_args(&imp.type_params, &imp.trait_args, &arg_tys, imp_unit)?
            else {
                continue;
            };
            let target_ty = self.in_unit(imp_unit, |this| {
                this.with_subst(impl_subst.clone(), |this| {
                    let tkey = this.q(&imp.ty.text);
                    if this.generic_structs.contains_key(&tkey) {
                        this.instantiate_generic_struct(&tkey, &imp.ty_args, imp.ty.span)
                    } else if imp.ty_args.is_empty() {
                        this.named_type(&imp.ty)
                    } else {
                        err(imp.ty.span, format!("{} takes no type arguments", imp.ty.text))
                    }
                })
            })?;
            let Type::Def(ty_id) = *self.program.ty(target_ty) else {
                return err(
                    imp.ty.span,
                    format!("only structs can implement a trait, not {}", imp.ty.text),
                );
            };
            if !matches!(self.program.def(ty_id).kind, TypeDefKind::Struct(_)) {
                return err(
                    imp.ty.span,
                    format!("only structs can implement a trait, not {}", imp.ty.text),
                );
            }
            let ty_key = self.program.def(ty_id).name.clone();
            if matched.iter().any(|(existing, _)| existing.ty_id == ty_id) {
                return err(imp.span, format!("{ty_key} already implements {inst_key}"));
            }
            let selection_name =
                instance.as_ref().and_then(|i| self.selection_name(i, imp_unit, imp));
            matched.push((
                TraitImpl { unit: imp_unit, ty_key, selection_name, ty_id, item: imp },
                impl_subst,
            ));
        }

        // 2. Select which concrete impl is bound for this model.
        let impls_only: Vec<_> = matched.iter().map(|(imp, _)| imp.clone()).collect();
        let entries = self.model.as_ref().map(|m| m.entries.clone()).unwrap_or_default();
        let mut pinned_target: Option<(&'a TypeExpr, Span)> = None;
        for entry in entries {
            if let ast::ModelEntry::Type { ty, ty_args, target, span } = entry {
                if matches!(target.kind, TypeExprKind::AnyTrait(..)) {
                    continue;
                }
                let entry_base = self.in_unit(0, |this| Ok(this.qualify(ty)))?;
                if entry_base != base_key {
                    continue;
                }
                if ty_args.is_empty() {
                    pinned_target = Some((target, *span));
                } else if ty_args.len() == arg_tys.len() {
                    let pin_tys: Vec<Ty> =
                        self.in_unit(0, |this| ty_args.iter().map(|a| this.ty(a)).collect())?;
                    if pin_tys == arg_tys {
                        pinned_target = Some((target, *span));
                        break;
                    }
                }
            }
        }

        let mut bound_id: Option<TypeId> = None;
        let mut bound_key: Option<String> = None;

        if let Some((target, pin_span)) = pinned_target {
            // Accept either full `Bag<Node, Token>` or short `Bag` (when `Bag` is generic).
            let found = if let TypeExprKind::Path(p, pargs) = &target.kind
                && pargs.is_empty()
                && let short = self.in_unit(0, |this| Ok(this.qualify(p)))?
                && let Some(imp) = self.named_impl(&impls_only, &short, &inst_key, pin_span)?
            {
                Some(imp)
            } else {
                let target_ty = self.in_unit(0, |this| this.ty(target))?;
                let Type::Def(tid) = *self.program.ty(target_ty) else {
                    return err(
                        pin_span,
                        format!(
                            "{} must be a struct implementing {inst_key}",
                            self.show(target_ty)
                        ),
                    );
                };
                impls_only.iter().find(|imp| imp.ty_id == tid)
            };
            let Some(found) = found else {
                return err(pin_span, format!("pinned target does not implement trait {inst_key}"));
            };
            bound_id = Some(found.ty_id);
            bound_key = Some(found.ty_key.clone());
        }
        for impl_name in choices {
            let Some(found) = self.named_impl(&impls_only, &impl_name, &inst_key, span)? else {
                let avail: Vec<&str> = impls_only.iter().map(|i| i.ty_key.as_str()).collect();
                return err(
                    span,
                    format!(
                        "{impl_name} does not implement trait {inst_key}; implementations are {}",
                        avail.join(", ")
                    ),
                );
            };
            if bound_id.is_some_and(|id| id != found.ty_id) {
                return err(span, format!("conflicting implementations for {inst_key}"));
            }
            bound_id = Some(found.ty_id);
            bound_key = Some(found.ty_key.clone());
        }
        if bound_id.is_none() {
            let active: Vec<&TraitImpl<'a>> = impls_only
                .iter()
                .filter(|imp| self.units[imp.unit].active_impls.allows(&imp.item.ty.text))
                .collect();
            if active.len() == 1 {
                bound_id = Some(active[0].ty_id);
                bound_key = Some(active[0].ty_key.clone());
            } else if self.allow_abstract && active.is_empty() {
                let id = TypeId(self.program.types.len() as u32);
                self.program.types.push(ir::TypeDef {
                    name: format!("any {inst_key}"),
                    kind: TypeDefKind::Abstract,
                    span: self.sp(trait_item.span),
                });
                bound_id = Some(id);
            } else if self.allow_abstract && self.model.is_none() && !active.is_empty() {
                // Declarations only, with no model: any implementation types the callers. A
                // model binds one itself (pinned, named, or the only one), never the first
                // of several.
                bound_id = Some(active[0].ty_id);
                bound_key = Some(active[0].ty_key.clone());
            }
        }

        let trait_subst: HashMap<String, Ty> = trait_item
            .type_params
            .iter()
            .zip(arg_tys.iter())
            .map(|(p, &t)| (p.text.clone(), t))
            .collect();

        // 3. Register `TraitDef` in `self.traits[&inst_key]` BEFORE declaring impls (safe against
        //    recursive wrapper impls!).
        self.traits.insert(
            inst_key.clone(),
            TraitDef {
                unit: trait_unit,
                item: trait_item,
                impls: impls_only,
                bound: bound_id,
                bound_key: bound_key.clone(),
                methods: HashMap::new(),
            },
        );

        // 4. Declare & check conformance of EVERY matching impl, queuing their bodies.
        for (imp, impl_subst) in &matched {
            let impl_ty = self.intern(Type::Def(imp.ty_id));
            self.in_unit(imp.unit, |this| {
                this.with_subst(impl_subst.clone(), |this| {
                    let prev_self = this.self_ty.replace(impl_ty);
                    let res = (|| {
                        for f in &imp.item.items {
                            let key = trait_impl_key(&imp.ty_key, &inst_key, &f.name.text);
                            if !this.callables.contains_key(&key) {
                                this.declare_mono_callable(
                                    key.clone(),
                                    impl_ty,
                                    Some(&inst_key),
                                    f,
                                )?;
                                this.pending_mono_bodies.push(MonoBody {
                                    unit: imp.unit,
                                    owner_ty: Some(impl_ty),
                                    key,
                                    item: f,
                                    subst: impl_subst.clone(),
                                });
                            }
                        }
                        Ok(())
                    })();
                    this.self_ty = prev_self;
                    res
                })
            })?;

            // Conformance check against `trait_item` under `trait_subst` + `Self = impl_ty`.
            self.check_single_trait_impl(&inst_key, trait_unit, trait_item, &trait_subst, imp)?;
        }

        // 5. Populate `methods` dispatch table for the bound impl.
        if let Some(bid) = bound_id {
            let bound_ty = self.intern(Type::Def(bid));
            let mut methods = HashMap::new();
            self.in_unit(trait_unit, |this| {
                this.with_subst(trait_subst.clone(), |this| {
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
                            let ret_opaque = this.type_expr_opaque(&m.ret, Some(&inst_key));
                            let impl_key = bound_key
                                .as_deref()
                                .map(|bk| trait_impl_key(bk, &inst_key, &m.name.text))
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
                })
            })?;
            self.traits.get_mut(&inst_key).expect("trait").methods = methods;
        }

        let bound_ty = self.bound_ty_of_trait(&inst_key, span)?;
        Ok((inst_key, bound_ty))
    }

    fn bound_ty_of_trait(&mut self, inst_key: &str, span: Span) -> R<Ty> {
        let def = &self.traits[inst_key];
        if let Some(id) = def.bound {
            return Ok(self.intern(Type::Def(id)));
        }
        let active: Vec<&TraitImpl<'a>> = def
            .impls
            .iter()
            .filter(|i| self.units[i.unit].active_impls.allows(&i.item.ty.text))
            .collect();
        if active.is_empty() {
            return err(span, format!("trait {inst_key} has no implementations in scope"));
        }
        let choices: Vec<String> =
            active.iter().map(|i| format!("{inst_key}={}", i.ty_key)).collect();
        let model_name = self.model.as_ref().map(|m| m.name.text.as_str()).unwrap_or("model");
        let base = inst_key.split_once('<').map_or(inst_key, |(b, _)| b);
        err(
            span,
            format!(
                "trait {inst_key} has multiple implementations and a model binds one: pin it with `type {base} = ..;`, choose one with `--model {model_name}[{}]`, or check each with `type {base} = any {base};`",
                choices.join("` / `")
            ),
        )
    }

    /// Declares a single monomorphized method signature under `key`.
    pub(super) fn declare_mono_callable(
        &mut self,
        key: String,
        owner_ty: Ty,
        trait_inst_key: Option<&str>,
        f: &'a FnItem,
    ) -> R<()> {
        let mut params = Vec::new();
        if f.self_param.is_some() {
            params.push(owner_ty);
        }
        for p in &f.params {
            params.push(self.ty(&p.ty)?);
        }
        let ret = self.ty(&f.ret)?;
        let callable = match f.kind {
            FnKind::Fn => {
                let id = FnId(self.program.fns.len() as u32);
                self.program.fns.push(ir::Function {
                    name: key.clone(),
                    params: params.len() as u32,
                    locals: Vec::new(),
                    ret,
                    body: ir::Expr {
                        kind: ir::ExprKind::Bool(false),
                        ty: ret,
                        span: self.sp(f.span),
                    },
                    recursive: false,
                    span: self.sp(f.span),
                });
                if f.is_spec {
                    self.spec_fns.insert(id);
                }
                if let Some(tr_key) = trait_inst_key {
                    if let Some(sp) = f.self_param {
                        self.fn_self_mode.insert(id, sp.mode);
                    }
                    if self.is_effect(tr_key) {
                        let ret_op = self.type_expr_opaque(&f.ret, Some(tr_key));
                        if ret_op.is_opaque() {
                            self.fn_ret_opaque.insert(id, ret_op);
                        }
                    }
                }
                Callable::Fn { id, params, ret }
            }
            FnKind::Action => {
                let id = ActionId(self.program.actions.len() as u32);
                self.program.actions.push(ir::Action {
                    name: key.clone(),
                    params: params.len() as u32,
                    locals: Vec::new(),
                    body: ir::Step::Stop,
                    span: self.sp(f.span),
                    op: None,
                });
                if let Some(sp) = f.self_param {
                    self.action_self_mode.insert(id, sp.mode);
                }
                if trait_inst_key.is_some() {
                    self.trait_actions.insert(id);
                }
                Callable::Action { id, params, ret }
            }
        };
        self.record_signature(&callable, f);
        self.callables.insert(key, callable);
        Ok(())
    }

    /// Checks one `TraitImpl` against `trait_item` under `trait_subst`.
    pub(super) fn check_single_trait_impl(
        &mut self,
        trait_key: &str,
        trait_unit: usize,
        trait_item: &'a ast::TraitItem,
        trait_subst: &HashMap<String, Ty>,
        imp: &TraitImpl<'a>,
    ) -> R<()> {
        struct ExpectedMethod {
            kind: FnKind,
            is_spec: bool,
            self_mode: Option<SelfMode>,
            params: Vec<Ty>,
            ret: Ty,
            explicit: FnOpacity,
        }
        let impl_ty = self.intern(Type::Def(imp.ty_id));
        let mut expected: HashMap<String, ExpectedMethod> = HashMap::new();
        self.in_unit(trait_unit, |this| {
            this.with_subst(trait_subst.clone(), |this| {
                let prev_self = this.self_ty.replace(impl_ty);
                let res = (|| {
                    for m in &trait_item.items {
                        let mut params = Vec::new();
                        if m.self_param.is_some() {
                            params.push(impl_ty);
                        }
                        for p in &m.params {
                            params.push(this.ty(&p.ty)?);
                        }
                        if trait_item.keyword == ast::TraitKeyword::Trait {
                            Self::check_trait_result(&m.ret)?;
                        }
                        let ret = this.ty(&m.ret)?;
                        expected.insert(
                            m.name.text.clone(),
                            ExpectedMethod {
                                kind: m.kind,
                                is_spec: m.is_spec,
                                self_mode: m.self_param.map(|s| s.mode),
                                params,
                                ret,
                                explicit: this.signature_opacity(&m.params, &m.ret),
                            },
                        );
                    }
                    Ok(())
                })();
                this.self_ty = prev_self;
                res
            })
        })?;

        let mut implemented = HashSet::new();
        self.in_unit(imp.unit, |this| {
            for f in &imp.item.items {
                let mname = &f.name.text;
                let Some(exp) = expected.get(mname) else {
                    if trait_item.keyword == ast::TraitKeyword::Trait {
                        return err(
                            f.name.span,
                            format!("`{mname}` is not a member of trait `{trait_key}`"),
                        );
                    }
                    // Effect handlers may have private helpers.
                    continue;
                };
                implemented.insert(mname.clone());
                if f.kind != exp.kind {
                    let want = if exp.kind == FnKind::Action { "action" } else { "fn" };
                    return err(
                        f.name.span,
                        format!(
                            "`{mname}` in `impl {trait_key} for {}` must be `{want}`",
                            imp.ty_key
                        ),
                    );
                }
                if f.is_spec != exp.is_spec {
                    let msg = if exp.is_spec {
                        format!(
                            "`{mname}` in `impl {trait_key} for {}` must be `spec fn`",
                            imp.ty_key
                        )
                    } else {
                        format!("`{mname}` is not a `spec fn` in trait `{trait_key}`")
                    };
                    return err(f.name.span, msg);
                }
                let got_self = f.self_param.map(|s| s.mode);
                if got_self != exp.self_mode {
                    let desc = |m: Option<SelfMode>| match m {
                        None => "no `self`",
                        Some(SelfMode::Move) => "`self`",
                        Some(SelfMode::Borrow) => "`&self`",
                    };
                    return err(
                        f.name.span,
                        format!(
                            "`{mname}` in `impl {trait_key} for {}` expects {}, found {}",
                            imp.ty_key,
                            desc(exp.self_mode),
                            desc(got_self)
                        ),
                    );
                }
                let key = trait_impl_key(&imp.ty_key, trait_key, mname);
                let (got_params, got_ret, actual) = match this.callables.get(&key) {
                    Some(Callable::Fn { id, params, ret }) => (params, *ret, this.fn_shapes.get(id)),
                    Some(Callable::Action { id, params, ret }) => (params, *ret, this.action_shapes.get(id)),
                    _ => {
                        return err(
                            f.name.span,
                            format!("`{mname}` in `impl {trait_key}` cannot return a formula"),
                        );
                    }
                };
                if got_params.len() != exp.params.len() {
                    return err(
                        f.name.span,
                        format!(
                            "`{mname}` in `impl {trait_key} for {}` takes {} parameters, trait expects {}",
                            imp.ty_key,
                            got_params.len(),
                            exp.params.len()
                        ),
                    );
                }
                for (gp, ep) in got_params.iter().zip(exp.params.iter()) {
                    if gp != ep {
                        return err(
                            f.name.span,
                            format!(
                                "parameter type mismatch in `{mname}`: trait `{trait_key}` expects {}, found {}",
                                this.show(*ep),
                                this.show(*gp)
                            ),
                        );
                    }
                }
                if got_ret != exp.ret {
                    return err(
                        f.ret.span,
                        format!(
                            "return type mismatch in `{mname}`: trait `{trait_key}` expects {}, found {}",
                            this.show(exp.ret),
                            this.show(got_ret)
                        ),
                    );
                }
                if trait_item.keyword == ast::TraitKeyword::Trait {
                    // Concrete type equality cannot distinguish explicit interfaces.
                    // Inside the implementation Self is its implementing type. At
                    // the call site only the declaration determines which results
                    // (including tuple components) are Self.
                    for (i, expected) in exp.explicit.params.iter().enumerate() {
                        let got = actual.and_then(|s| s.params.get(i)).unwrap_or(&Opaque::None);
                        this.check_shape(got, expected, f.name.span, "trait parameter")?;
                    }
                    let got = actual.map_or(&Opaque::None, |s| &s.ret);
                    this.check_shape(got, &exp.explicit.ret, f.ret.span, "trait return value")?;
                }
            }
            for m in &trait_item.items {
                if !implemented.contains(&m.name.text) {
                    return err(
                        imp.item.span,
                        format!(
                            "`impl {trait_key} for {}` is missing `{}`",
                            imp.ty_key, m.name.text
                        ),
                    );
                }
            }
            Ok(())
        })
    }

    /// Lowers all queued monomorphized method bodies (and any new ones triggered while lowering).
    pub(super) fn drain_pending_mono_bodies(&mut self) -> Vec<Diagnostic> {
        let mut errors = Vec::new();
        while let Some(mb) = self.pending_mono_bodies.pop() {
            let res = self.in_unit(mb.unit, |this| {
                this.with_subst(mb.subst, |this| {
                    let callable = this.callables[&mb.key].clone();
                    let (params, kind) = match &callable {
                        Callable::Fn { params, .. } => (params.clone(), Ctx::Fn),
                        Callable::Action { params, .. } => (params.clone(), Ctx::Action),
                        Callable::Formula { .. } => return Ok(()),
                    };
                    let mut body = this.body(kind);
                    body.owner = mb.owner_ty;
                    let mut types = params.iter();
                    if let Some(sp) = mb.item.self_param {
                        body.has_self = true;
                        body.bind("self", *types.next().expect("self's type"), sp.span);
                    }
                    for (p, ty) in mb.item.params.iter().zip(types) {
                        if body.scopes[0].iter().any(|(n, _)| *n == p.name.text) {
                            return err(
                                p.name.span,
                                format!("parameter {} is declared twice", p.name.text),
                            );
                        }
                        let local = body.bind(&p.name.text, *ty, p.name.span);
                        let op = this.type_expr_opaque(&p.ty, None);
                        if op.is_opaque() {
                            body.local_opaque.insert(local, op);
                        }
                    }
                    body.param_count = body.locals.len();
                    let prev_self = std::mem::replace(&mut this.self_ty, mb.owner_ty);
                    let lowered = match callable {
                        Callable::Fn { id, ret, .. } => {
                            let value = if super::try_op::block_has_try(&mb.item.body) {
                                let body_expr = spock_syntax::ast::Expr {
                                    kind: spock_syntax::ast::ExprKind::Block(mb.item.body.clone()),
                                    span: mb.item.body.span,
                                };
                                this.lower_try_fn_body(&mut body, &body_expr, ret)?
                            } else {
                                this.block(&mut body, &mb.item.body, Some(ret))?
                            };
                            this.check_return(&body, id, &value)?;
                            this.record_constructor(Dependency::Function(id), &body);
                            let function = &mut this.program.fns[id.index()];
                            function.body = value;
                            function.locals = body.locals;
                            Ok(())
                        }
                        Callable::Action { id, ret, .. } => {
                            body.action_return = this.action_result_opaque(id);
                            let step = this.step_block(&mut body, &mb.item.body, ret)?;
                            this.record_constructor(Dependency::Action(id), &body);
                            this.check_action_linearity(
                                id,
                                &mb.key,
                                mb.item.self_param.map(|s| s.mode),
                                &body,
                                &step,
                            )?;
                            let action = &mut this.program.actions[id.index()];
                            action.body = step;
                            action.locals = body.locals;
                            Ok(())
                        }
                        Callable::Formula { .. } => Ok(()),
                    };
                    this.self_ty = prev_self;
                    lowered
                })
            });
            if let Err(e) = res {
                errors.push(e);
            }
        }
        errors
    }

    /// Instantiates a generic free function `fn foo<T..>(..) -> R` for concrete `arg_tys`,
    /// caching by `(key, arg_tys)` and queueing its body onto `pending_mono_bodies`.
    pub(super) fn instantiate_generic_fn(
        &mut self,
        key: &str,
        arg_tys: &[Ty],
        span: Span,
    ) -> R<(FnId, Vec<Ty>, Ty)> {
        let &(item, unit) = self.generic_fns.get(key).expect("generic fn exists");
        if arg_tys.len() != item.type_params.len() {
            return err(
                span,
                format!(
                    "{} takes {} type arguments, not {}",
                    item.name.text,
                    item.type_params.len(),
                    arg_tys.len()
                ),
            );
        }
        let cache_key = (key.to_owned(), arg_tys.to_vec());
        if let Some(mangled) = self.mono_fns.get(&cache_key).cloned()
            && let Some(Callable::Fn { id, params, ret }) = self.callables.get(&mangled).cloned()
        {
            return Ok((id, params, ret));
        }
        self.check_mono_limits(&item.name.text, key, arg_tys, false, span)?;
        let mangled = self.mangle(key, arg_tys);
        let subst: HashMap<String, Ty> = item
            .type_params
            .iter()
            .zip(arg_tys.iter())
            .map(|(p, &t)| (p.text.clone(), t))
            .collect();
        let (params, ret, shape) = self.in_unit(unit, |this| {
            this.with_subst(subst.clone(), |this| {
                let mut params = Vec::with_capacity(item.params.len());
                for p in &item.params {
                    params.push(this.ty(&p.ty)?);
                }
                let ret = this.ty(&item.ret)?;
                Ok((params, ret, this.signature_opacity(&item.params, &item.ret)))
            })
        })?;
        let id = FnId(self.program.fns.len() as u32);
        self.program.fns.push(ir::Function {
            name: mangled.clone(),
            params: params.len() as u32,
            locals: Vec::new(),
            ret,
            body: ir::Expr { kind: ir::ExprKind::Bool(false), ty: ret, span: self.sp(item.span) },
            recursive: false,
            span: self.sp(item.span),
        });
        if shape.has_interface() {
            self.fn_shapes.insert(id, shape);
        }
        if item.is_spec {
            self.spec_fns.insert(id);
        }
        self.callables.insert(mangled.clone(), Callable::Fn { id, params: params.clone(), ret });
        self.mono_fns.insert(cache_key, mangled.clone());
        self.pending_mono_bodies.push(MonoBody { unit, owner_ty: None, key: mangled, item, subst });
        Ok((id, params, ret))
    }

    /// Lowers a call to a generic free function `foo(args..)` or `foo::<T..>(args..)`,
    /// performing bi-directional type inference when type arguments are omitted.
    pub(super) fn call_generic_fn(
        &mut self,
        b: &mut super::Body,
        key: &str,
        explicit_type_args: Option<&[TypeExpr]>,
        args: &[ast::Arg],
        want: Option<Ty>,
        span: Span,
    ) -> R<ir::Expr> {
        let &(item, unit) = self.generic_fns.get(key).expect("generic fn exists");
        if let Some(targs) = explicit_type_args {
            if targs.len() != item.type_params.len() {
                return err(
                    span,
                    format!(
                        "{} takes {} type arguments, not {}",
                        item.name.text,
                        item.type_params.len(),
                        targs.len()
                    ),
                );
            }
            let mut arg_tys = Vec::with_capacity(targs.len());
            for a in targs {
                self.forbid_any_trait_nested(a, &format!("`{}`", item.name.text))?;
                arg_tys.push(self.ty(a)?);
            }
            let (id, params, ret) = self.instantiate_generic_fn(key, &arg_tys, span)?;
            if b.ctx == Ctx::Action && self.spec_fns.contains(&id) {
                return err(
                    span,
                    format!("{} is a `spec fn` and cannot be called in an action", item.name.text),
                );
            }
            let lowered = self.checked_args(
                b,
                args,
                &params,
                &item.name.text,
                span,
                super::Arguments::Function(id),
            )?;
            return Ok(self.mk(ir::ExprKind::Call(id, lowered), ret, span));
        }

        // Inferred call: check positional argument count.
        self.positional(args)?;
        if args.len() != item.params.len() {
            return err(
                span,
                format!(
                    "{} takes {} argument(s), not {}",
                    item.name.text,
                    item.params.len(),
                    args.len()
                ),
            );
        }

        let tparams: HashSet<String> = item.type_params.iter().map(|p| p.text.clone()).collect();
        let mut inferred: HashMap<String, Ty> = HashMap::new();

        // Seed from expected return type `want`, if any.
        if let Some(w) = want {
            self.in_unit(unit, |this| {
                this.unify_type_expr(&item.ret, w, &tparams, &mut inferred, span)
            })?;
        }

        // Two-pass argument lowering: non-closure arguments first so closures receive inferred
        // parameter types (e.g. `map([1, 2], fn(x) { x + 1 })`).
        let mut lowered_args: Vec<Option<ir::Expr>> = vec![None; args.len()];
        let is_deferred = |e: &ast::Expr| matches!(e.kind, ast::ExprKind::Closure { .. });

        for pass in 0..2 {
            for (i, (arg, param)) in args.iter().zip(&item.params).enumerate() {
                if lowered_args[i].is_some() {
                    continue;
                }
                if pass == 0 && is_deferred(&arg.value) {
                    continue;
                }
                // Try resolving the parameter's expected type (or fn-parameter hints) from `inferred`.
                let expr_ir = if let TypeExprKind::Fn { params: fp, ret: fr } = &param.ty.kind {
                    let param_hints: Option<Vec<Ty>> = self
                        .in_unit(unit, |this| {
                            this.with_subst(inferred.clone(), |this| {
                                fp.iter()
                                    .map(|pt| {
                                        if type_expr_has_unbound(pt, &tparams, &inferred) {
                                            Ok(None)
                                        } else {
                                            this.ty(pt).map(Some)
                                        }
                                    })
                                    .collect::<R<Vec<_>>>()
                            })
                        })?
                        .into_iter()
                        .collect();
                    let ret_hint = if type_expr_has_unbound(fr, &tparams, &inferred) {
                        None
                    } else {
                        Some(self.in_unit(unit, |this| {
                            this.with_subst(inferred.clone(), |this| this.ty(fr))
                        })?)
                    };
                    let opacity = self.in_unit(unit, |this| {
                        this.with_subst(inferred.clone(), |this| Ok(this.fn_opacity(fp, fr)))
                    })?;
                    if let ast::ExprKind::Closure { style, params: cp, ret: cr, body: cb } =
                        &arg.value.kind
                    {
                        if *style == ast::ClosureStyle::Pipe {
                            return err(arg.value.span, super::PIPE_CLOSURE_ERR);
                        }
                        self.lower_closure_expr_hints(
                            b,
                            cp,
                            cr.as_ref(),
                            cb,
                            param_hints.as_deref(),
                            ret_hint,
                            Some(&opacity),
                            arg.value.span,
                        )?
                    } else if let Some(ph) = param_hints {
                        self.lower_callable_arg(b, &arg.value, &ph, ret_hint, Some(&opacity))?.0
                    } else {
                        self.expr(b, &arg.value, None)?
                    }
                } else {
                    let arg_want = if type_expr_has_unbound(&param.ty, &tparams, &inferred) {
                        None
                    } else {
                        Some(self.in_unit(unit, |this| {
                            this.with_subst(inferred.clone(), |this| this.ty(&param.ty))
                        })?)
                    };
                    self.expr(b, &arg.value, arg_want)?
                };
                let arg_ty = expr_ir.ty;
                self.in_unit(unit, |this| {
                    this.unify_type_expr(&param.ty, arg_ty, &tparams, &mut inferred, arg.value.span)
                })?;
                lowered_args[i] = Some(expr_ir);
            }
        }

        let mut arg_tys = Vec::with_capacity(item.type_params.len());
        for tp in &item.type_params {
            let Some(&concrete) = inferred.get(&tp.text) else {
                return err(
                    span,
                    format!(
                        "cannot infer type parameter `{}` for `{}`; pass it explicitly with `{}::<..>(..)`",
                        tp.text, item.name.text, item.name.text
                    ),
                );
            };
            arg_tys.push(concrete);
        }

        let (id, params, ret) = self.instantiate_generic_fn(key, &arg_tys, span)?;
        if b.ctx == Ctx::Action && self.spec_fns.contains(&id) {
            return err(
                span,
                format!("{} is a `spec fn` and cannot be called in an action", item.name.text),
            );
        }
        let mut final_args = Vec::with_capacity(args.len());
        for (i, (opt_ir, &expected)) in lowered_args.into_iter().zip(&params).enumerate() {
            let ir_expr = opt_ir.expect("arg lowered");
            self.expect_ty(ir_expr.ty, expected, args[i].value.span)?;
            let expected_shape = self
                .fn_shapes
                .get(&id)
                .and_then(|s| s.params.get(i))
                .unwrap_or(&super::traits::Opaque::None);
            self.check_binding(b, &ir_expr, expected_shape, "argument")?;
            final_args.push(self.coerce_expr(b, ir_expr, expected));
        }
        Ok(self.mk(ir::ExprKind::Call(id, final_args), ret, span))
    }

    /// Instantiates a generic free function as a first-class `fn` value by unifying against
    /// expected parameter types and optional return type.
    pub(super) fn instantiate_generic_fn_as_value(
        &mut self,
        key: &str,
        param_tys: &[Ty],
        ret_hint: Option<Ty>,
        span: Span,
    ) -> R<ir::Expr> {
        let &(item, unit) = self.generic_fns.get(key).expect("generic fn exists");
        if param_tys.len() != item.params.len() {
            return err(
                span,
                format!(
                    "{} takes {} parameter(s), expected {}",
                    item.name.text,
                    item.params.len(),
                    param_tys.len()
                ),
            );
        }
        let tparams: HashSet<String> = item.type_params.iter().map(|p| p.text.clone()).collect();
        let mut inferred: HashMap<String, Ty> = HashMap::new();
        for (p, &pty) in item.params.iter().zip(param_tys.iter()) {
            self.in_unit(unit, |this| {
                this.unify_type_expr(&p.ty, pty, &tparams, &mut inferred, span)
            })?;
        }
        if let Some(rh) = ret_hint {
            self.in_unit(unit, |this| {
                this.unify_type_expr(&item.ret, rh, &tparams, &mut inferred, span)
            })?;
        }
        let mut arg_tys = Vec::with_capacity(item.type_params.len());
        for tp in &item.type_params {
            let Some(&concrete) = inferred.get(&tp.text) else {
                return err(
                    span,
                    format!(
                        "cannot infer type parameter `{}` for `{}`; write `{}::<..>`",
                        tp.text, item.name.text, item.name.text
                    ),
                );
            };
            arg_tys.push(concrete);
        }
        let (id, params, ret) = self.instantiate_generic_fn(key, &arg_tys, span)?;
        Ok(self.lower_fn_ref_expr(id, params, ret, span))
    }

    /// Unifies a syntactic type pattern (which may mention type parameters in `tparams`) against a
    /// concrete IR `Ty`, recording inferred bindings in `inferred`.
    fn unify_type_expr(
        &mut self,
        pat: &TypeExpr,
        concrete: Ty,
        tparams: &HashSet<String>,
        inferred: &mut HashMap<String, Ty>,
        span: Span,
    ) -> R<()> {
        match &pat.kind {
            TypeExprKind::Path(path, args) => {
                if args.is_empty()
                    && path.segments.len() == 1
                    && tparams.contains(&path.segments[0].text)
                {
                    let name = &path.segments[0].text;
                    let widened = self.sibling_ty(concrete);
                    if let Some(&prev) = inferred.get(name) {
                        if prev != widened && !self.compatible(concrete, prev) {
                            if self.compatible(prev, widened) {
                                inferred.insert(name.clone(), widened);
                            } else {
                                return err(
                                    span,
                                    format!(
                                        "type parameter `{name}` matched both {} and {}",
                                        self.show(prev),
                                        self.show(concrete)
                                    ),
                                );
                            }
                        }
                    } else {
                        inferred.insert(name.clone(), widened);
                    }
                    return Ok(());
                }
                if path.segments.len() == 1 {
                    let cname = path.segments[0].text.as_str();
                    match (cname, args.as_slice(), self.program.ty(concrete).clone()) {
                        ("Set", [a], Type::Set(c)) | ("Seq", [a], Type::Seq(c)) => {
                            return self.unify_type_expr(a, c, tparams, inferred, span);
                        }
                        ("Map", [ak, av], Type::Map(ck, cv)) => {
                            self.unify_type_expr(ak, ck, tparams, inferred, span)?;
                            return self.unify_type_expr(av, cv, tparams, inferred, span);
                        }
                        ("Option", [a], Type::Def(id)) => {
                            if let Some(&c) = self.option_inner.get(&id) {
                                return self.unify_type_expr(a, c, tparams, inferred, span);
                            }
                        }
                        ("Result", [ao, ae], Type::Def(id)) => {
                            if let Some(&(co, ce)) = self.result_types.get(&id) {
                                self.unify_type_expr(ao, co, tparams, inferred, span)?;
                                return self.unify_type_expr(ae, ce, tparams, inferred, span);
                            }
                        }
                        _ => {}
                    }
                }
                if !args.is_empty()
                    && let Type::Def(id) = *self.program.ty(concrete)
                    && let Some((_, cargs)) = self.mono_origin.get(&id).cloned()
                    && cargs.len() == args.len()
                {
                    for (a, c) in args.iter().zip(cargs) {
                        self.unify_type_expr(a, c, tparams, inferred, span)?;
                    }
                }
                Ok(())
            }
            TypeExprKind::Tuple(ps) => {
                if let Type::Tuple(cs) = self.program.ty(concrete).clone()
                    && ps.len() == cs.len()
                {
                    for (p, c) in ps.iter().zip(cs) {
                        self.unify_type_expr(p, c, tparams, inferred, span)?;
                    }
                }
                Ok(())
            }
            TypeExprKind::Fn { params, ret } => {
                if let Some(idx) = self.fn_type_index(concrete) {
                    let sig = self.fn_types[idx].sig.clone();
                    if sig.params.len() == params.len() {
                        for (p, c) in params.iter().zip(sig.params) {
                            self.unify_type_expr(p, c, tparams, inferred, span)?;
                        }
                        self.unify_type_expr(ret, sig.ret, tparams, inferred, span)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

fn type_expr_has_unbound(
    te: &TypeExpr,
    tparams: &HashSet<String>,
    inferred: &HashMap<String, Ty>,
) -> bool {
    match &te.kind {
        TypeExprKind::Path(path, args) => {
            if args.is_empty()
                && path.segments.len() == 1
                && tparams.contains(&path.segments[0].text)
            {
                return !inferred.contains_key(&path.segments[0].text);
            }
            args.iter().any(|a| type_expr_has_unbound(a, tparams, inferred))
        }
        TypeExprKind::Tuple(ps) => ps.iter().any(|p| type_expr_has_unbound(p, tparams, inferred)),
        TypeExprKind::Fn { params, ret } => {
            params.iter().any(|p| type_expr_has_unbound(p, tparams, inferred))
                || type_expr_has_unbound(ret, tparams, inferred)
        }
        _ => false,
    }
}
