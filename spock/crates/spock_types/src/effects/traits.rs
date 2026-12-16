//! Lift only local, non-generic `effect` declarations. Generic and imported effects
//! are marked by `Lowerer::trait_effects` after binding. Plain traits stay opaque.

use std::collections::{HashMap, HashSet};

use spock_syntax::ast::{
    File, InterfaceItem, Item, OpDecl, SelfMode, TraitKeyword, TypeExpr, TypeExprKind,
};

use super::visit::Subst;

/// `file` with its effect traits read as interfaces, or `None` when it declares none.
pub fn lift(file: &File) -> Option<File> {
    let effects: Vec<&str> = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Trait(t) if t.keyword == TraitKeyword::Effect && t.type_params.is_empty() => {
                Some(t.name.text.as_str())
            }
            _ => None,
        })
        .collect();
    if effects.is_empty() {
        return None;
    }
    // Rename type parameters apart from the items they spell, so that the substitutions
    // below and in `resolve`, which match names by text, capture none of them.
    let renamed = super::hygiene::rename_bound(file);
    let file = renamed.as_ref().unwrap_or(file);
    let map: HashMap<String, String> =
        effects.iter().map(|t| (t.to_string(), t.to_string())).collect();
    let mut out = file.clone();
    for item in &mut out.items {
        match item {
            Item::Trait(t) if t.keyword == TraitKeyword::Effect && t.type_params.is_empty() => {
                let name = t.name.clone();
                let own = |ty: &TypeExpr| {
                    let mut ty = ty.clone();
                    self_to(&mut ty, &name.text);
                    ty
                };
                let ops = t
                    .items
                    .iter()
                    .map(|m| OpDecl {
                        name: m.name.clone(),
                        self_param: m.self_param.map(|s| s.span),
                        read: m.self_param.is_some_and(|s| s.mode == SelfMode::Borrow),
                        spec: m.is_spec,
                        kind: m.kind,
                        params: m
                            .params
                            .iter()
                            .map(|p| {
                                let mut p = p.clone();
                                p.ty = own(&p.ty);
                                p
                            })
                            .collect(),
                        ret: own(&m.ret),
                        span: m.span,
                    })
                    .collect();
                *item = Item::Interface(InterfaceItem { name, ops, span: t.span });
            }
            Item::Impl(i)
                if i.trait_args.is_empty()
                    && i.trait_path
                        .as_ref()
                        .is_some_and(|p| p.segments.len() == 1 && map.contains_key(&p.text())) =>
            {
                i.trait_path = None;
            }
            _ => {}
        }
    }
    Subst { map: &map, unwrap_any: true }.file(&mut out);
    Some(out)
}

/// The structs `file` writes an implementation of one of `traits` for (`impl Net for Bag`).
pub(super) fn implementations(file: &File, traits: &HashSet<String>) -> HashSet<String> {
    file.items
        .iter()
        .filter_map(|item| match item {
            Item::Impl(i) if i.trait_path.as_ref().is_some_and(|p| traits.contains(&p.text())) => {
                Some(i.ty.text.clone())
            }
            _ => None,
        })
        .collect()
}

/// Replaces `Self` in a trait method's signature by the trait's name.
pub(super) fn self_to(t: &mut TypeExpr, name: &str) {
    match &mut t.kind {
        TypeExprKind::Path(p, args) => {
            if args.is_empty() && p.segments.len() == 1 && p.segments[0].text == "Self" {
                p.segments[0].text = name.to_owned();
            }
            args.iter_mut().for_each(|a| self_to(a, name));
        }
        TypeExprKind::AnyTrait(_, ts) | TypeExprKind::Tuple(ts) => {
            ts.iter_mut().for_each(|a| self_to(a, name))
        }
        TypeExprKind::Fn { params, ret } => {
            params.iter_mut().chain([ret.as_mut()]).for_each(|a| self_to(a, name))
        }
        TypeExprKind::Range { .. } => {}
    }
}
