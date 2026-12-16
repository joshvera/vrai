//! Hygiene for the effect rewrite. The effect checks and the handler substitution
//! ([`super::visit::Subst`]) match type names by their text, before names are resolved. A type
//! parameter that spells a trait, interface or struct name of the file (`struct Cell<Net> {
//! v: Net }` beside `trait Net`) would be read as that item and captured. [`rename_bound`]
//! renames such parameters apart first, so that after it every single-segment type name that
//! spells an item's name means that item, and matching by text is substitution that respects
//! scope.
//!
//! The fresh name is the parameter's name with a prime, `Net'`: no identifier contains `'`, so
//! it captures nothing and nothing captures it. Lowering binds a type parameter before it looks
//! up items, and instantiates it away, so the renaming changes no lowered program.

use std::collections::{HashMap, HashSet};

use spock_syntax::ast::{File, Ident, Item, TypeDef};

use super::visit::Subst;

/// `file` with each type parameter that spells the name of one of its items renamed apart, or
/// `None` when no parameter does.
pub(super) fn rename_bound(file: &File) -> Option<File> {
    let items: HashSet<&str> = file.items.iter().filter_map(type_name).collect();
    let clashes = |ps: &[Ident]| ps.iter().any(|p| items.contains(p.text.as_str()));
    if !file.items.iter().any(|item| type_params(item).is_some_and(clashes)) {
        return None;
    }
    let mut out = file.clone();
    for item in &mut out.items {
        let Some(ps) = type_params(item) else { continue };
        let map: HashMap<String, String> = ps
            .iter()
            .filter(|p| items.contains(p.text.as_str()))
            .map(|p| (p.text.clone(), fresh(&p.text)))
            .collect();
        if map.is_empty() {
            continue;
        }
        rename(item, &map);
    }
    Some(out)
}

/// The name a parameter spelled `name` is renamed to.
pub(super) fn fresh(name: &str) -> String {
    format!("{name}'")
}

/// The name an item declares in the namespace of types and traits.
fn type_name(item: &Item) -> Option<&str> {
    match item {
        Item::Struct(s) => Some(&s.name.text),
        Item::Type(t) => Some(&t.name.text),
        Item::Trait(t) => Some(&t.name.text),
        Item::Interface(i) => Some(&i.name.text),
        Item::Impl(_)
        | Item::Fn(_)
        | Item::Const(_)
        | Item::Use(_)
        | Item::Spec(_)
        | Item::Test(_)
        | Item::Model(_) => None,
    }
}

/// The type parameters `item` binds, if it can bind any.
fn type_params(item: &Item) -> Option<&[Ident]> {
    match item {
        Item::Struct(s) => Some(&s.type_params),
        Item::Type(t) => Some(&t.type_params),
        Item::Trait(t) => Some(&t.type_params),
        Item::Impl(i) => Some(&i.type_params),
        Item::Fn(f) => Some(&f.type_params),
        Item::Interface(_)
        | Item::Const(_)
        | Item::Use(_)
        | Item::Spec(_)
        | Item::Test(_)
        | Item::Model(_) => None,
    }
}

/// Renames by `map` the parameters `item` binds, and every use of them in it.
fn rename(item: &mut Item, map: &HashMap<String, String>) {
    let subst = Subst { map, unwrap_any: false };
    let binders = match item {
        Item::Struct(s) => &mut s.type_params,
        Item::Trait(t) => &mut t.type_params,
        Item::Impl(i) => {
            i.trait_args.iter_mut().chain(&mut i.ty_args).for_each(|t| subst.ty(t));
            &mut i.type_params
        }
        Item::Type(t) => {
            match &mut t.def {
                TypeDef::Atoms => {}
                TypeDef::Alias(ty) => subst.ty(ty),
                TypeDef::Variant(ctors) => {
                    for c in ctors {
                        subst.payload(&mut c.payload);
                    }
                }
            }
            &mut t.type_params
        }
        Item::Fn(f) => &mut f.type_params,
        Item::Interface(_)
        | Item::Const(_)
        | Item::Use(_)
        | Item::Spec(_)
        | Item::Test(_)
        | Item::Model(_) => return,
    };
    for p in binders.iter_mut() {
        if let Some(to) = map.get(&p.text) {
            p.text = to.clone();
        }
    }
    subst.item(item);
}
