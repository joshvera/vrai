//! The names a file's models reach: what the type rules of the effect checks look at.
//!
//! A declaration no model reaches is in no behaviour, so a carrier or an interface type named
//! only there is not refused (F0014 rev 2.12). Names are collected without resolution, by
//! text: a name that two items share reaches both, which only makes the checks stricter. The
//! typed check on the lowered program ([`super::typed`]) sees only what lowering reaches and
//! fails closed, so a name this misses is still checked there.

use std::collections::HashSet;

use spock_syntax::ast::{
    Block, Expr, ExprKind, File, FnItem, Item, ModelEntry, Payload, Stmt, TypeDef, TypeExpr,
    TypeExprKind,
};

use super::visit::{visit_block, visit_expr};

/// Every name a model or spec of `file` mentions, and every name the items so named mention,
/// to a fixed point.
pub(super) fn reached(file: &File) -> HashSet<&str> {
    let mut out: HashSet<&str> = HashSet::new();
    for item in &file.items {
        let entries = match item {
            Item::Model(m) => &m.entries,
            Item::Spec(s) => &s.entries,
            _ => continue,
        };
        for entry in entries {
            match entry {
                ModelEntry::Set { value, .. } | ModelEntry::Const { value, .. } => {
                    expr_names(value, &mut out)
                }
                ModelEntry::Spec { spec, .. } => {
                    out.extend(spec.segments.iter().map(|s| s.text.as_str()))
                }
                ModelEntry::Refines { refinements, .. } => {
                    for r in refinements {
                        out.extend(r.spec.segments.iter().map(|s| s.text.as_str()));
                        out.extend(r.map.segments.iter().map(|s| s.text.as_str()));
                    }
                }
                ModelEntry::Type { ty, ty_args, target, .. } => {
                    out.extend(ty.segments.iter().map(|s| s.text.as_str()));
                    ty_args.iter().for_each(|a| type_names(a, &mut out));
                    type_names(target, &mut out);
                }
                ModelEntry::Atoms { ty, .. } => {
                    out.insert(ty.text.as_str());
                }
            }
        }
    }
    let mut done: HashSet<*const Item> = HashSet::new();
    loop {
        let before = out.len();
        for item in &file.items {
            let name = match item {
                Item::Struct(s) => s.name.text.as_str(),
                Item::Type(t) => t.name.text.as_str(),
                Item::Const(c) => c.name.text.as_str(),
                Item::Fn(f) => f.name.text.as_str(),
                Item::Impl(i) => {
                    for f in &i.items {
                        if out.contains(f.name.text.as_str()) {
                            out.insert(i.ty.text.as_str());
                            fn_names(f, &mut out);
                        }
                    }
                    continue;
                }
                _ => continue,
            };
            if !out.contains(name) || !done.insert(item as *const Item) {
                continue;
            }
            match item {
                Item::Struct(s) => {
                    s.fields.iter().for_each(|f| type_names(&f.ty, &mut out));
                    s.derived.iter().for_each(|f| fn_names(f, &mut out));
                }
                Item::Type(t) => match &t.def {
                    TypeDef::Atoms => {}
                    TypeDef::Alias(ty) => type_names(ty, &mut out),
                    TypeDef::Variant(ctors) => {
                        for c in ctors {
                            match &c.payload {
                                Payload::None => {}
                                Payload::Positional(ts) => {
                                    ts.iter().for_each(|t| type_names(t, &mut out))
                                }
                                Payload::Named(fs) => {
                                    fs.iter().for_each(|f| type_names(&f.ty, &mut out))
                                }
                            }
                        }
                    }
                },
                Item::Const(c) => {
                    type_names(&c.ty, &mut out);
                    if let Some(v) = &c.value {
                        expr_names(v, &mut out);
                    }
                }
                Item::Fn(f) => fn_names(f, &mut out),
                _ => {}
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

fn fn_names<'f>(f: &'f FnItem, out: &mut HashSet<&'f str>) {
    f.params.iter().for_each(|p| type_names(&p.ty, out));
    type_names(&f.ret, out);
    block_names(&f.body, out);
}

fn block_names<'f>(b: &'f Block, out: &mut HashSet<&'f str>) {
    for s in &b.stmts {
        if let Stmt::Let { ty: Some(t), .. } = s {
            type_names(t, out);
        }
    }
    visit_block(b, &mut |e| expr_name(e, out));
}

fn expr_names<'f>(e: &'f Expr, out: &mut HashSet<&'f str>) {
    visit_expr(e, &mut |x| expr_name(x, out));
}

fn expr_name<'f>(e: &'f Expr, out: &mut HashSet<&'f str>) {
    match &e.kind {
        ExprKind::Path(p) | ExprKind::Struct { path: p, .. } => {
            out.extend(p.segments.iter().map(|s| s.text.as_str()))
        }
        ExprKind::Method { method, .. } => {
            out.insert(method.text.as_str());
        }
        _ => {}
    }
}

fn type_names<'f>(t: &'f TypeExpr, out: &mut HashSet<&'f str>) {
    match &t.kind {
        TypeExprKind::Path(p, args) | TypeExprKind::AnyTrait(p, args) => {
            out.extend(p.segments.iter().map(|s| s.text.as_str()));
            args.iter().for_each(|a| type_names(a, out));
        }
        TypeExprKind::Tuple(ts) => ts.iter().for_each(|a| type_names(a, out)),
        TypeExprKind::Fn { params, ret } => {
            params.iter().for_each(|a| type_names(a, out));
            type_names(ret, out);
        }
        TypeExprKind::Range { lo, hi, .. } => {
            expr_names(lo, out);
            expr_names(hi, out);
        }
    }
}
