//! Impls of pure traits (`crate::pure`) after the desugar has made them inherent: impls on
//! built-in types and aliases (`impl Bool`, `impl<T> Option<T>`, `impl<K, V> Map<K, V>`, `impl
//! Ts` for `type Ts = 0..=2;`), stamped out per receiver type on first use, and the bounds of
//! generic impls (`impl<T: Crdt> Lww<T>`), which decide whether an impl applies to an instance.

use std::collections::HashMap;

use spock_ir::{self as ir, Ty};
use spock_syntax::{
    Span,
    ast::{self, TypeExpr, TypeExprKind},
};

use super::{Arguments, Body, Callable, Lowerer, R, generics::MonoBody};

/// Built-in type names an impl may name.
const BUILTINS: [&str; 7] = ["Bool", "Int", "Nat", "Option", "Set", "Seq", "Map"];

impl<'a> Lowerer<'a> {
    /// Whether `i` is an inherent impl on a built-in type or on a type alias, which lowering
    /// stamps out per receiver type ([`Self::pure_method`]) instead of naming a struct.
    pub(super) fn builtin_head(&self, i: &ast::ImplItem) -> bool {
        i.trait_path.is_none()
            && (BUILTINS.contains(&i.ty.text.as_str())
                || matches!(self.types.get(&self.q(&i.ty.text)), Some(super::TypeName::Alias(..))))
    }

    /// `recv.name(args)` through an impl of a built-in type or an alias whose type is `recv`'s,
    /// or `None` when there is none. An impl whose bounds the receiver doesn't meet doesn't
    /// apply; `missed` then says why, for the error.
    pub(super) fn pure_method(
        &mut self,
        b: &mut Body,
        recv: ir::Expr,
        method: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
    ) -> R<Result<ir::Expr, (ir::Expr, Option<String>)>> {
        let name = method.text.as_str();
        let key = format!("{}::{name}", self.show(recv.ty));
        if !self.callables.contains_key(&key) {
            let mut missed = None;
            let impls = self.builtin_impls.clone();
            let mut found = false;
            for (unit, imp) in impls {
                if !imp.items.iter().any(|f| f.name.text == name) {
                    continue;
                }
                let Some(subst) = self.match_impl_head(unit, imp, recv.ty)? else { continue };
                if let Some(why) = self.unmet_bound(unit, imp, &subst)? {
                    missed = Some(why);
                    continue;
                }
                self.stamp_impl(unit, imp, recv.ty, subst)?;
                found = true;
                break;
            }
            if !found {
                return Ok(Err((recv, missed)));
            }
        }
        match self.callables.get(&key).cloned() {
            Some(Callable::Fn { id, params, ret }) if params.first() == Some(&recv.ty) => {
                let lowered =
                    self.method_args(b, recv, args, &params, &key, span, Arguments::Function(id))?;
                Ok(Ok(self.mk(ir::ExprKind::Call(id, lowered), ret, span)))
            }
            _ => Ok(Err((recv, None))),
        }
    }

    /// Declares `imp`'s methods for `owner` and queues their bodies.
    fn stamp_impl(
        &mut self,
        unit: usize,
        imp: &'a ast::ImplItem,
        owner: Ty,
        subst: HashMap<String, Ty>,
    ) -> R<()> {
        let owner_name = self.show(owner);
        self.in_unit(unit, |this| {
            this.with_subst(subst.clone(), |this| {
                let prev_self = this.self_ty.replace(owner);
                let res = (|| {
                    for f in &imp.items {
                        let key = format!("{owner_name}::{}", f.name.text);
                        if this.callables.contains_key(&key) {
                            return super::err(f.name.span, format!("{key} is defined twice"));
                        }
                        this.declare_mono_callable(key.clone(), owner, None, f)?;
                        this.pending_mono_bodies.push(MonoBody {
                            unit,
                            owner_ty: Some(owner),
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
        })
    }

    /// Binds `imp`'s type parameters so that its type is `ty`, or `None` if it isn't.
    pub(super) fn match_impl_head(
        &mut self,
        unit: usize,
        imp: &ast::ImplItem,
        ty: Ty,
    ) -> R<Option<HashMap<String, Ty>>> {
        let head = TypeExpr {
            kind: TypeExprKind::Path(
                ast::Path { segments: vec![imp.ty.clone()], span: imp.ty.span },
                imp.ty_args.clone(),
            ),
            span: imp.ty.span,
        };
        self.match_type_args(&imp.type_params, &[head], &[ty], unit)
    }

    /// Why `imp` doesn't apply under `subst`: the first bound `T: P` with no impl of `P` for
    /// `T`'s type, or `None` when all hold.
    pub(super) fn unmet_bound(
        &mut self,
        unit: usize,
        imp: &ast::ImplItem,
        subst: &HashMap<String, Ty>,
    ) -> R<Option<String>> {
        for b in &imp.bounds {
            let Some(&ty) = subst.get(&b.param.text) else { continue };
            for tr in &b.traits {
                if !self.implements(ty, &tr.text(), 0)? {
                    let head = super::super::pure::ty_text(&TypeExpr {
                        kind: TypeExprKind::Path(
                            ast::Path { segments: vec![imp.ty.clone()], span: imp.ty.span },
                            imp.ty_args.clone(),
                        ),
                        span: imp.ty.span,
                    });
                    let _ = unit;
                    return Ok(Some(format!(
                        "the impl for {head} needs {}: {}, and {} has no impl of {}",
                        b.param.text,
                        tr.text(),
                        self.show(ty),
                        tr.text()
                    )));
                }
            }
        }
        Ok(None)
    }

    /// Whether `ty` has an impl of the pure trait `tr` whose bounds it meets.
    fn implements(&mut self, ty: Ty, tr: &str, depth: usize) -> R<bool> {
        if depth > 32 {
            return Ok(false);
        }
        let impls: Vec<&'a ast::ImplItem> =
            self.pure_impls.iter().filter(|p| p.trait_name == tr).map(|p| &p.item).collect();
        for imp in impls {
            // Pure traits and their impls live in the entry file: unit 0.
            let Some(subst) = self.match_impl_head(0, imp, ty)? else { continue };
            let mut ok = true;
            for b in &imp.bounds {
                let Some(&t) = subst.get(&b.param.text) else { continue };
                for bt in &b.traits {
                    if !self.implements(t, &bt.text(), depth + 1)? {
                        ok = false;
                    }
                }
            }
            if ok {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
