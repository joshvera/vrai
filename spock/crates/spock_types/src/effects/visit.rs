//! Walking and rewriting the syntax tree: every expression of a body, and the substitution of
//! handlers for interfaces.

use std::collections::HashMap;

use spock_syntax::ast::{
    AnyBody, Binder, Block, Domain, Expr, ExprKind, File, FnItem, Item, Path, Payload, Stmt,
    TypeExpr, TypeExprKind,
};

/// Calls `f` on `e` and every expression inside it, outermost first.
pub(super) fn visit_expr<'f>(e: &'f Expr, f: &mut impl FnMut(&'f Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Path(_)
        | ExprKind::GenericPath { .. }
        | ExprKind::SelfValue
        | ExprKind::Hole => {}
        ExprKind::Tuple(xs) | ExprKind::Set(xs) | ExprKind::Seq(xs) => {
            xs.iter().for_each(|x| visit_expr(x, f))
        }
        ExprKind::SetOf { value, binders, filter } | ExprKind::SeqOf { value, binders, filter } => {
            visit_binders(binders, f);
            visit_expr(value, f);
            if let Some(x) = filter {
                visit_expr(x, f);
            }
        }
        ExprKind::Map(kvs) => {
            for (k, v) in kvs {
                visit_expr(k, f);
                visit_expr(v, f);
            }
        }
        ExprKind::MapOf { key, value, binders } => {
            visit_binders(binders, f);
            visit_expr(key, f);
            visit_expr(value, f);
        }
        ExprKind::Struct { fields, base, .. } => {
            for (_, v) in fields {
                if let Some(v) = v {
                    visit_expr(v, f);
                }
            }
            if let Some(b) = base {
                visit_expr(b, f);
            }
        }
        ExprKind::Call { callee, args } => {
            visit_expr(callee, f);
            args.iter().for_each(|a| visit_expr(&a.value, f));
        }
        ExprKind::Method { receiver, args, .. } => {
            visit_expr(receiver, f);
            args.iter().for_each(|a| visit_expr(&a.value, f));
        }
        ExprKind::Field { base, .. } | ExprKind::Component { base, .. } => visit_expr(base, f),
        ExprKind::Index { base, index } => {
            visit_expr(base, f);
            visit_expr(index, f);
        }
        ExprKind::Try(operand) | ExprKind::Unary { operand, .. } => visit_expr(operand, f),
        ExprKind::Binary { lhs, rhs, .. } => {
            visit_expr(lhs, f);
            visit_expr(rhs, f);
        }
        ExprKind::Range { lo, hi, .. } => {
            visit_expr(lo, f);
            visit_expr(hi, f);
        }
        ExprKind::If { cond, then, otherwise } => {
            visit_expr(cond, f);
            visit_block(then, f);
            if let Some(o) = otherwise {
                visit_expr(o, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            visit_expr(scrutinee, f);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    visit_expr(guard, f);
                }
                visit_expr(&arm.body, f);
            }
        }
        ExprKind::Block(b) | ExprKind::Within { body: b, .. } => visit_block(b, f),
        ExprKind::Quant { binders, body, .. } => {
            visit_binders(binders, f);
            visit_block(body, f);
        }
        ExprKind::Any { binders, body } => {
            visit_binders(binders, f);
            match body {
                AnyBody::Arms(xs) => xs.iter().for_each(|x| visit_expr(x, f)),
                AnyBody::Block(b) => visit_block(b, f),
            }
        }
        ExprKind::Random { set, outcome, .. } => {
            visit_expr(set, f);
            visit_block(outcome, f);
        }
        ExprKind::Closure { body, .. } => visit_expr(body, f),
    }
}

pub(super) fn visit_binders<'f>(binders: &'f [Binder], f: &mut impl FnMut(&'f Expr)) {
    for b in binders {
        if let Domain::In(x) = &b.domain {
            visit_expr(x, f);
        }
    }
}

pub(super) fn visit_block<'f>(b: &'f Block, f: &mut impl FnMut(&'f Expr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::RequireLet { value, .. } => visit_expr(value, f),
            Stmt::Require { cond, .. } => visit_expr(cond, f),
        }
    }
    visit_expr(&b.tail, f);
}

/// Replaces interface names by handler names, in types and in `Net::new` paths.
pub(super) struct Subst<'m> {
    pub(super) map: &'m HashMap<String, String>,
    /// Also reads `any T` as `T` for each trait `T` of `map` (see [`super::traits::lift`]).
    pub(super) unwrap_any: bool,
}

impl Subst<'_> {
    pub(super) fn file(&self, file: &mut File) {
        file.items.iter_mut().for_each(|item| self.item(item));
    }

    /// Substitutes in the types and bodies of `item`, a type declaration's definition aside.
    pub(super) fn item(&self, item: &mut Item) {
        match item {
            Item::Struct(s) => {
                for f in &mut s.fields {
                    self.ty(&mut f.ty);
                }
                for d in &mut s.derived {
                    self.func(d);
                }
            }
            Item::Impl(i) => i.items.iter_mut().for_each(|f| self.func(f)),
            Item::Trait(t) => {
                for m in &mut t.items {
                    m.params.iter_mut().for_each(|p| self.ty(&mut p.ty));
                    self.ty(&mut m.ret);
                }
            }
            Item::Fn(f) => self.func(f),
            Item::Const(c) => self.ty(&mut c.ty),
            Item::Type(_)
            | Item::Use(_)
            | Item::Spec(_)
            | Item::Model(_)
            | Item::Interface(_)
            | Item::Test(_) => {}
        }
    }

    fn func(&self, f: &mut FnItem) {
        for p in &mut f.params {
            self.ty(&mut p.ty);
        }
        self.ty(&mut f.ret);
        self.block(&mut f.body);
    }

    pub(super) fn ty(&self, t: &mut TypeExpr) {
        match &mut t.kind {
            TypeExprKind::Path(p, args) => {
                if args.is_empty() && p.segments.len() == 1 {
                    self.path_head(p);
                }
                args.iter_mut().for_each(|a| self.ty(a));
            }
            TypeExprKind::AnyTrait(p, ts)
                if self.unwrap_any
                    && ts.is_empty()
                    && p.segments.len() == 1
                    && self.map.contains_key(&p.segments[0].text) =>
            {
                let mut p = p.clone();
                self.path_head(&mut p);
                t.kind = TypeExprKind::Path(p, Vec::new());
            }
            // A trait is not an interface: only its arguments can name one.
            TypeExprKind::AnyTrait(_, ts) | TypeExprKind::Tuple(ts) => {
                ts.iter_mut().for_each(|a| self.ty(a))
            }
            TypeExprKind::Fn { params, ret } => {
                params.iter_mut().chain([ret.as_mut()]).for_each(|a| self.ty(a))
            }
            TypeExprKind::Range { .. } => {}
        }
    }

    /// Substitutes in the types of a constructor's payload.
    pub(super) fn payload(&self, p: &mut Payload) {
        match p {
            Payload::None => {}
            Payload::Positional(ts) => ts.iter_mut().for_each(|t| self.ty(t)),
            Payload::Named(fs) => fs.iter_mut().for_each(|f| self.ty(&mut f.ty)),
        }
    }

    fn path_head(&self, p: &mut Path) {
        if let Some(h) = self.map.get(&p.segments[0].text) {
            p.segments[0].text = h.clone();
        }
    }

    fn block(&self, b: &mut Block) {
        for s in &mut b.stmts {
            match s {
                Stmt::Let { ty, value, .. } => {
                    if let Some(t) = ty {
                        self.ty(t);
                    }
                    self.expr(value);
                }
                Stmt::RequireLet { value, .. } => self.expr(value),
                Stmt::Require { cond, .. } => self.expr(cond),
            }
        }
        self.expr(&mut b.tail);
    }

    fn expr(&self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Path(p) if p.segments.len() == 2 => self.path_head(p),
            ExprKind::GenericPath { path, type_args, member } => {
                if path.segments.len() == 1 && member.is_some() {
                    self.path_head(path);
                }
                type_args.iter_mut().for_each(|t| self.ty(t));
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Path(_)
            | ExprKind::SelfValue
            | ExprKind::Hole => {}
            ExprKind::Tuple(xs) | ExprKind::Set(xs) | ExprKind::Seq(xs) => {
                xs.iter_mut().for_each(|x| self.expr(x))
            }
            ExprKind::SetOf { value, binders, filter }
            | ExprKind::SeqOf { value, binders, filter } => {
                self.binders(binders);
                self.expr(value);
                if let Some(x) = filter {
                    self.expr(x);
                }
            }
            ExprKind::Map(kvs) => {
                for (k, v) in kvs {
                    self.expr(k);
                    self.expr(v);
                }
            }
            ExprKind::MapOf { key, value, binders } => {
                self.binders(binders);
                self.expr(key);
                self.expr(value);
            }
            ExprKind::Struct { fields, base, .. } => {
                for (_, v) in fields {
                    if let Some(v) = v {
                        self.expr(v);
                    }
                }
                if let Some(b) = base {
                    self.expr(b);
                }
            }
            ExprKind::Call { callee, args } => {
                self.expr(callee);
                args.iter_mut().for_each(|a| self.expr(&mut a.value));
            }
            ExprKind::Method { receiver, args, .. } => {
                self.expr(receiver);
                args.iter_mut().for_each(|a| self.expr(&mut a.value));
            }
            ExprKind::Field { base, .. } | ExprKind::Component { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Try(operand) | ExprKind::Unary { operand, .. } => self.expr(operand),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::Range { lo, hi, .. } => {
                self.expr(lo);
                self.expr(hi);
            }
            ExprKind::If { cond, then, otherwise } => {
                self.expr(cond);
                self.block(then);
                if let Some(o) = otherwise {
                    self.expr(o);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    if let Some(guard) = &mut arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&mut arm.body);
                }
            }
            ExprKind::Block(b) | ExprKind::Within { body: b, .. } => self.block(b),
            ExprKind::Quant { binders, body, .. } => {
                self.binders(binders);
                self.block(body);
            }
            ExprKind::Any { binders, body } => {
                self.binders(binders);
                match body {
                    AnyBody::Arms(xs) => xs.iter_mut().for_each(|x| self.expr(x)),
                    AnyBody::Block(b) => self.block(b),
                }
            }
            ExprKind::Random { set, outcome, .. } => {
                self.expr(set);
                self.block(outcome);
            }
            ExprKind::Closure { params, ret, body, .. } => {
                params
                    .iter_mut()
                    .filter_map(|p| p.ty.as_mut())
                    .chain(ret)
                    .for_each(|ty| self.ty(ty));
                self.expr(body);
            }
        }
    }

    fn binders(&self, binders: &mut [Binder]) {
        for b in binders {
            match &mut b.domain {
                Domain::In(x) => self.expr(x),
                Domain::Type(t) => self.ty(t),
            }
        }
    }
}
