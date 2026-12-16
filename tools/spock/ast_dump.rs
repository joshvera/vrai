//! Dev-only (lives in vrai-lang/vrai tools/spock, copied in by CI): each
//! `.spock` file's syntax tree, as `spock_syntax::parse` returns it, written as JSON for the
//! Lean decoder (`formal/Pipeline/Pipeline/Surface/Decode.lean`). The tree is the parser's:
//! names are unresolved and nothing is typed. Spans are dropped. Enums are tagged as serde
//! tags them (`{"Tag": payload}`, or `"Tag"` without a payload); an identifier is a string
//! and a path the list of its segments.
//!
//! usage: ast_dump OUT_DIR SPEC...
use serde_json::{Value as J, json};
use spock_syntax::ast::*;

fn id(i: &Ident) -> J {
    J::String(i.text.clone())
}

fn path(p: &Path) -> J {
    J::Array(p.segments.iter().map(id).collect())
}

fn list<T>(xs: &[T], f: impl Fn(&T) -> J) -> J {
    J::Array(xs.iter().map(f).collect())
}

fn opt<T>(x: &Option<T>, f: impl Fn(&T) -> J) -> J {
    x.as_ref().map_or(J::Null, f)
}

fn ty(t: &TypeExpr) -> J {
    match &t.kind {
        TypeExprKind::Path(p, args) => json!({"Path": [path(p), list(args, ty)]}),
        TypeExprKind::Tuple(ts) => json!({"Tuple": list(ts, ty)}),
        TypeExprKind::AnyTrait(..) => json!({"Unsupported": "any Trait"}),
        TypeExprKind::Fn { .. } => json!({"Unsupported": "function type"}),
        TypeExprKind::Range { lo, hi, inclusive } => {
            json!({"Range": {"lo": expr(lo), "hi": expr(hi), "inclusive": inclusive}})
        }
    }
}

fn pattern(p: &Pattern) -> J {
    match &p.kind {
        PatternKind::Wild => json!("Wild"),
        PatternKind::Path(q) => json!({"Path": path(q)}),
        PatternKind::Int(n) => json!({"Int": n}),
        PatternKind::Float(_) => json!({"Unsupported": "float literal"}),
        PatternKind::Char(_) => json!({"Unsupported": "char literal"}),
        PatternKind::Str(_) => json!({"Unsupported": "string literal"}),
        PatternKind::BitVec(s) => json!({"BitVec": s}),
        PatternKind::Bool(b) => json!({"Bool": b}),
        PatternKind::Positional(q, ps) => json!({"Positional": [path(q), list(ps, pattern)]}),
        PatternKind::Named { path: q, fields, rest } => json!({"Named": {
            "path": path(q),
            "fields": list(fields, |(n, p)| json!([id(n), opt(p, pattern)])),
            "rest": rest}}),
        PatternKind::Tuple(ps) => json!({"Tuple": list(ps, pattern)}),
        PatternKind::Or(ps) => json!({"Or": list(ps, pattern)}),
    }
}

fn binder(b: &Binder) -> J {
    let domain = match &b.domain {
        Domain::In(e) => json!({"In": expr(e)}),
        Domain::Type(t) => json!({"Type": ty(t)}),
    };
    json!({"pattern": pattern(&b.pattern), "domain": domain})
}

fn stmt(s: &Stmt) -> J {
    match s {
        Stmt::Let { pattern: p, ty: t, value, .. } => {
            json!({"Let": {"pattern": pattern(p), "ty": opt(t, ty), "value": expr(value)}})
        }
        Stmt::Require { cond, .. } => json!({"Require": expr(cond)}),
        Stmt::RequireLet { pattern: p, value, .. } => {
            json!({"RequireLet": {"pattern": pattern(p), "value": expr(value)}})
        }
    }
}

fn block(b: &Block) -> J {
    json!({"stmts": list(&b.stmts, stmt), "tail": expr(&b.tail)})
}

fn arg(a: &Arg) -> J {
    json!({"name": opt(&a.name, id), "value": expr(&a.value)})
}

fn param(p: &Param) -> J {
    json!({"name": id(&p.name), "ty": ty(&p.ty)})
}

fn quant(q: Quant) -> &'static str {
    match q {
        Quant::All => "All",
        Quant::Exists => "Exists",
        Quant::Choose => "Choose",
        Quant::Sum => "Sum",
    }
}

fn binary_op(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Implies => "Implies",
        BinaryOp::Or => "Or",
        BinaryOp::And => "And",
        BinaryOp::Eq => "Eq",
        BinaryOp::Ne => "Ne",
        BinaryOp::Lt => "Lt",
        BinaryOp::Le => "Le",
        BinaryOp::Gt => "Gt",
        BinaryOp::Ge => "Ge",
        BinaryOp::In => "In",
        BinaryOp::Union => "Union",
        BinaryOp::Intersect => "Intersect",
        BinaryOp::Xor => "Xor",
        BinaryOp::Shl => "Shl",
        BinaryOp::Shr => "Shr",
        BinaryOp::Add => "Add",
        BinaryOp::Sub => "Sub",
        BinaryOp::Concat => "Concat",
        BinaryOp::Mul => "Mul",
        BinaryOp::Div => "Div",
        BinaryOp::Rem => "Rem",
    }
}

fn expr(e: &Expr) -> J {
    stacker::maybe_grow(64 * 1024, 4 * 1024 * 1024, || expr_kind(&e.kind))
}

fn expr_kind(kind: &ExprKind) -> J {
    match kind {
        ExprKind::Bool(b) => json!({"Bool": b}),
        ExprKind::Int(n) => json!({"Int": n}),
        ExprKind::Float(_) => json!({"Unsupported": "float literal"}),
        ExprKind::Char(_) => json!({"Unsupported": "char literal"}),
        ExprKind::Str(_) => json!({"Unsupported": "string literal"}),
        ExprKind::BitVec(s) => json!({"BitVec": s}),
        ExprKind::Path(p) => json!({"Path": path(p)}),
        ExprKind::SelfValue => json!("SelfValue"),
        ExprKind::Hole => json!("Hole"),
        ExprKind::Tuple(es) => json!({"Tuple": list(es, expr)}),
        ExprKind::Set(es) => json!({"Set": list(es, expr)}),
        ExprKind::SetOf { value, binders, filter } => json!({"SetOf": {
            "value": expr(value), "binders": list(binders, binder),
            "filter": opt(filter, |f| expr(f))}}),
        ExprKind::Map(pairs) => json!({"Map": list(pairs, |(k, v)| json!([expr(k), expr(v)]))}),
        ExprKind::MapOf { key, value, binders } => json!({"MapOf": {
            "key": expr(key), "value": expr(value), "binders": list(binders, binder)}}),
        ExprKind::Seq(es) => json!({"Seq": list(es, expr)}),
        ExprKind::SeqOf { value, binders, filter } => json!({"SeqOf": {
            "value": expr(value), "binders": list(binders, binder),
            "filter": opt(filter, |f| expr(f))}}),
        ExprKind::GenericPath { .. } => json!({"Unsupported": "turbofish path"}),
        ExprKind::Struct { path: p, fields, base, .. } => json!({"Struct": {
            "path": path(p),
            "fields": list(fields, |(n, v)| json!([id(n), opt(v, expr)])),
            "base": opt(base, |b| expr(b))}}),
        ExprKind::Call { callee, args } => {
            json!({"Call": {"callee": expr(callee), "args": list(args, arg)}})
        }
        ExprKind::Method { receiver, method, args } => json!({"Method": {
            "receiver": expr(receiver), "method": id(method), "args": list(args, arg)}}),
        ExprKind::Field { base, field } => json!({"Field": {"base": expr(base), "field": id(field)}}),
        ExprKind::Component { base, index, .. } => {
            json!({"Component": {"base": expr(base), "index": index}})
        }
        ExprKind::Index { base, index } => {
            json!({"Index": {"base": expr(base), "index": expr(index)}})
        }
        ExprKind::Unary { op, operand } => {
            let op = match op {
                UnaryOp::Not => "Not",
                UnaryOp::Neg => "Neg",
            };
            json!({"Unary": {"op": op, "operand": expr(operand)}})
        }
        ExprKind::Binary { op, lhs, rhs } => {
            json!({"Binary": {"op": binary_op(*op), "lhs": expr(lhs), "rhs": expr(rhs)}})
        }
        ExprKind::Range { lo, hi, inclusive } => {
            json!({"Range": {"lo": expr(lo), "hi": expr(hi), "inclusive": inclusive}})
        }
        ExprKind::If { cond, then, otherwise } => json!({"If": {
            "cond": expr(cond), "then": block(then), "otherwise": opt(otherwise, |e| expr(e))}}),
        ExprKind::Try(_) => json!({"Unsupported": "try expression"}),
        ExprKind::Match { arms, .. } if arms.iter().any(|a| a.guard.is_some()) => {
            json!({"Unsupported": "guarded match"})
        }
        ExprKind::Match { scrutinee, arms } => json!({"Match": {
            "scrutinee": expr(scrutinee),
            "arms": list(arms, |a| json!({"pattern": pattern(&a.pattern), "body": expr(&a.body)}))}}),
        ExprKind::Block(b) => json!({"Block": block(b)}),
        ExprKind::Within { changes, body } => {
            json!({"Within": {"changes": changes, "body": block(body)}})
        }
        ExprKind::Quant { quant: q, binders, body } => json!({"Quant": {
            "quant": quant(*q), "binders": list(binders, binder), "body": block(body)}}),
        ExprKind::Any { binders, body } => {
            let body = match body {
                AnyBody::Arms(arms) => json!({"Arms": list(arms, expr)}),
                AnyBody::Block(b) => json!({"Block": block(b)}),
            };
            json!({"Any": {"binders": list(binders, binder), "body": body}})
        }
        ExprKind::Random { name, set, outcome } => json!({"Random": {
            "name": id(name), "set": expr(set), "outcome": block(outcome)}}),
        // The compact Lean schema represents only named, explicitly typed parameters.
        // Keep the body (including block statements) and never erase a return annotation.
        ExprKind::Closure { ret: Some(_), .. } => json!({"Unsupported": "closure return type"}),
        ExprKind::Closure {
            style: ClosureStyle::Fn | ClosureStyle::Pipe,
            params,
            ret: None,
            body,
        } => {
            let mut encoded = Vec::with_capacity(params.len());
            for p in params {
                let (Some(name), Some(t)) = (p.as_ident(), &p.ty) else {
                    return json!({"Unsupported": "inferred or pattern closure parameter"});
                };
                encoded.push(json!({"name": id(name), "ty": ty(t)}));
            }
            json!({"Closure": {"params": encoded, "body": expr(body)}})
        }
    }
}

fn field_decl(f: &FieldDecl) -> J {
    json!({"name": id(&f.name), "ty": ty(&f.ty)})
}

fn fn_item(f: &FnItem) -> J {
    let kind = match f.kind {
        FnKind::Fn => "Fn",
        FnKind::Action => "Action",
    };
    json!({"kind": kind, "name": id(&f.name), "self_param": f.self_param.is_some(),
        "params": list(&f.params, param), "ret": ty(&f.ret), "body": block(&f.body)})
}

fn model_entry(e: &ModelEntry) -> J {
    match e {
        ModelEntry::Atoms { ty: t, atoms, .. } => {
            json!({"Atoms": {"ty": id(t), "atoms": list(atoms, id)}})
        }
        ModelEntry::Const { name, value, .. } => {
            json!({"Const": {"name": id(name), "value": expr(value)}})
        }
        ModelEntry::Set { key, value, .. } => json!({"Set": {"key": id(key), "value": expr(value)}}),
        ModelEntry::Spec { spec, .. } => json!({"Spec": path(spec)}),
        ModelEntry::Refines { refinements, .. } => json!({"Refines": list(refinements, |r| {
            json!({"spec": path(&r.spec), "map": path(&r.map)})
        })}),
        // `type I = H;` binds an interface to its handler, or pins a trait's implementation.
        ModelEntry::Type { .. } => match e.handler() {
            Some((iface, handler)) => json!({"Handler": {"iface": id(iface), "handler": id(handler)}}),
            None => json!({"Unsupported": "generic type binding"}),
        },
    }
}

fn item(i: &Item) -> J {
    match i {
        Item::Use(u) => json!({"Use": {
            "module": J::Array(u.module.segments().map(id).collect()),
            "alias": opt(&u.alias, id),
            "givens": list(&u.givens, |g| match g {
                Given::Type { name, ty: t, .. } => json!({"Type": {"name": id(name), "ty": ty(t)}}),
                Given::Const { name, value, .. } => {
                    json!({"Const": {"name": id(name), "value": expr(value)}})
                }
            })}}),
        Item::Const(c) => json!({"Const": {
            "name": id(&c.name), "ty": ty(&c.ty), "value": opt(&c.value, expr)}}),
        Item::Type(t) => {
            let def = match &t.def {
                TypeDef::Atoms => json!("Atoms"),
                TypeDef::Variant(ctors) => json!({"Variant": list(ctors, |c| {
                    let payload = match &c.payload {
                        Payload::None => json!("None"),
                        Payload::Positional(ts) => json!({"Positional": list(ts, ty)}),
                        Payload::Named(fs) => json!({"Named": list(fs, field_decl)}),
                    };
                    json!({"name": id(&c.name), "payload": payload})
                })}),
                TypeDef::Alias(a) => json!({"Alias": ty(a)}),
            };
            json!({"Type": {"name": id(&t.name), "def": def}})
        }
        Item::Struct(s) => json!({"Struct": {
            "name": id(&s.name), "fields": list(&s.fields, field_decl),
            "derived": list(&s.derived, fn_item)}}),
        Item::Impl(i) => json!({"Impl": {"ty": id(&i.ty), "items": list(&i.items, fn_item)}}),
        Item::Fn(f) => json!({"Fn": fn_item(f)}),
        Item::Spec(s) => json!({"Spec": {
            "name": id(&s.name), "entries": list(&s.entries, model_entry)}}),
        Item::Model(m) => json!({"Model": {
            "name": id(&m.name), "base": opt(&m.base, id),
            "entries": list(&m.entries, model_entry)}}),
        Item::Test(_) => json!({"Unsupported": "test declaration"}),
        Item::Trait(_) => json!({"Unsupported": "trait"}),
        Item::Interface(i) if i.ops.iter().any(|o| o.read || o.spec) => {
            json!({"Unsupported": "trait with reads"})
        }
        Item::Interface(i) => json!({"Interface": {
            "name": id(&i.name),
            "ops": list(&i.ops, |o| json!({"name": id(&o.name),
                "self_param": o.self_param.is_some(), "params": list(&o.params, param),
                "ret": ty(&o.ret)}))}}),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out_dir = &args[1];
    for spec in &args[2..] {
        let Ok(source) = std::fs::read_to_string(spec) else { continue };
        let Ok(file) = spock_syntax::parse(&source) else {
            println!("{}", json!({"spec": spec, "error": "parse"}));
            continue;
        };
        // Effects are traits in the source; the Lean decoder reads them as interfaces.
        let file = spock_types::lift_effect_traits(&file).unwrap_or(file);
        let doc = json!({"spec": spec, "items": list(&file.items, item)});
        let name = format!("{}.json", spec.replace('/', "_").trim_end_matches(".spock"));
        std::fs::write(format!("{out_dir}/{name}"), doc.to_string()).unwrap();
        println!("{}", json!({"spec": spec, "items": file.items.len()}));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_closure_keeps_the_binder_type_and_block() {
        let e = spock_syntax::parse_expr("fn(s: State) { let x = s; x }").unwrap();
        let j = expr(&e);
        assert_eq!(
            j["Closure"]["params"],
            json!([{"name":"s","ty":{"Path":[["State"],[]]}}])
        );
        // This is a parser export. Lowering separately diagnoses legacy pipe syntax.
        let pipe = spock_syntax::parse_expr("|s: State| s").unwrap();
        assert_eq!(expr(&pipe)["Closure"]["params"], j["Closure"]["params"]);
        let block = &j["Closure"]["body"]["Block"];
        assert_eq!(block["stmts"][0]["Let"]["value"], json!({"Path":["s"]}));
        assert_eq!(block["tail"], json!({"Path":["x"]}));
    }

    #[test]
    fn unsupported_syntax_is_not_exported_as_a_simpler_expression() {
        for source in [
            "fn(s) { s }",
            "fn((x, y): (Int, Int)) { x }",
            "fn(x: Int) -> Int { x }",
            "match x { y if y > 0 => y, _ => 0 }",
            "x?",
            "1.5",
            "'x'",
            r#""abc""#,
        ] {
            let e = spock_syntax::parse_expr(source).unwrap();
            assert!(expr(&e)["Unsupported"].is_string(), "{source}");
        }
    }
}
