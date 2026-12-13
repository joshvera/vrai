use spock_ir::{BinOp, Builtin, Domain, ExprKind as E, LocalId};

fn check_receiver(expr: &E, seq: LocalId, guarded: bool) {
    if guarded {
        let E::Binary(BinOp::Concat, left, right) = expr else { panic!("missing seq guard") };
        assert_eq!(left.kind, E::Local(seq));
        assert_eq!(right.kind, E::Seq(vec![]));
    } else {
        assert_eq!(*expr, E::Local(seq));
    }
}

#[test]
fn elements_guards_domain_length_and_each_index_on_the_same_bound_sequence() {
    let source = include_str!("../live.spock").replace(
        "fn size() -> Int { [1].len() }",
        "fn items() -> Set<Int> { [1, 1].elements() }\nfn size() -> Int { items().len() }",
    );
    let native = crate::load("live.spock", "live", &source).unwrap();
    let (plain, guarded, _) = crate::guards::programs(&native).unwrap();
    for (p, has_guards) in [(&plain, false), (&guarded, true)] {
        let items = p.fns.iter().find(|f| f.name == "items").unwrap();
        let E::Let { local, value, body } = &items.body.kind else { panic!("receiver must be bound once") };
        assert!(matches!(&value.kind, E::Seq(xs) if xs.len() == 2));
        let E::SetOf { binders, filter, value } = &body.kind else { panic!("expected comprehension") };
        assert_eq!(filter.as_ref().unwrap().kind, E::Bool(true));
        let [(i, Domain::Set(domain))] = binders.as_slice() else { panic!("expected one set binder") };
        let E::Builtin(Builtin::RangeSet, range) = &domain.kind else { panic!("expected range") };
        let [lo, hi] = range.as_slice() else { panic!("range bounds") };
        assert_eq!(lo.kind, E::Int(1));
        let E::Builtin(Builtin::Len, args) = &hi.kind else { panic!("expected length bound") };
        let [a] = args.as_slice() else { panic!("length receiver") };
        check_receiver(&a.kind, *local, has_guards);
        let E::Index(b, key) = &value.kind else { panic!("expected per-element index") };
        check_receiver(&b.kind, *local, has_guards);
        let E::Binary(BinOp::Sub, index, one) = &key.kind else { panic!("expected zero-based key") };
        assert_eq!(index.kind, E::Local(*i));
        assert_eq!(one.kind, E::Int(1));
    }
}
