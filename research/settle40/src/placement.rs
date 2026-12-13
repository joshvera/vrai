use spock_ir::{BinOp, Builtin, Domain, ExprKind as E, LocalId, PathStep, Program, Step, Value};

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

fn check_picks(p: &Program, keys: &[i64], guarded: bool) {
    let mut step = &p.actions[p.model.init.index()].body;
    let mut picks = Vec::new();
    for _ in keys {
        let Step::OneOf { local, domain: Domain::Set(range), then } = step else {
            panic!("expected one choice per key")
        };
        assert!(matches!(&range.kind, E::Set(values) if values.len() == 2));
        assert!(!picks.contains(local));
        picks.push(*local);
        step = then;
    }
    let Step::Let { value, .. } = step else { panic!("expected a final map binding") };
    let mut map = value;
    for (key, pick) in keys.iter().zip(picks).rev() {
        let (update, binding) = if guarded {
            let E::Let { local, value, body } = &map.kind else { panic!("missing map guard") };
            let E::Component(pair, 0) = &body.kind else { panic!("expected first projection") };
            let E::Tuple(parts) = &pair.kind else { panic!("expected strict pair") };
            let [write, domain] = parts.as_slice() else { panic!("expected write and keys") };
            let E::Builtin(Builtin::Keys, args) = &domain.kind else { panic!("missing keys") };
            assert_eq!(args.len(), 1);
            assert_eq!(args[0].kind, E::Local(*local));
            (write, Some((*local, value.as_ref())))
        } else {
            (map, None)
        };
        let E::Update { base, updates } = &update.kind else { panic!("expected map update") };
        let [(path, value)] = updates.as_slice() else { panic!("expected one update") };
        let [PathStep::Index(k)] = path.as_slice() else { panic!("expected one key") };
        assert_eq!(k.kind, E::Int(*key));
        assert_eq!(value.kind, E::Local(pick));
        map = if let Some((id, prior)) = binding {
            assert_eq!(base.kind, E::Local(id));
            prior
        } else {
            base
        };
    }
    assert_eq!(map.kind, E::Map(vec![]));
}

#[test]
fn singleton_choice_builds_one_update_and_preserves_both_initial_maps() {
    let native = crate::load("choice.spock", "choice", include_str!("../choice.spock")).unwrap();
    let (plain, guarded, sites) = crate::guards::programs(&native).unwrap();
    check_picks(&plain, &[7], false);
    check_picks(&guarded, &[7], true);
    assert_eq!(sites.map_update, 1);
    for p in [&native, &plain, &guarded] {
        let options = spock_engine::Options { workers: 1, ..Default::default() };
        let spock_engine::Seed::Ready { init_states, init_generated, .. } = spock_engine::seed(p, &options)
        else {
            panic!("expected initial states")
        };
        assert_eq!(init_generated, 2);
        assert_eq!(init_states.len(), 2);
        for bit in [false, true] {
            assert!(init_states.contains(&vec![Value::Map(vec![(Value::Int(7), Value::Bool(bit))])]));
        }
    }
}

#[test]
fn cf1s_has_four_picks_then_four_ordered_writes() {
    let path = "../../spock/specs/cf1s_folklore.spock";
    let native = crate::load(path, "four_procs", &std::fs::read_to_string(path).unwrap()).unwrap();
    let (plain, guarded, sites) = crate::guards::programs(&native).unwrap();
    check_picks(&plain, &[1, 2, 3, 4], false);
    check_picks(&guarded, &[1, 2, 3, 4], true);
    assert_eq!(sites.map_update, 13);
}

#[test]
fn action_local_keys_keep_the_native_maps_choice() {
    let source = include_str!("../choice.spock")
        .replace("let m = one_of(maps({7},", "let keys = {7}; let m = one_of(maps(keys,");
    let native = crate::load("choice.spock", "choice", &source).unwrap();
    let (plain, guarded, sites) = crate::guards::programs(&native).unwrap();
    assert_eq!(sites, crate::guards::Sites::default());
    assert_eq!(native, plain);
    assert_eq!(native, guarded);
}

#[test]
fn empty_keys_bind_the_empty_map_without_evaluating_the_value_domain() {
    let source = include_str!("../choice.spock").replace("{7}, {true, false}", "2..=1, {[7].len() == 1}");
    let native = crate::load("choice.spock", "choice", &source).unwrap();
    let (plain, guarded, sites) = crate::guards::programs(&native).unwrap();
    check_picks(&plain, &[], false);
    assert_eq!(sites, crate::guards::Sites::default());
    assert_eq!(plain, guarded);
}
