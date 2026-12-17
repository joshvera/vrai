//! BothGood feasibility probe. Deliver two real successor expansions serially,
//! preserving the parents' frontier indices and the same start-of-level watermarks.
use super::*;

const BOTH_GOOD: &str = "
    type Tag;
    struct State { kind: Int, tag: Tag }
    impl State {
        action init() -> State {
            any x: Tag { any { State { kind: 0, tag: x }, State { kind: 1, tag: x } } }
        }
        action next(self) -> State {
            if self.kind == 0 { State { kind: 2, tag: self.tag } }
            else { any y: Tag { require y != self.tag; State { kind: 2, tag: y } } }
        }
        fn valid(self) -> Bool { self.kind <= 2 }
    }
    model m {
        type Tag = {a, b};
        init = State::init; next = State::next;
        symmetry = [Tag]; invariants = [State::valid];
    }";

#[test]
fn both_good_rechecks_only_on_replacement() {
    let program = spock_types::load("both_good.spock", BOTH_GOOD, Some("m")).unwrap();
    program.validate().unwrap();
    probe(&program, [1, 0]);
    probe(&program, [0, 1]);
}

pub(super) fn with_search(program: &Program, run: impl FnOnce(&mut Search<'_, '_>)) {
    let store = Store::new(FIRST_LOG2, 3);
    let mut heap = Heap::new(store.writer(0));
    let mut compiled =
        compile(program, &[], &[], &mut heap, Backend::Vm, CompileOptions::default()).unwrap();
    compiled.symmetry =
        Symmetry::new(program, &compiled.code.layout, &mut heap, &compiled.consts).unwrap();
    let seen = seen_set(program, &compiled, &store, 2, None);
    let shared = Shared {
        workers: 2,
        program,
        compiled: &compiled,
        seen: &seen,
        store: &store,
        start: Barrier::new(1),
        end: Barrier::new(1),
        task: Mutex::new(Task::Init),
        init: InitUnits { next: AtomicU64::new(0), cut: AtomicU64::new(u64::MAX) },
        found: Mutex::new(Vec::new()),
        grow: Grow::new(),
        launch: Launch::default(),
        done: AtomicBool::new(false),
        budget: crate::memory::Budget::from_max(None),
        oom: AtomicBool::new(false),
        record: false,
        firsts: None,
    };
    let started = Instant::now();
    let mut search = Search {
        shared: &shared,
        heap,
        walk: Vm::new(&compiled.code, compiled.vars),
        crew: Some(Worker::new(&shared, 0)),
        frontiers: Vec::new(),
        steps: Vec::new(),
        distinct: 0,
        generated: 0,
        distinct_by_depth: Vec::new(),
        started,
        last_progress: started,
        options: &Options::exact(),
        budget_spent: false,
        targets: None,
        #[cfg(feature = "experimental-history-goals")]
        seed_writer: None,
    };
    run(&mut search);
}

fn probe(program: &Program, order: [usize; 2]) {
    with_search(program, |search| check_order(search, order));
}

fn check_order(search: &mut Search<'_, '_>, order: [usize; 2]) {
    let shared = search.shared;
    let (compiled, seen) = (shared.compiled, shared.seen);
    assert!(compiled.symmetry.is_some() && compiled.view.is_none());
    assert_eq!(search.initial(Mode::Check), None);
    let frontier = search.frontiers[0].clone();
    let state = |kind, tag| vec![Value::Int(kind), Value::Atom(spock_ir::TypeId(0), tag)];
    assert_eq!(frontier.len(), 2);
    assert_eq!(search.values(frontier[0]).fields, state(0, 0));
    assert_eq!(search.values(frontier[1]).fields, state(1, 0));

    let mut workers = [search.crew.take().unwrap(), Worker::new(shared, 1)];
    let watermarks: Vec<_> = (0..3).map(|w| seen.arena_len(w)).collect();
    let mut found = [Found::default(), Found::default()];
    for p in order {
        // Claim just parent p. Each emits exactly one successor, at yield index 0.
        let level = Level {
            index: 0,
            frontier: frontier[..=p].into(),
            watermarks: watermarks.clone(),
            claim: AtomicUsize::new(p),
            cut: AtomicUsize::new(usize::MAX),
            counts: (0..=p).map(|_| AtomicU64::new(0)).collect(),
        };
        workers[p].checks.predicate_log = Some(Vec::new());
        found[p] = workers[p].perform(shared, &Task::Level(Arc::new(level)));
        assert!(found[p].event.is_none() && found[p].violations.is_empty());
        assert_eq!(found[p].generated, 1);
        let checks = workers[p].checks.predicate_log.take().unwrap();
        eprintln!("BothGood slot {} discovery {checks:?}", [3, 9][p]);
        if p == order[0] {
            assert_eq!(found[p].new.len(), 1);
            let id = found[p].new[0];
            assert_eq!(seen.mark(id), (p as u64) << SUCC_BITS);
            assert_eq!(search.values(id).fields, state(2, p as u32));
            assert_eq!(checks.len(), 1);
            assert_eq!(checks[0].0, "State::valid");
            assert_eq!(search.fields(&checks[0].1), state(2, p as u32));
            assert!(checks[0].2);
        } else {
            assert!(found[p].new.is_empty() && checks.is_empty());
        }
    }

    let id = found[order[0]].new[0];
    search.walk.predicate_log = Some(Vec::new());
    search.keep(&mut found, Some(&frontier));
    let rechecks = search.walk.predicate_log.take().unwrap();
    eprintln!("BothGood keep {rechecks:?}, stored {:?}", search.values(id).fields);
    assert_eq!(rechecks.len(), usize::from(order == [1, 0]));
    for (name, words, held) in rechecks {
        assert_eq!(name, "State::valid");
        assert_eq!(search.fields(&words), state(2, 0));
        assert!(held);
    }
    assert_eq!(seen.mark(id), 0);
    assert_eq!(search.values(id).fields, state(2, 0));
    assert!(found.iter().all(|f| f.violations.is_empty()));
}
