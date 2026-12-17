//! V1 only. The frozen driver owns the protocol and talks to this unit test
//! over pipes. No fixture answers, selection code or reference model here.
use std::io::{self, BufRead, Write};

use serde_json::{Value as Json, json};

use super::*;

fn fields(values: &[Value]) -> [i64; 2] {
    let [Value::Int(kind), tag] = values else { panic!("unexpected state {values:?}") };
    let tag = match tag {
        Value::Int(t) => *t,
        Value::Atom(spock_ir::TypeId(0), t) => i64::from(*t),
        _ => panic!("unexpected tag {tag:?}"),
    };
    [*kind, tag]
}

fn position(mark: u64) -> [u64; 2] {
    [mark >> SUCC_BITS, mark & SUCC_MASK]
}

fn checks(search: &Search, log: Vec<(String, Vec<Word>, bool)>) -> Vec<Json> {
    log.into_iter()
        .map(|(name, words, held)| json!([name, fields(&search.fields(&words)), held]))
        .collect()
}

fn violations(found: &[Found]) -> Vec<Json> {
    found.iter().flat_map(|f| &f.violations).map(|(id, result)| {
        let Ok(Violation::Invariant(name)) = result else { panic!("unexpected {result:?}") };
        json!([[id.worker(), id.index()], name])
    }).collect()
}

fn stored(search: &Search, id: StateId) -> Json {
    json!({
        "id": [id.worker(), id.index()],
        "pos": position(search.shared.seen.mark(id)),
        "state": fields(&search.values(id).fields),
    })
}

fn publish(value: Json) {
    println!("\nKEEP {value}");
    io::stdout().flush().unwrap();
}

#[test]
#[ignore = "interactive test, run with the frozen keep driver"]
fn serve() {
    let path = std::env::var("KEEP_FIXTURE").unwrap();
    let program = spock_types::load(&path, &std::fs::read_to_string(&path).unwrap(), Some("m"))
        .unwrap();
    program.validate().unwrap();
    keep_probe::with_search(&program, session);
}

fn session(search: &mut Search<'_, '_>) {
    let mut input = io::stdin().lock().lines();
    assert_eq!(input.next().unwrap().unwrap(), "begin");
    let shared = search.shared;
    let (seen, compiled, program) = (shared.seen, shared.compiled, shared.program);
    let group: Vec<_> = program.model.symmetry.iter().map(|ty| {
        let sym = compiled.symmetry.as_ref().unwrap();
        json!([program.def(*ty).name, sym.nonidentity(ty.index())])
    }).collect();
    assert_eq!(compiled.symmetry.is_some(), !group.is_empty());
    assert!(compiled.keyed());
    search.crew.as_mut().unwrap().checks.predicate_log = Some(Vec::new());
    assert_eq!(search.initial(Mode::Check), None);
    let mut workers = [search.crew.take().unwrap(), Worker::new(shared, 1)];
    let frontier = search.frontiers[0].clone();
    assert_eq!(frontier.len(), 2);
    let parents = |s: &Search| frontier.iter().map(|&id| stored(s, id)).collect::<Vec<_>>();
    publish(json!({
        "parents": parents(search), "group": group,
        "view": compiled.view.as_ref().map(|v| &v.name),
        "initial": checks(search, workers[0].checks.predicate_log.take().unwrap()),
    }));

    let watermarks: Vec<_> = (0..=shared.workers).map(|w| seen.arena_len(w)).collect();
    let mut found = [Found::default(), Found::default()];
    let mut pending = [true, true];
    for _ in 0..2 {
        let p = match input.next().unwrap().unwrap().as_str() {
            "Three" => 0,
            "Nine" => 1,
            other => panic!("invalid delivery {other}"),
        };
        assert!(std::mem::take(&mut pending[p]));
        // One parent per worker, with its original frontier index. Both
        // expansions use the same start-of-level snapshot, even in reverse.
        let level = Level {
            index: 0,
            frontier: frontier[..=p].into(),
            watermarks: watermarks.clone(),
            claim: AtomicUsize::new(p),
            cut: AtomicUsize::new(usize::MAX),
            counts: (0..=p).map(|_| AtomicU64::new(0)).collect(),
        };
        let w = &mut workers[p];
        w.checks.predicate_log = Some(Vec::new());
        w.writer.lookups = Some(Vec::new());
        w.keys.renamer.inputs = Some(Vec::new());
        found[p] = w.perform(shared, &Task::Level(Arc::new(level)));
        let f = &found[p];
        assert!(f.event.is_none());
        assert_eq!(f.generated, 1);
        let lookups = w.writer.lookups.take().unwrap();
        let [(mark, key)] = lookups.as_slice() else { panic!("expected one lookup") };
        // In a keyed plain seen set the prefix stores the concrete state.
        // Check the entire byte sequence at Writer::insert_key before decoding.
        assert_eq!(key.as_slice(), as_u32(&w.keys.entry));
        let (state, suffix) = w.keys.entry.split_at(compiled.vars);
        let lookup = if compiled.view.is_some() {
            let [v] = suffix else { panic!("view key width") };
            json!([v.as_small().unwrap()])
        } else {
            json!(fields(&search.fields(suffix)))
        };
        let renamed: Vec<_> = w.keys.renamer.inputs.take().unwrap().iter()
            .map(|words| fields(&search.fields(words))).collect();
        let inserted: Vec<_> = f.new.iter().map(|&id| stored(search, id)).collect();
        let lowered: Vec<_> = f.kept.iter().map(|(id, pos, words)| {
            json!({"stored": stored(search, *id), "pos": position(*pos),
                   "candidate": fields(&search.fields(words))})
        }).collect();
        publish(json!({
            "worker": w.writer.worker(), "pos": position(*mark),
            "parent": fields(&search.values(frontier[p]).fields),
            "state": fields(&search.fields(state)), "lookup": lookup,
            "renamer_inputs": renamed, "inserted": inserted, "lowered": lowered,
            "checks": checks(search, w.checks.predicate_log.take().unwrap()),
            "violations": violations(&found),
        }));
    }
    assert_eq!(input.next().unwrap().unwrap(), "finish");
    search.walk.predicate_log = Some(Vec::new());
    search.keep(&mut found, Some(&frontier));
    let rechecks = checks(search, search.walk.predicate_log.clone().unwrap());
    search.walk.predicate_log = None;
    let level = Level {
        index: 0,
        frontier: frontier.clone(),
        watermarks,
        claim: AtomicUsize::new(frontier.len()),
        cut: AtomicUsize::new(usize::MAX),
        counts: found.iter().map(|f| AtomicU64::new(f.generated)).collect(),
    };
    // Snapshot every new id, including rows after a violation. Order only
    // by the published marks. Never select a candidate from the deliveries.
    let snapshot = |s: &Search| {
        let mut ids: Vec<_> = found.iter().flat_map(|f| f.new.iter().copied()).collect();
        ids.sort_by_key(|&id| seen.mark(id));
        let rows: Vec<_> = ids.into_iter().map(|id| stored(s, id)).collect();
        json!({"parents": parents(s), "rows": rows, "violations": violations(&found)})
    };
    let barrier = snapshot(search);
    let problem = match search.problem(&level, &found) {
        None => Json::Null,
        Some((Outcome::InvariantViolated { name, trace }, true)) => {
            let path: Vec<_> = trace.iter().map(|step| json!({
                "action": step.action.map(|a| &program.actions[a.index()].name),
                "args": step.args, "state": fields(&step.fields),
            })).collect();
            json!({"name": name, "trace": path})
        }
        other => panic!("unexpected problem {other:?}"),
    };
    publish(json!({"barrier": barrier, "rechecks": rechecks, "problem": problem}));
    // A drive rejection at finish closes the input pipe before inspection.
    if let Some(command) = input.next() {
        assert_eq!(command.unwrap(), "inspect");
        publish(snapshot(search));
    }
}
