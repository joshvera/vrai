//! Test-only controlled delivery. The frozen driver owns the protocol and talks to this unit test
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
    let panel = std::env::var("KEEP_PANEL").unwrap();
    let roots = panel == "Roots";
    let four = matches!(panel.as_str(), "Roots" | "Descent" | "Split");
    if !roots {
        assert_eq!(search.initial(Mode::Check), None);
    }
    let mut workers = [search.crew.take().unwrap(), Worker::new(shared, 1)];
    let frontier: Arc<[StateId]> = if roots { Arc::from([]) } else { search.frontiers[0].clone() };
    assert_eq!(frontier.len(), if roots { 0 } else { 2 });
    let parents = |s: &Search| frontier.iter().map(|&id| stored(s, id)).collect::<Vec<_>>();
    publish(json!({
        "parents": parents(search), "group": group,
        "view": compiled.view.as_ref().map(|v| &v.name),
        "initial": checks(search, workers[0].checks.predicate_log.take().unwrap()),
    }));

    let watermarks: Vec<_> = (0..=shared.workers).map(|w| seen.arena_len(w)).collect();
    let mut found = [Found::default(), Found::default()];
    let level = Level {
        index: 0,
        frontier: frontier.clone(),
        watermarks,
        claim: AtomicUsize::new(frontier.len()),
        cut: AtomicUsize::new(usize::MAX),
        counts: (0..frontier.len()).map(|_| AtomicU64::new(0)).collect(),
    };

    // For the four-slot batches, enumerate actual emissions once, before
    // delivery. Keep the production positions even for equal payloads.
    let mut yields = std::collections::BTreeMap::new();
    let mut units = Vec::new();
    if roots {
        assert!(compiled.constraints.is_empty());
        let w = &mut workers[0];
        w.walk.split = Some(Splitter::new(&shared.init.next, &shared.init.cut, shared.workers));
        w.walk.run(&mut w.heap, &compiled.init, &[], &mut |_, state, emit| {
            assert!(emit.overflow.is_none());
            assert!(yields.insert(position(emit.pos), state.to_vec()).is_none());
            Ok(true)
        }).unwrap();
        units = w.walk.split.take().unwrap().units;
    } else if four {
        for (p, &id) in frontier.iter().enumerate() {
            // SAFETY: the real initial frontier belongs to this seen set.
            let got = unsafe { seen.state(id) };
            let cur = &as_words(&got)[..compiled.vars];
            let w = &mut workers[p];
            w.walk.run(&mut w.heap, &compiled.next, cur, &mut |_, state, emit| {
                assert!(emit.overflow.is_none() && state != cur);
                let at = level.counts[p].fetch_add(1, Ordering::Relaxed);
                assert!(yields.insert([p as u64, at], state.to_vec()).is_none());
                Ok(true)
            }).unwrap();
        }
    }
    if four {
        assert_eq!(yields.len(), 4);
    }
    for _ in 0..if four { 4 } else { 2 } {
        let (p, at): (usize, u32) = match input.next().unwrap().unwrap().as_str() {
            "Three" => (0, 0),
            "Five" => (0, 1),
            "Seven" => (0, 2),
            "Nine" => (1, 0),
            other => panic!("invalid delivery {other}"),
        };
        let w = &mut workers[p];
        let new = found[p].new.len();
        let kept = found[p].kept.len();
        w.checks.predicate_log = Some(Vec::new());
        w.writer.lookups = Some(Vec::new());
        w.keys.renamer.inputs = Some(Vec::new());
        if four {
            let state = yields.remove(&[p as u64, u64::from(at)]).expect("pending yield");
            let f = &mut found[p];
            if roots {
                let pos = ((p as u64) << 32) | u64::from(at);
                assert!(discover_initial(shared, &mut w.heap, &mut w.writer, &mut w.checks,
                    &mut w.keys, f, &state, pos).unwrap());
            } else {
                let id = frontier[p];
                // SAFETY: id was published by search.initial in this seen set.
                let got = unsafe { seen.state(id) };
                let cur = &as_words(&got)[..compiled.vars];
                let mut batch = Batch::new(compiled.entry_words(), seen.key_words());
                let entry = w.keys.entry(compiled, &mut w.checks, &mut w.heap, &state).unwrap();
                // SAFETY: id and cur are the actual parent and its concrete state.
                unsafe { batch.push(seen, at, entry, id, cur) };
                let mut look = Look {
                    shared, level: &level, p, cur, writer: &mut w.writer, checks: &mut w.checks,
                    keys: &mut w.keys, found: f,
                };
                assert!(look.flush(&mut w.heap, &mut batch).is_none());
            }
        } else {
            // V1 pairs still exercise the entire expansion, one parent at a time.
            let part = Level {
                index: 0,
                frontier: frontier[..=p].into(),
                watermarks: level.watermarks.clone(),
                claim: AtomicUsize::new(p),
                cut: AtomicUsize::new(usize::MAX),
                counts: (0..=p).map(|_| AtomicU64::new(0)).collect(),
            };
            found[p] = w.perform(shared, &Task::Level(Arc::new(part)));
            assert_eq!(found[p].generated, 1);
            level.counts[p].store(found[p].generated, Ordering::Relaxed);
        }
        let f = &found[p];
        assert!(f.event.is_none());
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
        let inserted: Vec<_> = f.new[new..].iter().map(|&id| stored(search, id)).collect();
        let lowered: Vec<_> = f.kept[kept..].iter().map(|(id, pos, words)| {
            json!({"stored": stored(search, *id), "pos": position(*pos),
                   "candidate": fields(&search.fields(words))})
        }).collect();
        publish(json!({
            "worker": w.writer.worker(), "pos": position(*mark),
            "parent": frontier.get(p).map(|&id| fields(&search.values(id).fields)),
            "state": fields(&search.fields(state)), "lookup": lookup,
            "renamer_inputs": renamed, "inserted": inserted, "lowered": lowered,
            "checks": checks(search, w.checks.predicate_log.take().unwrap()),
            "violations": violations(&found),
        }));
    }
    assert_eq!(input.next().unwrap().unwrap(), "finish");
    search.walk.predicate_log = Some(Vec::new());
    assert!(yields.is_empty());
    search.keep(&mut found, if roots { None } else { Some(&frontier) });
    let rechecks = checks(search, search.walk.predicate_log.clone().unwrap());
    search.walk.predicate_log = None;
    // Snapshot every new id, including rows after a violation. Order only
    // by the published marks. Never select a candidate from the deliveries.
    let snapshot = |s: &Search| {
        let mut ids: Vec<_> = found.iter().flat_map(|f| f.new.iter().copied()).collect();
        ids.sort_by_key(|&id| seen.mark(id));
        let rows: Vec<_> = ids.into_iter().map(|id| stored(s, id)).collect();
        json!({"parents": parents(s), "rows": rows, "violations": violations(&found)})
    };
    let barrier = snapshot(search);
    let outcome = if roots {
        let mut new: Vec<_> = found.iter().flat_map(|f| &f.new)
            .map(|&id| (seen.mark(id), id)).collect();
        new.sort_unstable();
        search.initial_problem(&found, &new, &units).map(|(outcome, depth)| {
            assert_eq!(depth, 1);
            (outcome, true)
        })
    } else {
        search.problem(&level, &found)
    };
    let problem = match outcome {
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

/// Run the ordinary search without automatic tiering, including on small models.
#[test]
#[ignore = "one report per V2 matrix cell"]
fn end_to_end() {
    let path = std::env::var("KEEP_FIXTURE").unwrap();
    let model = std::env::var("KEEP_MODEL").unwrap();
    let source = std::fs::read_to_string(&path).unwrap();
    let program = spock_types::load(&path, &source, Some(&model)).unwrap();
    program.validate().unwrap();
    let workers = std::env::var("KEEP_WORKERS").unwrap().parse().unwrap();
    let backend = Backend::default();
    let report = crate::check_on(&program, &Options { workers, ..Options::exact() }, backend);
    publish(json!({"backend": format!("{backend:?}"), "workers": workers,
                   "model": program.model.name, "report": report}));
}

/// After keep, before initial_problem/problem cuts the counts at the first
/// problem. The matrix runs one check per process with a private output file.
pub(super) fn record_barrier(search: &Search, found: &[Found], level: Option<&Level>) {
    let Some(path) = std::env::var_os("KEEP_BARRIER_FILE") else { return };
    let seen = search.shared.seen;
    let mut rows = Vec::new();
    let mut errors = Vec::new();
    let mut issues = std::collections::HashMap::new();
    for f in found {
        for (id, result) in &f.violations {
            let issue = match result {
                Ok(v) => json!(v.outcome(Vec::new())),
                Err(err) => json!({"error": err.kind, "message": err.message, "span": err.span}),
            };
            assert!(issues.insert(*id, issue).is_none());
        }
        if let Some((pos, problem)) = &f.event {
            let Problem::Error(err) = problem else { panic!("unexpected matrix event") };
            errors.push(json!({"pos": position(*pos), "kind": err.kind,
                               "message": err.message, "span": err.span}));
        }
    }
    let mut ids: Vec<_> = found.iter().flat_map(|f| f.new.iter().copied()).collect();
    ids.sort_by_key(|id| seen.mark(*id));
    for id in ids {
        let pos = position(seen.mark(id));
        let parent = level.map(|l| search.values(l.frontier[pos[0] as usize]).fields);
        rows.push(json!({"pos": pos, "parent": parent, "state": search.values(id).fields,
                         "issue": issues.remove(&id)}));
    }
    assert!(issues.is_empty());
    let counts: Vec<(u64, u64)> = if let Some(l) = level {
        l.counts.iter().enumerate().map(|(i, n)| (i as u64, n.load(Ordering::Relaxed))).collect()
    } else {
        let mut units: Vec<_> = found.iter().flat_map(|f| f.units.iter().copied()).collect();
        units.sort_unstable();
        units
    };
    let barrier = json!({"level": level.map_or(0, |l| l.index + 1),
                         "counts": counts, "rows": rows, "errors": errors});
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
    writeln!(out, "{barrier}").unwrap();
}
