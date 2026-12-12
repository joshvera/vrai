// Test-only sibling of the private engine modules in a disposable checkout.
use crate::{
    Backend, Value,
    code::Inst,
    compile::{CompileOptions, compile},
    report::decode_state,
    rt::Heap,
    store::{FIRST_LOG2, Store},
    vm::Vm,
};
use spock_ir::{ExprKind, FnId, Program};
use spock_types::{Disk, Entry, SourceRoot};
use std::sync::atomic::Ordering;

fn load(source: &str, name: &str) -> (Program, FnId) {
    let path = "fixture.spock";
    let entry = Entry {
        path,
        source,
        root: &SourceRoot::infer(path),
        files: &Disk,
    };
    let (loaded, requests) = spock_types::load_contracts(entry, Some(name))
        .unwrap_or_else(|errors| panic!("{}", errors[0].render(path, source)));
    let [request] = requests.as_slice() else {
        panic!("expected one selection")
    };
    let p = loaded.program;
    assert_eq!(p.fns[request.admission.index()].name, "room");
    (p, request.subject)
}

// Follow only the selected entry's action binds and function calls. In particular,
// the unreferenced handler implementation can still contain the original call.
fn sites(p: &Program, subject: FnId, init: bool, input: u64) -> Vec<String> {
    let mut actions = vec![if init { p.model.init } else { p.model.next }];
    let mut functions = Vec::new();
    let mut found = Vec::new();
    while let Some(id) = actions.pop() {
        let a = &p.actions[id.index()];
        a.body.visit(
            &mut |e| {
                if let ExprKind::Call(f, args) = &e.kind {
                    functions.push((*f, a.name.clone(), e.span, args.clone()));
                }
            },
            &mut |id| actions.push(id),
        );
    }
    while let Some((id, owner, span, args)) = functions.pop() {
        if id == subject {
            assert!(
                matches!(args.as_slice(), [e] if matches!(e.kind, ExprKind::BitVec(x) if x.bits() == input)),
                "wrong selected argument: {args:?}"
            );
            found.push(format!(
                "{owner} -> {} @{}..{}",
                p.fns[id.index()].name,
                span.lo,
                span.hi
            ));
        }
        let f = &p.fns[id.index()];
        assert!(!f.recursive);
        f.body.visit(&mut |e| {
            if let ExprKind::Call(id, args) = &e.kind {
                functions.push((*id, f.name.clone(), e.span, args.clone()));
            }
        });
    }
    found
}

#[derive(Debug, PartialEq)]
struct Observation {
    fields: Vec<Value>,
    entered: bool,
}

fn run(p: &Program, subject: FnId, bypass: bool) -> Vec<Observation> {
    p.validate().unwrap();
    let store = Store::new(FIRST_LOG2, 2);
    let mut heap = Heap::new(store.writer(0));
    let opts = CompileOptions {
        arms: true,
        ..Default::default()
    };
    let mut c = compile(p, &[], &[], &mut heap, Backend::Vm, opts).unwrap();
    // Keep the same compiled loop, changing just the resolved cache-hit
    // destination to fall through into the expression on every iteration.
    if bypass {
        let mut count = 0;
        for (pc, inst) in c.code.insts.iter_mut().enumerate() {
            if let Inst::Cached { to, .. } = inst {
                to.0 = (pc + 1).try_into().unwrap();
                count += 1;
            }
        }
        assert_eq!(count, 1);
    }
    // Only choices.spock has an if in the selected function. Read both
    // arms and reset the flags at each yield, before the VM continues.
    let marker = match &p.fns[subject.index()].body.kind {
        ExprKind::If { cond, .. } => Some(cond.span),
        _ => None,
    };
    if let Some(span) = marker {
        assert_eq!(
            c.code
                .arms
                .iter()
                .filter(|arm| arm.decision == span)
                .count(),
            2
        );
    }
    let mut vm = Vm::new(&c.code, c.vars);
    let mut initial = Vec::new();
    vm.run(&mut heap, &c.init, &[], &mut |_, words, emit| {
        assert!(emit.overflow.is_none());
        initial.push(words.to_vec());
        Ok(true)
    })
    .unwrap();
    let [cur] = initial.as_slice() else {
        panic!("expected one initial state")
    };
    let mut out = Vec::new();
    vm.run(&mut heap, &c.next, cur, &mut |heap, words, emit| {
        assert!(emit.overflow.is_none());
        let fields = decode_state(p, &c.code.layout, heap.store, words).fields;
        let mut entered = false;
        for (arm, hit) in c.code.arms.iter().zip(&c.code.hits) {
            if hit.swap(false, Ordering::Relaxed) && Some(arm.decision) == marker {
                entered = true;
            }
        }
        out.push(Observation { fields, entered });
        Ok(true)
    })
    .unwrap();
    out
}

#[test]
fn constructor() {
    let (p, id) = load(include_str!("constructor.spock"), "constructor");
    let flat = spock_ir::sroa::flatten_with_handlers(&p).expect("handler must flatten");
    assert!(flat.handlers);
    let before = sites(&p, id, true, 255);
    let after = sites(&flat.program, id, true, 255);
    println!("constructor {before:?} -> {after:?}");
    assert_eq!(before.len(), 1);
    assert!(after.is_empty(), "SROA retained make");
    let original = run(&p, id, false);
    let projected = run(&flat.program, id, false);
    assert_eq!(
        flat.unflatten.unflatten_fields(&projected[0].fields),
        original[0].fields
    );
    assert!(matches!(projected[0].fields.first(), Some(Value::BitVec(x)) if x.bits() == 255));
    for rows in [original, projected] {
        println!("{rows:?}");
        let [row] = rows.as_slice() else {
            panic!("expected one read")
        };
        assert_eq!(row.fields.last(), Some(&Value::Bool(false)));
    }
}

fn unused_model() -> (Program, FnId) {
    load(include_str!("unused.spock"), "unused")
}

#[test]
fn unused() {
    let (p, id) = unused_model();
    let coi = spock_ir::coi::project_dead_fields(&p).expect("project scratch");
    assert_eq!(coi.dead_fields, ["scratch"]);
    let before = sites(&p, id, false, 255);
    let after = sites(&coi.program, id, false, 255);
    println!("unused {before:?} -> {after:?}");
    assert_eq!(before.len(), 1);
    assert!(after.is_empty(), "COI retained bump");
    let original = run(&p, id, false);
    let projected = run(&coi.program, id, false);
    assert_eq!(projected.len(), 1);
    assert_eq!(projected[0].fields, original[0].fields[..1]);
}

#[test]
fn admission() {
    let (p, id) = unused_model();
    let rows = run(&p, id, false);
    println!("admission {rows:?}");
    assert_eq!(rows.len(), 1);
    assert_eq!(
        rows[0].fields,
        [Value::Bool(false), Value::Bool(true)],
        "expected failed admission"
    );
}

const CHOICES: &str = include_str!("choices.spock");

fn choices(name: &str) {
    let (p, id) = load(CHOICES, name);
    let calls = sites(&p, id, false, 0);
    assert_eq!(calls.len(), 1);
    for bypass in [true, false] {
        let rows = run(&p, id, bypass);
        println!("{name} {calls:?} bypass={bypass} {rows:?}");
        assert_eq!(rows.len(), 2);
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(row.fields, [Value::Int(i as i64), Value::Bool(true)]);
            assert_eq!(row.entered, i == 0 || bypass, "entry at yield {i}");
        }
    }
}

#[test]
fn direct() {
    choices("direct");
}

#[test]
fn guarded() {
    choices("guarded");
}

#[test]
fn disabled() {
    let (p, id) = load(CHOICES, "disabled");
    let calls = sites(&p, id, false, 255);
    assert_eq!(calls.len(), 1);
    assert!(matches!(p.fns[id.index()].body.kind, ExprKind::If { .. }));
    let rows = run(&p, id, false);
    println!("disabled {calls:?} {rows:?}");
    assert_eq!(
        rows,
        [Observation {
            fields: vec![Value::Int(-1), Value::Bool(false)],
            entered: false
        }],
        "disabled branch entered"
    );
}
