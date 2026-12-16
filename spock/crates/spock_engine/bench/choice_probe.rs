//! Research-only VM sink, compiled as a test module in a disposable engine copy.
//! Unlike the public walk result, keep yields made before run returns Err.
use crate::{
    Backend,
    compile::{CompileOptions, compile},
    report::decode_fields,
    rt::{ErrorKind, Heap},
    store::{FIRST_LOG2, Store},
    vm::Vm,
};
use serde_json::json;
use spock_ir::{Program, Value};
use std::{fs, path::PathBuf};

#[test]
fn choice_prefixes() {
    let dir = PathBuf::from(std::env::var_os("CHOICE_IR").expect("IR directory"));
    let mut count = 0;
    for file in fs::read_dir(dir).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "json") {
            continue;
        }
        let p: Program = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        p.validate().unwrap();
        let store = Store::new(FIRST_LOG2, 2);
        let mut heap = Heap::new(store.writer(0));
        let code =
            compile(&p, &[], &[], &mut heap, Backend::Vm, CompileOptions::default()).unwrap();
        let mut vm = Vm::new(&code.code, code.vars);
        let mut observations = Vec::new();
        let mut initial = None;
        for entry in [&code.init, &code.next] {
            let mut values = Vec::new();
            let mut first = None;
            let result = vm.run(
                &mut heap,
                entry,
                initial.as_deref().unwrap_or_default(),
                &mut |heap, words, _| {
                    let fields = decode_fields(&p, &code.code.layout, heap.store, words);
                    let [Value::Int(n)] = fields.as_slice() else {
                        panic!("expected one Int field in {path:?}");
                    };
                    values.push(*n);
                    first.get_or_insert_with(|| words.to_vec());
                    Ok(true)
                },
            );
            let fault = result.err().map(|e| {
                assert_eq!(e.kind, ErrorKind::Undefined, "{path:?}");
                e.message
            });
            observations.push(json!({"values": values, "fault": fault}));
            if fault.is_some() {
                break;
            }
            if initial.is_none() {
                assert_eq!(values.len(), 1, "expected one initial state in {path:?}");
                initial = first;
            }
        }
        fs::write(path.with_extension("vm"), serde_json::to_vec(&observations).unwrap()).unwrap();
        count += 1;
    }
    assert!(count > 0);
}
