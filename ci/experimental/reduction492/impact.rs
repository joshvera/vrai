// Scratch example compiled against each pinned engine. No CLI cache or expect grading.
use serde_json::json;
use spock_engine::{Backend, Options, Outcome, check_on};
use spock_types::{Constants, Disk, Entry, SourceRoot};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args[0] == "list" {
        for path in &args[1..] {
            let source = std::fs::read_to_string(path).unwrap();
            let file = spock_syntax::parse(&source).unwrap();
            let lifted = spock_types::lift_effect_traits(&file);
            for model in spock_types::models(lifted.as_ref().unwrap_or(&file)) {
                println!("{path} {model}");
            }
        }
        return;
    }
    let [path, name, mode, backend] = args.as_slice() else { panic!("arguments") };
    let source = std::fs::read_to_string(path).unwrap();
    let root = SourceRoot::infer_on_disk(path).unwrap();
    let entry = Entry { path, source: &source, root: &root, files: &Disk };
    let program = match spock_types::load_entry(entry, Some(name), Constants::Bound) {
        Ok(loaded) => loaded.program,
        Err(errors) => {
            println!("{}", json!({"refused": errors[0].message}));
            return;
        }
    };
    let raw = serde_json::to_string(&program).unwrap();
    eprintln!("ARITH {} {}", raw.contains("\"SumOf\""), raw.contains("-9223372036854775808"));
    let options = Options {
        workers: 1,
        coi: mode == "coi" || mode == "both",
        por: mode == "por" || mode == "both",
        ..Options::exact()
    };
    let backend = match backend.as_str() {
        "vm" => Backend::Vm,
        "jit" => Backend::MachineCode,
        _ => panic!("backend"),
    };
    let r = check_on(&program, &options, backend);
    let verdict = match r.outcome {
        Outcome::Ok => json!(["ok"]),
        Outcome::AssumptionViolated { name } => json!(["assumption", name]),
        Outcome::InvariantViolated { name, .. } => json!(["invariant", name]),
        Outcome::PropertyViolated { name, .. } => json!(["property", name]),
        Outcome::TemporalViolated { name, .. } => json!(["temporal", name]),
        Outcome::Deadlock { .. } => json!(["deadlock"]),
        Outcome::Error { kind, message, .. } => json!(["error", format!("{kind:?}"), message]),
    };
    println!("{}", json!({"verdict": verdict, "distinct": r.distinct, "generated": r.generated,
                         "depth": r.depth, "unchecked": r.unchecked}));
}
