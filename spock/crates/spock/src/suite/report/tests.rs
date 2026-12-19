use super::*;
use crate::suite::select::Subject;
use std::{fs, path::Path};

fn imported_warning(dir: &Path) -> (Case, CaseRun) {
    let lib = dir.join("lib.spock");
    fs::write(
        &lib,
        "struct Bag<T> { xs: Set<T> }
impl<T> Bag<T> {
    fn pick(self) -> T { choose p in self.xs { true } }
}
",
    )
    .unwrap();
    let source = "use lib;
type P;
struct State { bag: lib::Bag<P> }
impl State {
    action init() -> State { State { bag: lib::Bag { xs: {} } } }
    action next(self) -> State { require self.bag.pick() in self.bag.xs; self }
    fn ok(self) -> Bool { self.bag.xs.len() > 0 }
}
model m {
    type P = {a, b};
    init = State::init;
    next = State::next;
    invariants = [State::ok];
    symmetry = [P];
}
";
    let case = Case {
        spec: dir.join("main.spock").to_str().unwrap().into(),
        source: source.into(),
        parsed: Some(spock_syntax::parse(source).unwrap().into()),
        subject: Subject::Model("m".into()),
        #[cfg(feature = "experimental-diagnostics")]
        snapshot: Some(Default::default()),
    };
    fs::write(&case.spec, &*case.source).unwrap();
    let loaded = crate::suite::load::load(
        &case,
        "m",
        crate::suite::load::Binding::Concrete,
        Some(dir),
        false,
    )
    .unwrap_or_else(|error| panic!("{}", error.message));
    assert_eq!(loaded.warnings[0].code, "symmetry-choose");
    assert_eq!(loaded.warnings[0].diagnostic.file.as_deref(), lib.to_str());
    let report = spock_check::check(&loaded.program, &Default::default(), None).report;
    assert!(matches!(report.outcome, spock_engine::Outcome::InvariantViolated { .. }));
    let actual = Actual::Answered {
        program: Box::new(loaded.program),
        expect: loaded.expect,
        answer: Answer::Checked { report, cached: false, warnings: loaded.warnings },
    };
    (case, CaseRun { actual, notes: vec![] })
}

fn presentation() -> Presentation {
    Presentation {
        output: Output::JsonLines,
        grading: Grading::Expectations,
        proof: false,
        #[cfg(feature = "experimental-diagnostics")]
        diagnostics: true,
    }
}

#[test]
fn changed_import_cannot_split_a_utf8_character_in_a_warning() {
    let dir = tempfile::tempdir().unwrap();
    let (case, run) = imported_warning(dir.path());
    let lib = dir.path().join("lib.spock");
    let offset = fs::read_to_string(&lib).unwrap().find("choose").unwrap();
    fs::write(lib, format!("{}λ", " ".repeat(offset - 1))).unwrap();
    let record = actual_json(&case, &run, presentation());
    let report: serde_json::Value = serde_json::from_str(&record).unwrap();
    assert_eq!(report["outcome"]["kind"], "invariant");
    assert_eq!(report["warnings"][0]["code"], "symmetry-choose");
    assert!(report["warnings"][0]["location"].is_null());
}

#[cfg(feature = "experimental-diagnostics")]
#[test]
fn report_digest_survives_removal_of_an_import_after_stdout() {
    let dir = tempfile::tempdir().unwrap();
    let (case, run) = imported_warning(dir.path());
    let reporter = Reporter::new(presentation());
    let mut stdout = Vec::new();
    let cases = [case];
    let runs = [run];
    reporter.finish_output(&cases, &runs, 0.0, &mut stdout).unwrap();
    let record = stdout.strip_suffix(b"\n").unwrap();
    let report: serde_json::Value = serde_json::from_slice(record).unwrap();
    assert_eq!(report["warnings"][0]["location"]["line"], 3);
    let original = fs::read(dir.path().join("lib.spock")).unwrap();
    fs::remove_file(dir.path().join("lib.spock")).unwrap();
    let path = dir.path().join("out.jsonl");
    assert!(
        crate::suite::publication::publish(&path, 1, |artifact| {
            reporter.diagnostics(&cases, &runs, false, Some(artifact))
        })
        .unwrap()
    );
    let d: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert_eq!(d["code"], "check.invariant_false");
    assert_eq!(d["source"]["files"]["lib.spock"], sha256(&original));
    let expected = sha256(record);
    assert_eq!(d["evidence"][0]["sha256"], serde_json::json!(expected));
}
