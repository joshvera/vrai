// Experimental #273. The focused recipe captures four streams. This exercises
// Adapter + Session directly, without Drive::run or its diagnostic reload.
#![cfg(feature = "check")]

include!("../../../../research/same-model-demo/scalar/drive.rs");

#[cfg(test)]
mod session_test {
    use super::*;
    use serde_json::json;
    use spock_engine::{Backend, Options, Outcome, State, Value as Field, trace};
    use spock_ir::{ActionId, Program};
    use std::{fs, io::Write, path::PathBuf};

    const FILE: &str = "capture.spock";
    const SOURCE: &str = include_str!("../../../../research/same-model-demo/scalar/capture.spock");
    const MODEL: &str = "demo";
    const PROPERTY: &str = "S::safe";
    const IR: &[u8] = include_bytes!("../../spock_engine/tests/scalar_panel_two/two.json");

    fn pinned(p: &Program) -> bool {
        // Export order matches search::scalar_panel_two. Serde skips total_actions.
        serde_json::to_value(p).unwrap().to_string().as_bytes() == IR
            && p.total_actions == [ActionId(0), ActionId(1)]
    }

    fn diagnostic_file(root: &std::path::Path, label: &str, source: &str) -> PathBuf {
        let dir = root.join(label);
        fs::create_dir(&dir).unwrap();
        let path = dir.join(FILE);
        fs::File::create_new(&path).unwrap().write_all(source.as_bytes()).unwrap();
        path
    }

    fn check_failure(report: &trace::Report, capacity: i64, start: &State, witness: &State) {
        assert_eq!((report.matched, report.most, report.generated), (1, 1, 2));
        let path = report.outcome.behavior();
        assert_eq!(path[0].event, Some(0));
        assert_eq!(&path[0].state, start);
        match (&report.outcome, capacity) {
            (trace::Outcome::InvariantViolated { name, at: 1, .. }, 2) => {
                assert_eq!(name, PROPERTY);
                assert_eq!(path.len(), 2);
                assert_eq!(path[1].event, Some(1));
                assert_eq!(&path[1].state, witness);
            }
            (trace::Outcome::Diverges { at: 1, misses, .. }, 1) => {
                assert_eq!(path.len(), 1);
                assert_eq!(misses.len(), 1);
                assert_eq!(misses[0].from.as_ref(), Some(start));
                assert_eq!(
                    misses[0].why,
                    trace::Why::Differs {
                        step: Some(witness.clone()),
                        differences: vec![trace::Difference {
                            path: vec![trace::Select::Field(0)],
                            spec: Some(Field::Int(2)),
                            seen: Some(Field::Int(1)),
                        }],
                    }
                );
            }
            other => panic!("unexpected classification {other:?}"),
        }
    }

    fn render(diagnostic: &std::path::Path, text: &str, trial: usize, capacity: i64) -> Value {
        match spock_trace::check_str(diagnostic, Some(MODEL), text) {
            Ok(m) => {
                assert_eq!((trial, capacity, m.lines, m.stutters), (1, 1, 2, 0));
                assert!(m.actions.contains(STEP));
                json!({"matched":m.lines,"actions":m.actions})
            }
            Err(e) => {
                assert_eq!(e.line, Some(2));
                let reason = match (trial, capacity) {
                    (0, 2) => "invariant S::safe is violated at line 2",
                    (0, 1) => "the spec's S::step gives n = 2, and the line says n = 1",
                    (1, 2) => "the spec's S::step gives n = 1, and the line says n = 2",
                    _ => panic!("unexpected rejection {e}"),
                };
                assert!(e.to_string().contains(reason), "{e}");
                json!({"rejected":e.line,"message":e.to_string()})
            }
        }
    }

    #[test]
    fn same_program_survives_reset_and_crossed_diagnostics() {
        let load = |source: &str| spock_types::load_all(FILE, source, Some(MODEL)).unwrap();
        let program = &load(SOURCE);
        assert!(pinned(program));
        // A deserialized export lacks the inferred totals.
        let projection: Program = serde_json::from_slice(IR).unwrap();
        assert_eq!(
            serde_json::to_value(&projection).unwrap(),
            serde_json::to_value(program).unwrap()
        );
        assert!(projection.total_actions.is_empty());
        assert!(!pinned(&projection));
        assert_eq!(program.model.name, MODEL);
        let [invariant] = program.model.invariants.as_slice() else {
            panic!("expected one invariant")
        };
        assert_eq!(program.fns[invariant.index()].name, PROPERTY);
        let one = SOURCE.replace("let x = 2;", "let x = 1;");
        assert!(!pinned(&load(&one)));
        assert!(!pinned(&load(&SOURCE.replace("[S::safe]", "[S::allowed]"))));
        assert!(!pinned(&load(&SOURCE.replace("self.n < 2", "self.n < 1"))));
        // Keep focused output separate from cargo messages. The broad suite
        // has no evidence directory and uses a private temporary directory.
        let scratch;
        let root = match std::env::var_os("SPOCK_SCALAR_SESSION_DIR") {
            Some(dir) => PathBuf::from(dir),
            None => {
                scratch = tempfile::tempdir().unwrap();
                scratch.path().to_owned()
            }
        };
        let mut stream = fs::File::create_new(root.join("session.jsonl")).unwrap();
        let exact = diagnostic_file(&root, "two", SOURCE);
        let crossed = diagnostic_file(&root, "one", &one);

        let backend = Backend::default();
        let search = Options { workers: 1, ..Options::default() };
        let options = trace::Options { max_states: 1 };
        let checked = spock_engine::check_on(program, &search, backend);
        let Outcome::InvariantViolated { name, trace } = &checked.outcome else {
            panic!("unexpected search {checked:?}")
        };
        assert_eq!(name, PROPERTY);
        assert_eq!(checked.depth, 2);
        assert!(checked.unchecked.is_empty());
        let [start, witness] = trace.as_slice() else { panic!("unexpected trace {trace:?}") };
        assert_eq!(start.fields, [Field::Int(0)]);
        assert_eq!(witness.action, Some(program.model.next));
        assert!(witness.args.is_empty());
        assert_eq!(witness.fields, [Field::Int(2)]);
        let mut session = trace::Session::open_on(program, &options, backend).unwrap();
        writeln!(
            stream,
            "{}",
            json!({
                "backend":format!("{backend:?}"), "file":FILE, "source":SOURCE,
                "model":program.model.name, "invariant":name, "ir":program,
                "total_actions":program.total_actions, "workers":search.workers,
                "session":options, "checked":checked,
            })
        )
        .unwrap();

        let event = |line: &str, number| {
            spock_types::trace_line(program, line, number, number == 1).unwrap()
        };
        // The real adapter offers a single input. Seed 273 identifies its
        // replay, with no random choice. Capacity one seeds the wrong step.
        let seeds = spock_trace::drive::replayed(SEED..SEED + 1);
        assert_eq!(seeds, 273..274);
        for (pair, capacity) in [2, 1, 2].into_iter().enumerate() {
            let mut original = None;
            for (trial, diagnostic) in [&exact, &crossed].into_iter().enumerate() {
                session.reset();
                assert_eq!(session.matched(), 0);
                assert!(session.behavior().unwrap().is_empty());
                let mut subject = Subject { counter: Counter::default(), capacity };
                let initial = subject.observe().unwrap();
                assert_eq!(initial, json!({"n":0}));
                let first = json!({"state":initial}).to_string();
                assert_eq!(session.push(&event(&first, 1)).unwrap(), 1);
                let [input] =
                    subject.inputs().try_into().unwrap_or_else(|_| panic!("expected one input"));
                assert_eq!(input, Input { action: STEP.into(), args: json!([]) });
                let offer = json!({"action":input.action,"args":input.args});
                let enabled = session.enabled(&event(&offer.to_string(), 2)).unwrap();
                assert_eq!(
                    (enabled.holds, enabled.enabled, enabled.candidates),
                    (trace::Holds::All, 1, 1)
                );
                assert_eq!(subject.apply(&input).unwrap(), Applied::Took);
                assert!(subject.saw().unwrap().is_empty());
                let seen = subject.observe().unwrap();
                assert_eq!(seen, json!({"n":capacity}));
                let second =
                    json!({"action":input.action,"args":input.args,"state":seen}).to_string();
                let report = session.push(&event(&second, 2)).unwrap_err();
                let text = format!("{first}\n{second}");
                // Save the original typed failure before any path-based rendering.
                writeln!(
                    stream,
                    "{}",
                    json!({
                        "pair":pair, "trial":trial, "seed":seeds.start, "capacity":capacity,
                        "input":offer, "enabled":enabled, "trace":text, "push":report,
                    })
                )
                .unwrap();
                check_failure(&report, capacity, start, witness);
                assert_eq!(session.matched(), 1);
                assert_eq!(session.behavior().unwrap(), &report.outcome.behavior()[..1]);

                // The second file reverses the invariant diagnosis for 2
                // and even accepts 1. It never supplies the session verdict.
                let rendered = render(diagnostic, &text, trial, capacity);
                writeln!(
                    stream,
                    "{}",
                    json!({"pair":pair, "trial":trial, "diagnostic":diagnostic, "result":rendered})
                )
                .unwrap();
                let evidence = (input, text, enabled, report.outcome);
                if let Some(saved) = &original {
                    assert_eq!(saved, &evidence);
                } else {
                    original = Some(evidence);
                }
            }
        }
    }
}
