use serde_json::{Value, json};
use std::{fs, process::Command};

const LIB: &str = "struct State { x: Int }
impl State {
 action init() -> State { State { x: 0 } }
 action inc(self) -> State { Self { ..self, x: self.x + 1 } }
 fn ok(self) -> Bool { self.x > 0 }
}";
const MODEL: &str = "model m { init = State::init; next = State::inc; invariants = [State::ok]; }";

fn pair(files: &[(&str, &str)], args: &[&str], exit: i32) -> (Value, String) {
    let dir = tempfile::tempdir().unwrap();
    for (name, src) in files {
        fs::write(dir.path().join(name), src).unwrap();
    }
    let run = |extra: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_spock"))
            .current_dir(dir.path())
            .args(args)
            .args(["--json", "--no-cache", "main.spock"])
            .args(extra)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{out:?}");
        let mut report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["version"], 1);
        report.as_object_mut().unwrap().remove("seconds");
        (report, String::from_utf8(out.stderr).unwrap())
    };
    let (base, _) = run(&[]);
    let (report, text) = run(&["--diagnostics", "--diagnostics-json", "out.jsonl"]);
    assert_eq!(base, report);
    let d: Value =
        serde_json::from_slice(&fs::read(dir.path().join("out.jsonl")).unwrap()).unwrap();
    assert_eq!(d["version"], 1);
    assert_eq!(d["source"]["entry"], "main.spock");
    assert_eq!(d["model"]["name"], report["model"]);
    assert!(text.contains(&format!(
        "error [{}] main.spock · {} · {}",
        d["code"].as_str().unwrap(),
        report["model"].as_str().unwrap(),
        d["message"].as_str().unwrap()
    )));
    let ptr = d["evidence"][0]["pointer"].as_str().unwrap();
    assert!(text.contains(ptr) && report.pointer(ptr).is_some());
    for note in d["notes"].as_array().unwrap() {
        assert!(text.contains(note["text"].as_str().unwrap()));
    }
    (d, text)
}

#[test]
fn declaration_and_recorded_state_survive_grading() {
    let src = format!(
        "{}\n{}",
        LIB.replace(" fn ok", "\t/* λ */ fn ok"),
        MODEL.replace(" }", " expect = invariant(State::ok); }")
    )
    .replace('\n', "\r\n");
    for (args, exit) in [(vec!["check"], 0), (vec!["check", "--ignore-expect"], 12)] {
        let (d, text) = pair(&[("main.spock", &src)], &args, exit);
        assert_eq!(d["code"], "check.invariant_false");
        assert_eq!(d["detail"]["state"], 0);
        assert_eq!(d["span"]["lo"], src.find("fn ok").unwrap() + 3);
        assert_eq!(d["span"]["hi"], src.find("fn ok").unwrap() + 5);
        assert!(text.contains("main.spock:5:14"));
        assert_eq!(d["values"], json!([{"expr":"self.x","type":"Int","data":"0"}]));
        assert!(text.contains("self.x = 0"));
    }
}

#[test]
fn imported_declaration_never_uses_a_local_namesake() {
    let src = format!("use lib;\n{}\n{}", LIB, MODEL.replace("State::", "lib::State::"));
    let (d, text) = pair(&[("lib.spock", LIB), ("main.spock", &src)], &["check"], 1);
    assert_eq!(d["claim"]["module"], "lib.spock");
    assert!(text.contains("lib.spock"));
    assert!(d["span"].is_null());
}

#[test]
fn failed_bound_is_not_an_execution() {
    if Command::new("z3").arg("--version").output().is_err() {
        return;
    }
    let src = format!("{}\n{MODEL}", LIB.replace("> 0", ">= 0"));
    let (d, text) = pair(&[("main.spock", &src)], &["prove"], 15);
    assert_eq!(d["code"], "prove.overflow_bound");
    assert_eq!(d["detail"]["action"], "State::inc");
    assert!(d["claim"].is_null() && d["span"].is_null());
    assert_eq!(d["values"][0]["data"], i64::MAX.to_string());
    assert!(text.contains("pre.x = 9223372036854775807"));
}

#[test]
fn lost_update_keeps_trace_order_and_atom_bindings() {
    let src = include_str!("../../../specs/lost_update.spock");
    let (d, text) = pair(&[("main.spock", src)], &["check", "--model", "two_procs"], 1);
    assert_eq!(d["evidence"][0]["pointer"], "/trace/4");
    assert_eq!(d["span"]["line"], 39);
    if Command::new("sha256sum").arg("--version").output().is_ok() {
        assert_eq!(
            d["source"]["files"]["main.spock"],
            "a892674f3b74ffe0dfe0b5bc73d1745417abc4b67586dc22f075eda87155fd6b"
        );
        assert_eq!(d["evidence"][0]["sha256"].as_str().unwrap().len(), 64);
    }
    assert_eq!(d["model"]["bindings"]["Proc"], json!(["a", "b"]));
    let regs = &d["values"][2]["data"];
    assert_eq!(regs, &json!([["a", "0"], ["b", "0"]]));
    assert!(text.contains(&regs.to_string()));
}

#[test]
fn large_map_does_not_hide_integer_extremes() {
    let src = format!(
        "{}\n{MODEL}",
        LIB.replace("x: Int", "x: Int, table: Map<Int, Int>")
            .replace("x: 0", "x: -9223372036854775808, table: { i -> i for i in 1..=100 }")
    );
    let (d, text) = pair(&[("main.spock", &src)], &["check"], 1);
    assert_eq!(d["values"][0]["data"], i64::MIN.to_string());
    assert!(text.contains("self.x = -9223372036854775808"));
    assert!(text.contains("self.table unavailable"));
}

#[test]
fn errors_and_success_emit_no_findings_and_keep_status() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("ok.spock"), include_str!("../../../specs/lost_update.spock"))
        .unwrap();
    for (file, exit) in [("ok.spock", 0), ("missing.spock", 150)] {
        let output = format!("{file}.jsonl");
        let out = Command::new(env!("CARGO_BIN_EXE_spock"))
            .current_dir(dir.path())
            .args([
                "check",
                "--no-cache",
                "--model",
                "one_proc",
                "--diagnostics-json",
                &output,
                file,
            ])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit));
        assert!(fs::read(dir.path().join(output)).unwrap().is_empty());
    }
}
