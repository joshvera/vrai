#![cfg(feature = "experimental-diagnostics")]

use serde_json::{Value, json};
use std::{fs, process::Command};

#[path = "diagnostics/publication.rs"]
mod publication;

const LIB: &str = "struct State { x: Int }
impl State {
 action init() -> State { State { x: 0 } }
 action inc(self) -> State { Self { ..self, x: self.x + 1 } }
 fn ok(self) -> Bool { self.x > 0 }
}";
const MODEL: &str = "model m { init = State::init; next = State::inc; invariants = [State::ok]; }";

fn assert_digest(bytes: &[u8], d: &Value) {
    use sha2::{Digest, Sha256};
    assert_eq!(d["evidence"][0]["sha256"], format!("{:x}", Sha256::digest(bytes)));
}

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
        (report, String::from_utf8(out.stderr).unwrap(), out.stdout)
    };
    let (base, _, _) = run(&[]);
    let (report, text, stdout) = run(&["--diagnostics", "--diagnostics-json", "out.jsonl"]);
    assert_eq!(base, report);
    let d: Value =
        serde_json::from_slice(&fs::read(dir.path().join("out.jsonl")).unwrap()).unwrap();
    assert_eq!(d["version"], 1);
    assert_digest(stdout.strip_suffix(b"\n").unwrap(), &d);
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
    assert!(d["span"].is_null(), "import offsets must never index the entry");
    assert_eq!(d["claim"]["declaration"]["file"], "lib.spock");
    assert_eq!(d["claim"]["declaration"]["lo"], LIB.find("fn ok").unwrap() + 3);
    assert_eq!(d["claim"]["declaration"]["line"], 5);
    assert!(text.contains("lib.spock:5:5"));
    let graph = d["source"]["graph"].as_str().unwrap();
    assert_eq!(graph.len(), 64);
    let edited = format!("// λ\n{LIB}");
    let (changed, _) = pair(&[("lib.spock", &edited), ("main.spock", &src)], &["check"], 1);
    assert_ne!(changed["source"]["graph"], graph);
    assert_eq!(changed["source"]["files"]["main.spock"], d["source"]["files"]["main.spock"]);
    assert_ne!(changed["source"]["files"]["lib.spock"], d["source"]["files"]["lib.spock"]);
    assert_eq!(changed["claim"]["declaration"]["line"], 6);
    // Independent reference from the evidence collector's sorted ASCII JSON encoding.
    assert_eq!(
        changed["source"]["graph"],
        "493605423225b23a02aa707be785a61f42f921d9144b46809840b510103b1561"
    );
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
    assert_eq!(d["claim"]["kind"], "action");
    assert_eq!(d["claim"]["member"], "inc");
    assert_eq!(d["span"]["precision"], "declaration");
    assert_eq!(d["span"]["lo"], src.find("action inc").unwrap() + 7);
    assert_eq!(d["values"][0]["data"], i64::MAX.to_string());
    assert!(text.contains("pre.x = 9223372036854775807"));
}

#[test]
fn lost_update_keeps_trace_order_and_atom_bindings() {
    let src = include_str!("../../../specs/lost_update.spock");
    let (d, text) = pair(&[("main.spock", src)], &["check", "--model", "two_procs"], 1);
    assert_eq!(d["evidence"][0]["pointer"], "/trace/4");
    assert_eq!(d["span"]["line"], 39);
    assert_eq!(
        d["source"]["files"]["main.spock"],
        "a892674f3b74ffe0dfe0b5bc73d1745417abc4b67586dc22f075eda87155fd6b"
    );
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
        assert!(fs::read(dir.path().join(&output)).unwrap().is_empty());
        let status = if exit == 0 { "success" } else { "execution_failed" };
        publication::assert_empty(&out, &output, status);
    }
}

#[test]
fn generated_law_failure_is_not_a_source_invariant() {
    let dir = tempfile::tempdir().unwrap();
    let garage = include_str!("fixtures/pure_traits/garage.spock");
    let broken = garage.replace("Lww { ts: self.ts, v: self.v.merge(o.v) }", "self");
    assert_ne!(broken, garage);
    fs::write(dir.path().join("garage.spock"), broken).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir.path())
        .args([
            "check",
            "--no-cache",
            "--model",
            "mc_laws",
            "--diagnostics",
            "--diagnostics-json",
            "out.jsonl",
            "garage.spock",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("invariant Laws::Crdt_commutative_"));
    assert!(fs::read(dir.path().join("out.jsonl")).unwrap().is_empty());
    assert!(!String::from_utf8_lossy(&out.stderr).contains("check.invariant_false"));
    publication::assert_empty(&out, "out.jsonl", "unsupported");
}

fn entry_identity(name: &str, absolute_root: bool) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("specs");
    fs::create_dir(&root).unwrap();
    fs::write(root.join(name), include_str!("../../../specs/lost_update.spock")).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
    cmd.current_dir(dir.path()).arg("check");
    if absolute_root {
        cmd.arg("--root").arg(root.canonicalize().unwrap());
    }
    let out = cmd
        .args([
            "--no-cache",
            "--model",
            "two_procs",
            "--diagnostics",
            "--diagnostics-json",
            "out.jsonl",
            &format!("specs/{name}"),
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let d: Value =
        serde_json::from_slice(&fs::read(dir.path().join("out.jsonl")).unwrap()).unwrap();
    assert_eq!(d["source"]["entry"], name);
    assert_eq!(d["claim"]["module"], name);
    assert_eq!(d["span"]["file"], name);
    assert_eq!(d["span"]["line"], 39);
    assert!(String::from_utf8_lossy(&out.stderr).contains(&format!("{name}:39:")));
    assert_eq!(
        d["source"]["files"][name],
        "a892674f3b74ffe0dfe0b5bc73d1745417abc4b67586dc22f075eda87155fd6b"
    );
}

#[test]
fn absolute_root_with_relative_entry() {
    entry_identity("lost_update.spock", true);
}

#[cfg(unix)]
#[test]
fn literal_double_colon_is_one_file_component() {
    entry_identity("a::b.spock", false);
}

#[test]
fn unsupported_check_modes_reject_both_renderers() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("main.spock"), format!("{LIB}\n{MODEL}")).unwrap();
    for mode in [
        "--arms",
        "--symbolic",
        "--ir",
        "--ir-json=ir.json",
        "--cover=guards",
        "--certificate=cert.json",
    ] {
        for args in [&["--diagnostics-json", "out.jsonl"][..], &["--diagnostics"]] {
            let out = Command::new(env!("CARGO_BIN_EXE_spock"))
                .current_dir(dir.path())
                .args(["check", mode])
                .args(args)
                .arg("main.spock")
                .output()
                .unwrap();
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(2), "{mode} {args:?}: {err}");
            assert!(
                err.contains(args[0]) && err.contains(mode.split('=').next().unwrap()),
                "{err}"
            );
            assert!(!dir.path().join("out.jsonl").exists());
        }
    }
}

#[test]
fn digests_follow_suite_order_across_a_success_and_user_defined_laws_names() {
    let dir = tempfile::tempdir().unwrap();
    let src = include_str!("../../../specs/lost_update.spock").replace("State", "Laws");
    fs::write(dir.path().join("main.spock"), format!("{src}\nmodel mc_laws {{ ..two_procs; }}"))
        .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir.path())
        .args([
            "check",
            "--no-cache",
            "--workers",
            "2",
            "--json",
            "--diagnostics-json",
            "out.jsonl",
            "main.spock",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stdout = String::from_utf8(out.stdout).unwrap();
    let reports: Vec<_> = stdout.lines().collect();
    assert_eq!(reports.len(), 3);
    let findings = fs::read_to_string(dir.path().join("out.jsonl")).unwrap();
    assert_eq!(findings.lines().count(), 2);
    for (line, (index, model)) in findings.lines().zip([(0, "two_procs"), (2, "mc_laws")]) {
        let d: Value = serde_json::from_str(line).unwrap();
        assert_eq!(d["model"]["name"], model);
        assert_eq!(d["claim"]["owner"], "Laws");
        assert_digest(reports[index].as_bytes(), &d);
    }
}

#[test]
fn diagnostics_reject_contract_dispatch_before_enumeration() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("counter.spock"), include_str!("fixtures/contracts/counter.spock"))
        .unwrap();
    for command in [&["check"][..], &[]] {
        for args in [&["--diagnostics-json", "counter.spock/out.jsonl"][..], &["--diagnostics"]] {
            let out = Command::new(env!("CARGO_BIN_EXE_spock"))
                .current_dir(dir.path())
                .args(command)
                .args(["--contract-feasibility", "--model", "counter", "counter.spock"])
                .args(args)
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(out.stdout.is_empty());
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(err.contains("--contract-feasibility") && err.contains(args[0]), "{err}");
        }
    }
}

#[test]
fn diagnostics_reject_remote_suites_before_collecting_artifacts() {
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("cloud.json");
    // Exercise real target selection without opening a socket. An empty project
    // would fail artifact discovery if either command reached cloud dispatch.
    fs::write(&config, r#"{"endpoint":"http://127.0.0.1:0","default":true}"#).unwrap();
    let run = |command: &[&str], target: &[&str], renderer: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_spock"))
            .current_dir(dir.path())
            .env("SPOCK_CLOUD_CONFIG", &config)
            .args(command)
            .args(target)
            .args([".", "--json", "--no-cache"])
            .args(renderer)
            .output()
            .unwrap()
    };
    let file = ["--diagnostics-json", "out.jsonl"];
    let mut missed = Vec::new();
    for command in [&["check"][..], &[], &["prove"]] {
        for target in [&[][..], &["--cloud"]] {
            for renderer in [&file[..], &["--diagnostics"]] {
                let out = run(command, target, renderer);
                assert_eq!(out.status.code(), Some(150), "{out:?}");
                assert!(out.stdout.is_empty());
                let err = String::from_utf8_lossy(&out.stderr);
                if !err.contains("diagnostics") || !err.contains("--local") {
                    missed.push(format!("{command:?} {target:?} {renderer:?}: {err}"));
                }
                assert!(!dir.path().join("out.jsonl").exists());
            }
        }
    }
    assert!(missed.is_empty(), "{}", missed.join("\n"));
    fs::write(dir.path().join("main.spock"), include_str!("../../../specs/lost_update.spock"))
        .unwrap();
    let local = run(&["check"], &["--local", "--model", "one_proc"], &file);
    assert!(local.status.success(), "{local:?}");
    assert!(dir.path().join("out.jsonl").is_file());
    assert!(String::from_utf8_lossy(&local.stderr).contains("vrai.diagnostics-publication/1"));
}
