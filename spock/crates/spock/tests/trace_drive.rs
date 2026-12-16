//! `spock trace drive` and `spock trace check --stream` (F0022): drive makes a run and checks it
//! as it goes, answered here by a cache written in the test; check judges one a line at a time.

use std::collections::BTreeMap;
use std::io::{BufRead as _, BufReader, Write as _};
use std::process::{Command, Stdio};

use serde_json::{Value, json};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const CACHE: &str = "crates/spock_trace/tests/drive/cache.spock";
const KEYS: [&str; 3] = ["a", "b", "c"];

/// A write-behind cache. `flush_skips` leaves that key held back on a flush, a bug.
#[derive(Default)]
struct Cache {
    disk: BTreeMap<String, Value>,
    held: BTreeMap<String, Value>,
    flush_skips: Option<&'static str>,
    empty_flush_answer: Option<Value>,
}

impl Cache {
    fn state(&self) -> Value {
        let of = |m: &BTreeMap<String, Value>| -> Value {
            KEYS.iter()
                .map(|k| (k.to_string(), m.get(*k).cloned().unwrap_or(Value::Null)))
                .collect()
        };
        json!({"durable": of(&self.disk), "pending": of(&self.held)})
    }

    fn apply(&mut self, action: &str, args: &[Value]) -> Value {
        match action {
            "State::put" => {
                self.held.insert(args[0].as_str().unwrap().into(), args[1].clone());
            }
            "State::flush" => {
                if self.held.is_empty()
                    && let Some(answer) = &self.empty_flush_answer
                {
                    return answer.clone();
                }
                let kept = self.flush_skips.and_then(|k| self.held.remove_entry(k));
                self.disk.append(&mut self.held);
                self.held.extend(kept);
            }
            other => return json!({"applied": "unsupported", "why": other}),
        }
        json!({"applied": "took", "state": self.state()})
    }
}

/// Run `spock trace drive` on the cache's `hook` model, answering it with fresh caches from
/// `fresh`: the requests it sent, its `done` report, and its exit code.
fn drive(fresh: impl Fn() -> Cache, extra: &[&str]) -> (Vec<Value>, Value, i32) {
    drive_seeds(fresh, "0..10", extra)
}

fn drive_seeds(fresh: impl Fn() -> Cache, seeds: &str, extra: &[&str]) -> (Vec<Value>, Value, i32) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(ROOT)
        .env_remove("SPOCK_DRIVE_SEED")
        .args(["trace", "drive", CACHE, "--model", "hook", "--seeds", seeds, "--steps", "12"])
        .args(extra)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spock runs");
    let mut answers = child.stdin.take().unwrap();
    let requests = BufReader::new(child.stdout.take().unwrap());
    let (mut seen, mut cache, mut done) = (Vec::new(), fresh(), Value::Null);
    for line in requests.lines() {
        let request: Value = serde_json::from_str(&line.unwrap()).expect("a request");
        seen.push(request.clone());
        let answer = if request.get("start").is_some() {
            cache = fresh();
            json!({"state": cache.state()})
        } else if let Some(apply) = request.get("apply") {
            cache.apply(apply["action"].as_str().unwrap(), apply["args"].as_array().unwrap())
        } else {
            if let Some(report) = request.get("done") {
                done = report.clone();
            }
            continue;
        };
        writeln!(answers, "{answer}").unwrap();
    }
    drop(answers);
    let code = child.wait().expect("spock exits").code().expect("an exit code");
    (seen, done, code)
}

#[test]
fn drive_streams_a_protocol_line_then_a_start_per_seed_and_a_report_last() {
    let (seen, done, code) = drive(Cache::default, &[]);
    assert_eq!(code, 0, "{done}");
    assert_eq!(seen[0]["protocol"], 1);
    let inputs = seen[0]["inputs"].as_array().unwrap();
    assert_eq!(inputs.len(), 7, "six puts and a flush: {inputs:?}");
    let starts: Vec<u64> =
        seen.iter().filter_map(|r| r.get("start")).map(|s| s["seed"].as_u64().unwrap()).collect();
    assert_eq!(starts, (0..10).collect::<Vec<_>>());
    assert!(seen.last().unwrap().get("done").is_some());
    assert_eq!(done["seeds_run"], 10);
    assert_eq!(done["steps"], 120);
}

#[test]
fn drive_gives_the_same_inputs_for_the_same_seeds() {
    let applied = |seen: Vec<Value>| -> Vec<Value> {
        seen.into_iter().filter_map(|r| r.get("apply").cloned()).collect()
    };
    let (first, _, _) = drive(Cache::default, &[]);
    let (again, _, _) = drive(Cache::default, &[]);
    assert_eq!(applied(first), applied(again));
}

#[test]
fn drive_fails_a_cache_whose_flush_skips_a_key_and_exits_14() {
    let (_, done, code) = drive(|| Cache { flush_skips: Some("c"), ..Cache::default() }, &[]);
    assert_eq!(code, 14, "{done}");
    assert_eq!(done["failure"], "conformance");
    let trace = done["trace"].as_str().unwrap();
    let last: Value = serde_json::from_str(trace.lines().last().unwrap()).unwrap();
    assert_eq!(last["action"], "State::flush", "{trace}");
    assert!(last["state"]["pending"]["c"] != Value::Null, "{trace}");
}

#[test]
fn drive_fails_a_coverage_gate_and_exits_16() {
    let (_, done, code) =
        drive(Cache::default, &["--max-stutters", "0", "--require-actions", "State::write_back"]);
    assert_eq!(code, 16, "{done}");
    assert_eq!(done["failure"], "coverage");
}

#[test]
fn drive_rejects_missing_post_state_even_when_a_flush_changes_nothing() {
    // Reusing the previous observation would make an empty flush look correct.
    for answer in [
        json!({"applied": "took"}),
        json!({"applied": "refused"}),
        json!({"applied": "took", "state": null}),
        json!({"applied": "refused", "state": null}),
    ] {
        let (_, done, code) =
            drive(|| Cache { empty_flush_answer: Some(answer.clone()), ..Cache::default() }, &[]);
        assert_eq!(code, 150, "{answer}: {done}");
        assert_eq!(done["failure"], "runtime", "{done}");
        assert!(done["message"].as_str().unwrap().contains("state"), "{done}");
    }
}

#[test]
fn drive_rejects_empty_seed_ranges_before_awarding_coverage() {
    for seeds in ["3..3", "4..3"] {
        let (_, done, code) = drive_seeds(
            Cache::default,
            seeds,
            &["--require-all-actions", "--require-all-fields", "--max-stutters", "0"],
        );
        assert_eq!(code, 16, "{seeds}: {done}");
        assert_eq!(done["failure"], "coverage", "{done}");
        assert!(done["message"].as_str().unwrap().contains("seed"), "{done}");
    }
}

#[test]
fn drive_reports_a_runtime_failure_when_the_library_hangs_up() {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(ROOT)
        .args(["trace", "drive", CACHE, "--model", "hook", "--seeds", "1"])
        .stdin(Stdio::null())
        .output()
        .expect("spock runs");
    assert_eq!(output.status.code(), Some(150));
    let last: Value = serde_json::from_slice(
        output.stdout.split(|b| *b == b'\n').rfind(|l| !l.is_empty()).unwrap(),
    )
    .unwrap();
    assert_eq!(last["done"]["failure"], "runtime");
}

#[test]
fn plans_are_a_line_of_driven_inputs_per_seed_and_check_accepts_them_run() {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(ROOT)
        .args([
            "trace", "drive", CACHE, "--model", "hook", "--seeds", "3..6", "--steps", "8",
            "--plans",
        ])
        .output()
        .expect("spock runs");
    assert!(output.status.success());
    let plans: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(plans.iter().map(|p| p["seed"].as_u64().unwrap()).collect::<Vec<_>>(), [3, 4, 5]);
    for plan in &plans {
        let mut cache = Cache::default();
        let mut run = vec![json!({"state": cache.state()}).to_string()];
        for input in plan["inputs"].as_array().unwrap() {
            let action = input["action"].as_str().unwrap();
            assert!(["State::put", "State::flush"].contains(&action), "{action}");
            let state = cache.apply(action, input["args"].as_array().unwrap())["state"].clone();
            run.push(json!({"action": action, "args": input["args"], "state": state}).to_string());
        }
        let verdicts = check_stream(&run);
        assert_eq!(verdicts.0, 0, "{plan}: {:?}", verdicts.1);
    }
}

/// `spock trace check --stream` of `lines` on the `hook` model: its exit code and answers.
fn check_stream(lines: &[String]) -> (i32, Vec<Value>) {
    let text: String = lines.iter().map(|l| format!("{l}\n")).collect();
    check_stream_bytes(text.as_bytes())
}

fn spawn_stream(stdout: Stdio) -> std::process::Child {
    Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(ROOT)
        .args(["trace", "check", "--stream", "--model", "hook", CACHE])
        .stdin(Stdio::piped())
        .stdout(stdout)
        .spawn()
        .expect("spock runs")
}

fn check_stream_bytes(input: &[u8]) -> (i32, Vec<Value>) {
    let mut child = spawn_stream(Stdio::piped());
    child.stdin.take().unwrap().write_all(input).unwrap();
    let output = child.wait_with_output().expect("spock runs");
    let answers = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    (output.status.code().unwrap(), answers)
}

#[test]
fn check_stream_fails_when_it_cannot_deliver_a_reply() {
    let init = json!({"state": Cache::default().state()});
    let flush =
        |cache: Cache| json!({"action": "State::flush", "args": [], "state": cache.state()});
    let mut lost = Cache::default();
    lost.disk.insert("a".into(), json!("x"));

    for (reply, trigger) in [
        ("diverges", Some(flush(lost))),
        ("took", Some(flush(Cache::default()))),
        ("matches", None),
    ] {
        #[cfg(unix)]
        let (mut child, reader) = {
            let (reader, writer) = std::os::unix::net::UnixStream::pair().unwrap();
            (spawn_stream(std::os::fd::OwnedFd::from(writer).into()), reader)
        };
        #[cfg(not(unix))]
        let (mut child, reader) = {
            let mut child = spawn_stream(Stdio::piped());
            let reader = child.stdout.take().unwrap();
            (child, reader)
        };
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(reader);
        writeln!(input, "{init}").unwrap();
        let mut line = String::new();
        output.read_line(&mut line).unwrap();
        let ack: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(ack["outcome"]["kind"], "took");

        // Model a parallel test forking just before close. The child can hold
        // this descriptor until exec, even with close-on-exec set.
        #[cfg(unix)]
        let _inherited = output.get_ref().try_clone().unwrap();
        // Dropping one pipe reader would still let a write succeed. Shut down
        // the shared endpoint before releasing the next input or EOF.
        #[cfg(unix)]
        output.get_ref().shutdown(std::net::Shutdown::Both).unwrap();
        drop(output);
        if let Some(event) = trigger {
            writeln!(input, "{event}").unwrap();
        }
        drop(input);
        assert_eq!(child.wait().unwrap().code(), Some(150), "undelivered {reply}");
    }
}

#[test]
fn check_stream_rejects_a_read_error_after_a_matching_prefix() {
    let mut input = json!({"state": Cache::default().state()}).to_string().into_bytes();
    // Invalid UTF-8 makes the stdin line reader fail before JSON parsing.
    input.extend_from_slice(b"\n\xff\n");
    let (code, answers) = check_stream_bytes(&input);
    assert_eq!(code, 150, "{answers:?}");
    assert_eq!(answers.len(), 2, "{answers:?}");
    assert_eq!(answers[0]["outcome"]["kind"], "took");
    let error = &answers[1]["outcome"];
    assert_eq!(error["kind"], "error", "{error}");
    assert!(error["message"].as_str().unwrap().contains("read"), "{error}");
}

#[test]
fn check_stream_answers_each_line_and_reports_at_the_first_that_does_not_follow() {
    let init = json!({"state": Cache::default().state()}).to_string();
    let mut lost = Cache::default();
    lost.disk.insert("a".into(), json!("x"));
    let bad = json!({"action": "State::flush", "args": [], "state": lost.state()}).to_string();
    let never = json!({"action": "State::flush", "args": [], "state": Cache::default().state()})
        .to_string();
    let (code, answers) = check_stream(&[init.clone(), bad, never]);
    assert_eq!(code, 14, "{answers:?}");
    assert_eq!(
        answers.len(),
        2,
        "took, then the report in place of the line that fails: {answers:?}"
    );
    assert_eq!(answers[0]["outcome"]["kind"], "took", "{answers:?}");
    assert_eq!(answers[1]["outcome"]["kind"], "diverges", "{answers:?}");
    assert_eq!(answers[1]["outcome"]["line"], 2, "{answers:?}");

    let (code, answers) = check_stream(&[init]);
    assert_eq!(code, 0, "{answers:?}");
}

#[test]
fn drive_runs_the_seed_the_environment_names_alone_and_starts_it_by_that_seed() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(ROOT)
        .env("SPOCK_DRIVE_SEED", "7")
        .args(["trace", "drive", CACHE, "--model", "hook", "--seeds", "0..3", "--steps", "2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spock runs");
    let mut answers = child.stdin.take().unwrap();
    let mut starts = Vec::new();
    for line in BufReader::new(child.stdout.take().unwrap()).lines() {
        let request: Value = serde_json::from_str(&line.unwrap()).unwrap();
        if let Some(start) = request.get("start") {
            starts.push(start["seed"].as_u64().unwrap());
            writeln!(answers, "{}", json!({"state": Cache::default().state()})).unwrap();
        } else if request.get("apply").is_some() {
            writeln!(answers, "{}", json!({"applied": "unsupported"})).unwrap();
        }
    }
    drop(answers);
    assert!(child.wait().unwrap().success());
    assert_eq!(starts, [7]);
}

mod omissions {
    use super::*;

    const SPEC: &str = r#"
        struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action send(self, tag: Option<String>) -> State { self }
            action skip(self, n: Int) -> State { self }
            action bump(self) -> State { State { n: self.n + 1 } }
            action locked(self) -> State { require self.n > 0; self }
            action absent(self) -> State { any { self.send(None), self.skip(self.n) } }
            action mixed(self) -> State { any { self.send(None), self.bump(), self.skip(self.n) } }
        }
        model all_omitted { init = State::init; next = State::absent; }
        model partial { init = State::init; next = State::mixed; }
        model supported { init = State::init; next = State::bump; }
        model empty { init = State::init; next = State::bump; inputs = []; }
        model disabled { init = State::init; next = State::locked; }
    "#;

    fn run(model: &str, extra: &[&str]) -> (i32, Vec<Value>, String) {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("actions.spock"), SPEC).unwrap();
        let replies = dir.path().join("replies");
        let reply = if model == "disabled" {
            json!({"applied":"refused","state":{"n":0}})
        } else {
            json!({"applied":"took","state":{"n":1}})
        };
        let start = json!({"state":{"n":0}});
        std::fs::write(&replies, format!("{start}\n{reply}\n")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_spock"))
            .current_dir(dir.path())
            .env_remove("SPOCK_DRIVE_SEED")
            .env_remove("SPOCK_DRIVE_DUMP")
            .args([
                "trace",
                "drive",
                "actions.spock",
                "--model",
                model,
                "--seeds",
                "0",
                "--steps",
                "1",
            ])
            .args(extra)
            .stdin(std::fs::File::open(replies).unwrap())
            .output()
            .unwrap();
        let requests = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        (output.status.code().unwrap(), requests, String::from_utf8(output.stderr).unwrap())
    }

    fn assert_reasons(message: &str) {
        for reason in [
            "State::send: input enumeration does not support String",
            "State::skip: an Int argument has no finite list of values",
        ] {
            assert!(message.contains(reason), "missing {reason} in {message:?}");
        }
    }

    #[test]
    fn all_omitted_is_a_spec_error_before_the_handshake() {
        let (code, requests, stderr) = run("all_omitted", &[]);
        assert_eq!(code, 150, "{requests:?} {stderr}");
        assert_eq!(requests.len(), 1, "{requests:?}");
        let done = &requests[0]["done"];
        assert_eq!(done["failure"], "spec");
        assert_reasons(done["message"].as_str().unwrap());
        assert_reasons(&stderr);
    }

    #[test]
    fn partial_alphabet_warns_and_drives_the_same_supported_inputs() {
        let (code, supported, quiet) = run("supported", &[]);
        assert_eq!(code, 0, "{quiet}");
        assert!(quiet.is_empty(), "{quiet}");
        let bump = json!({"action":"State::bump","args":[]});
        assert_eq!(supported[0], json!({"protocol":1,"inputs":[bump]}));
        assert_eq!(supported[1], json!({"start":{"seed":0}}));
        assert_eq!(supported[2], json!({"apply":bump}));
        assert_eq!(supported[3]["done"]["steps"], 1);
        assert_eq!(supported[3]["done"]["unsupported"], 0);

        let (code, mixed, stderr) = run("partial", &[]);
        assert_eq!(code, 0, "{stderr}");
        assert_eq!(mixed, supported);
        assert_reasons(&stderr);
    }

    #[test]
    fn empty_and_disabled_inputs_are_not_omissions() {
        let (code, empty, stderr) = run("empty", &[]);
        assert_eq!(code, 0, "{stderr}");
        assert!(stderr.is_empty(), "{stderr}");
        assert_eq!(empty[0], json!({"protocol":1,"inputs":[]}));
        assert_eq!(empty[1], json!({"start":{"seed":0}}));
        assert_eq!(empty[2]["done"]["steps"], 0);

        let (code, disabled, stderr) = run("disabled", &[]);
        assert_eq!(code, 0, "{stderr}");
        assert!(stderr.is_empty(), "{stderr}");
        assert_eq!(disabled[2]["apply"]["action"], "State::locked");
        assert_eq!(disabled[3]["done"]["refused"], 1);
    }

    #[test]
    fn capture_still_requires_every_action() {
        for model in ["all_omitted", "partial"] {
            let (code, requests, stderr) = run(model, &["--capture", "sealed"]);
            assert_eq!(code, 150, "{stderr}");
            assert!(requests.is_empty(), "{requests:?}");
            assert!(stderr.contains("capture requires a complete alphabet"), "{stderr}");
        }
    }
}
