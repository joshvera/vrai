use super::{case_inputs, json, manifest_goal, spock};
use std::fs;

const FLAG: &str = "--experimental-negated-guards";
const LOG: &str = "examples/effects/keyed_log.spock";

#[test]
fn requires_explicit_selection_and_rejects_walks_before_loading() {
    let help = spock(&["check", "--help"]);
    assert!(help.stdout.contains(FLAG) && help.stdout.contains("negated-guards"));
    for family in ["negated-guards", "guards,negated-guards,writes"] {
        let run = spock(&["check", "missing.spock", "--cover", family]);
        assert_eq!(run.code, 2, "{}", run.stderr);
        assert!(run.stderr.contains(FLAG), "{}", run.stderr);
        for (option, value) in
            [("--walk-seed", "1"), ("--walk-seeds", "1..2"), ("--walk-plans", "-")]
        {
            let run = spock(&[
                "check",
                "missing.spock",
                FLAG,
                "--cover",
                family,
                option,
                value,
                "--json",
            ]);
            assert_eq!(run.code, 2, "{}", run.stderr);
            assert!(run.stderr.contains("walk"), "{}", run.stderr);
        }
    }
    let (_, ordinary) = json(&["check", LOG, "--model", "mem", "--cover", "guards", FLAG]);
    assert_eq!(ordinary["coverage"]["guards"], json!([]));
    assert!(ordinary["coverage"].get("negated_guards").is_none());
}

#[test]
fn effectful_cases_round_trip_and_conflicts_preserve_the_file() {
    let dir = tempfile::tempdir().unwrap();
    let cases = dir.path().to_str().unwrap();
    let args =
        ["check", LOG, "--model", "mem", FLAG, "--cover", "negated-guards", "--cases", cases];
    let (code, report) = json(&args);
    assert_eq!(code, 0, "{report}");
    let coverage = &report["coverage"];
    assert!(coverage.get("guards").is_none());
    let goals = coverage["negated_guards"].as_array().unwrap();
    assert_eq!(goals.len(), 2);
    for goal in goals {
        assert_eq!(goal["status"], "reached");
        assert_eq!(goal["conditions"][0]["condition"], "self.round < 3");
        assert!(goal["conditions"][0]["at"]["line"].is_number());
        let action = goal["action"].as_str().unwrap();
        let row = manifest_goal(dir.path(), "negated_guard", action, None).unwrap();
        assert_eq!(row["id"], goal["id"]);
        let inputs = case_inputs(dir.path(), "negated_guard", action, None).unwrap();
        let inputs = inputs.as_array().unwrap();
        let trace = goal["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 4);
        assert_eq!(inputs.len(), trace.len());
        for (step, input) in trace[1..].iter().zip(inputs) {
            assert_eq!(
                input,
                &json!({"action":step["action"], "args":step["args"], "expect":"taken"})
            );
        }
        assert_eq!(
            inputs.last().unwrap(),
            &json!({"action":action, "args":goal["probe"]["args"], "expect":"refused"})
        );
    }
    let (code, checked) = json(&["cases", "check", cases]);
    assert_eq!(code, 0, "{checked}");
    assert_eq!(checked["agree"].as_array().unwrap().len(), 2);
    let (code, repeated) = json(&args);
    assert_eq!(code, 0);
    assert_eq!(repeated["coverage"]["cases"]["identical"].as_array().unwrap().len(), 2);
    let path = dir.path().join(format!("{}.json", goals[0]["id"].as_str().unwrap()));
    let mut case: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    case["inputs"][3]["expect"] = "taken".into();
    let changed = case.to_string();
    fs::write(&path, &changed).unwrap();
    assert_eq!(spock(&["cases", "check", cases]).code, 21);
    assert_eq!(spock(&args).code, 21);
    assert_eq!(fs::read_to_string(path).unwrap(), changed);
}

#[test]
fn mixed_families_keep_ids_and_merge_manifests() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("mixed.spock");
    let cases = dir.path().join("cases");
    let source = "
        struct S { n: Int }
        impl S {
            action init() -> S { S { n: 0 } }
            action inc(self) -> S { require self.n < 1; require self.n >= 0; S { n: 1 } }
            action next(self) -> S { self.inc() }
        }
        model m { init = S::init; next = S::next; deadlock = false; }
    ";
    fs::write(&spec, source).unwrap();
    let run = |families: &str| {
        let (code, report) = json(&[
            "check",
            spec.to_str().unwrap(),
            FLAG,
            "--cover",
            families,
            "--cases",
            cases.to_str().unwrap(),
        ]);
        assert_eq!(code, 0, "{report}");
        report["coverage"].clone()
    };
    let legacy = run("guards,writes");
    let single = run("negated-guards");
    let goal = &single["negated_guards"][0];
    assert_eq!(single["negated_guards"].as_array().unwrap().len(), 1);
    assert_eq!(goal["conditions"].as_array().unwrap().len(), 2);
    assert_ne!(legacy["guards"][0]["id"], goal["id"]);
    assert!(manifest_goal(&cases, "guard", "S::inc", None).is_some());
    let mixed = run("writes,negated-guards,guards,negated-guards");
    assert_eq!(mixed["searches"], 2);
    for family in ["guards", "writes"] {
        assert_eq!(mixed[family], legacy[family]);
    }
    assert_eq!(mixed["negated_guards"], single["negated_guards"]);
    fs::write(&spec, source.replace("self.n >= 0", "(self.n>=0)")).unwrap();
    assert_eq!(run("negated-guards")["negated_guards"][0]["id"], goal["id"]);
    fs::write(&spec, source.replace("self.n >= 0", "self.n >= -1")).unwrap();
    assert_ne!(run("negated-guards")["negated_guards"][0]["id"], goal["id"]);
}

#[test]
fn reports_empty_inventory_and_partial_search_without_fabricating_cases() {
    let args = ["check", "examples/effects/two_counters.spock", FLAG, "--cover", "negated-guards"];
    let (code, report) = json(&args);
    assert_eq!(code, 0, "{report}");
    assert_eq!(report["coverage"]["negated_guards"], json!([]));
    assert!(spock(&args).stdout.contains("0 of 0"));
    let (code, report) = json(&[
        "check",
        LOG,
        "--model",
        "tail",
        FLAG,
        "--cover",
        "negated-guards",
        "--max-distinct",
        "1",
    ]);
    assert_ne!(code, 0);
    let goals = report["coverage"]["negated_guards"].as_array().unwrap();
    assert_eq!(goals.len(), 2);
    for goal in goals {
        assert_eq!(goal["status"], "budget_exhausted");
        assert!(goal["searched_depth"].is_number());
        assert!(goal.get("probe").is_none());
    }
}

#[test]
fn unsupported_alternative_has_a_reason_and_no_case() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("partial.spock");
    let cases = dir.path().join("cases");
    fs::write(
        &spec,
        "
        type Node = 0..2;
        effect Storage {
            action new() -> Self;
            action save(self, n: Node) -> Self;
        }
        struct Disk { last: Node }
        impl Storage for Disk {
            action new() -> Disk { Disk { last: 0 } }
            action save(self, n: Node) -> Disk { require n == 0; Disk { last: n } }
        }
        struct State { disk: any Storage }
        impl State {
            action init() -> State { let disk = Storage::new(); State { disk } }
            action put(self, n: Node) -> State {
                any i: Node {
                    require i == n;
                    let disk = self.disk.save(n);
                    State { disk }
                }
            }
            action next(self) -> State { any n: Node { self.put(n) } }
        }
        model m { type Storage = Disk; init = State::init; next = State::next; deadlock = false; }
    ",
    )
    .unwrap();
    let (code, report) = json(&[
        "check",
        spec.to_str().unwrap(),
        FLAG,
        "--cover",
        "negated-guards",
        "--cases",
        cases.to_str().unwrap(),
    ]);
    assert_eq!(code, 0, "{report}");
    let goal = &report["coverage"]["negated_guards"][0];
    assert_eq!(goal["status"], "unsupported");
    assert!(goal["reason"].as_str().unwrap().contains("operation"));
    assert!(goal.get("probe").is_none());
    let row = manifest_goal(&cases, "negated_guard", "State::put", None).unwrap();
    assert_eq!(row["status"], "unsupported");
    assert!(row["case"].is_null());
}

#[test]
fn replay_requires_the_recorded_refusal_in_the_callers_domain() {
    let dir = tempfile::tempdir().unwrap();
    let cases = dir.path().join("cases");
    let c = cases.to_str().unwrap();
    let run =
        spock(&["check", LOG, "--model", "mem", FLAG, "--cover", "negated-guards", "--cases", c]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    let goal = manifest_goal(&cases, "negated_guard", "State::write", None).unwrap();
    let path = cases.join(goal["case"].as_str().unwrap());
    let original = fs::read(&path).unwrap();
    let case: serde_json::Value = serde_json::from_slice(&original).unwrap();
    let reject = |edited: &serde_json::Value| {
        fs::write(&path, edited.to_string()).unwrap();
        let (code, report) = json(&["cases", "check", c]);
        assert_eq!(code, 21, "{edited} {report}");
        assert_eq!(report["conflicts"].as_array().unwrap().len(), 1);
        assert_eq!(report["conflicts"][0]["case"], goal["case"]);
    };
    for args in [json!([]), json!([99]), json!(["0"]), json!([0, 1])] {
        let mut edited = case.clone();
        edited["inputs"].as_array_mut().unwrap().last_mut().unwrap()["args"] = args;
        reject(&edited);
    }
    let mut deleted = case.clone();
    deleted["inputs"].as_array_mut().unwrap().pop();
    reject(&deleted);
    let mut other = case.clone();
    other["inputs"].as_array_mut().unwrap().last_mut().unwrap()["action"] = "State::bump".into();
    reject(&other);
    let mut earlier = case.clone();
    earlier["inputs"].as_array_mut().unwrap().remove(0);
    reject(&earlier);
    fs::write(&path, original).unwrap();

    // The same action and guard, but next no longer offers the call at round 3.
    let source = include_str!("../../../../examples/effects/keyed_log.spock");
    let changed = dir.path().join("changed.spock");
    for model in [
        source.replace("any k: Node {", "require self.round < 3; any k: Node {"),
        source.replace("self.round < 3", "self.round <= 2"),
    ] {
        fs::write(&changed, model).unwrap();
        let (code, report) = json(&["cases", "check", c, "--spec", changed.to_str().unwrap()]);
        assert_eq!(code, 21, "{report}");
        assert_eq!(report["conflicts"].as_array().unwrap().len(), 2);
    }
}
