use super::{case_inputs, json, manifest_goal, spock, spock_in};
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
    assert_eq!(fs::read_to_string(&path).unwrap(), changed);
    fs::write(&path, "{").unwrap();
    assert_eq!(spock(&args).code, 21);
    assert_eq!(fs::read_to_string(path).unwrap(), "{");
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
fn replay_requires_refusal_in_every_compatible_initial_state() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("ambiguous.spock");
    let cases = dir.path().join("cases");
    let c = cases.to_str().unwrap();
    fs::write(
        &spec,
        "
        struct S { n: Int }
        impl S {
            action init() -> S { any n in 0..=1 { S { n } } }
            action attempt(self) -> S { require self.n == 1; self }
            action next(self) -> S { self.attempt() }
        }
        model m { init = S::init; next = S::next; deadlock = false; }
        ",
    )
    .unwrap();
    let run =
        spock(&["check", spec.to_str().unwrap(), FLAG, "--cover", "negated-guards", "--cases", c]);
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    let inputs = case_inputs(&cases, "negated_guard", "S::attempt", None).unwrap();
    assert_eq!(inputs, json!([{"action":"S::attempt", "args":[], "expect":"refused"}]));

    // F0001: the empty prefix also admits n = 1, where the action is taken.
    let (code, report) = json(&["cases", "check", c]);
    assert_eq!(code, 21, "{report}");
    assert_eq!(report["conflicts"][0]["input"], 0, "{report}");
}

const PREFIX: &str = "
    struct S { n: Int }
    impl S {
        action init() -> S { S { n: 2 } }
        action pick(self) -> S { any n in {0, 1} { S { n } } }
        action attempt(self) -> S { require self.n == 1 || self.n == 2; self }
        action next(self) -> S { any { self.pick(), self.attempt() } }
        fn start(self) -> Bool { self.n == 2 }
        fn keep(self, after: S) -> Bool { after.n == self.n }
        fn allowed(self) -> Bool { self.n != 1 }
        fn change(self, after: S) -> Bool { after.n != self.n }
        fn to_zero(self, after: S) -> Bool { after.n == 0 && after.n != self.n }
        fn key(self) -> Int { 0 }
    }
    model m { init = S::init; next = S::next; deadlock = false; }
";

fn generate_refusal(root: &std::path::Path, source: &str) -> serde_json::Value {
    let spec = root.join("model.spock");
    let cases = root.join("cases");
    fs::write(&spec, source).unwrap();
    let run = spock(&[
        "check",
        spec.to_str().unwrap(),
        FLAG,
        "--cover",
        "negated-guards",
        "--cases",
        cases.to_str().unwrap(),
    ]);
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    case_inputs(&cases, "negated_guard", "S::attempt", None).unwrap()
}

fn replay_against(root: &std::path::Path, model: &str, conflict: Option<usize>) {
    let spec = root.join("changed.spock");
    fs::write(&spec, model).unwrap();
    let run = spock(&[
        "cases",
        "check",
        root.join("cases").to_str().unwrap(),
        "--spec",
        spec.to_str().unwrap(),
        "--json",
    ]);
    let expected = if conflict.is_some() { 21 } else { 0 };
    assert_eq!(run.code, expected, "{model}\n{}{}", run.stdout, run.stderr);
    let report: serde_json::Value = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(report["cases"], 1, "{report}");
    if let Some(index) = conflict {
        assert_eq!(report["conflicts"][0]["input"], index, "{report}");
        assert_eq!(report["agree"], json!([]));
    } else {
        assert_eq!(report["agree"].as_array().unwrap().len(), 1);
    }
}

fn prefix_case() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    assert_eq!(
        generate_refusal(dir.path(), PREFIX),
        json!([
            {"action":"S::pick", "args":[], "expect":"taken"},
            {"action":"S::attempt", "args":[], "expect":"refused"}
        ])
    );
    dir
}

fn constrained(rule: &str) -> String {
    PREFIX.replace("deadlock = false;", &format!("deadlock = false; {rule}"))
}

#[test]
fn replay_checks_all_states_after_a_nondeterministic_prefix() {
    let dir = prefix_case();
    replay_against(dir.path(), &PREFIX.replace("{0, 1}", "{0, 3}"), None);
    replay_against(dir.path(), PREFIX, Some(1));
}

fn excluded_prefix(rule: &str) {
    let dir = prefix_case();
    let model = constrained(rule);
    let spec = dir.path().join("limited.spock");
    fs::write(&spec, &model).unwrap();
    let (code, report) =
        json(&["check", spec.to_str().unwrap(), FLAG, "--cover", "negated-guards"]);
    assert_eq!(code, 0, "{report}");
    let goal = &report["coverage"]["negated_guards"][0];
    assert_eq!(goal["status"], "unreachable_within_constraints", "{report}");
    assert!(goal.get("probe").is_none());
    replay_against(dir.path(), &model, Some(0));
}

#[test]
fn replay_rejects_a_prefix_excluded_by_a_state_constraint() {
    excluded_prefix("constraints = [S::start];");
}

#[test]
fn replay_rejects_a_prefix_excluded_by_a_step_constraint() {
    excluded_prefix("step_constraints = [S::keep];");
}

#[test]
fn replay_cannot_turn_an_excluded_hidden_step_into_a_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let model = constrained("hidden = [S::pick];").replace("{0, 1}", "{0}");
    assert_eq!(generate_refusal(dir.path(), &model)[0]["expect"], "either");
    replay_against(dir.path(), &model, None);
    // The new initial state itself refuses attempt. But pick is enabled,
    // and its only successor is excluded, so the prefix cannot stay here.
    let limited =
        model.replace("n: 2", "n: 3").replace("deadlock", "step_constraints = [S::keep]; deadlock");
    replay_against(dir.path(), &limited, Some(0));
}

#[test]
fn replay_constrains_only_the_real_prefix() {
    let dir = prefix_case();
    for rule in ["constraints = [S::allowed];", "step_constraints = [S::to_zero];"] {
        // Only n = 0 remains. The final probe need not satisfy a non-stutter constraint.
        replay_against(dir.path(), &constrained(rule), None);
    }
    // Both prefix states remain. Excluding the accepting stutter at 1 cannot disable it.
    replay_against(dir.path(), &constrained("step_constraints = [S::change];"), Some(1));
}

#[test]
fn replay_requires_a_nonempty_concrete_initial_frontier() {
    let dir = tempfile::tempdir().unwrap();
    let source = PREFIX.replace("S { n: 2 }", "S { n: 0 }");
    assert_eq!(generate_refusal(dir.path(), &source).as_array().unwrap().len(), 1);
    replay_against(
        dir.path(),
        &source.replace("deadlock", "constraints = [S::start]; deadlock"),
        Some(0),
    );
    // A constant view must not hide the second initial state.
    let mixed = source.replace("S { n: 0 }", "any n in 0..=1 { S { n } }");
    replay_against(dir.path(), &mixed.replace("deadlock", "view = S::key; deadlock"), Some(0));
}

#[test]
fn replay_needs_a_false_guard_even_when_the_action_cannot_step() {
    let dir = tempfile::tempdir().unwrap();
    let source = "
        struct S { n: Int }
        impl S {
            action init() -> S { S { n: 2 } }
            action attempt(self) -> S { any i in {1} { require i / self.n == 1; self } }
            action next(self) -> S { self.attempt() }
        }
        model m { init = S::init; next = S::next; deadlock = false; }
    ";
    generate_refusal(dir.path(), source);
    replay_against(dir.path(), source, None);
    for model in [
        source.replace("{1}", "0..0"),
        source.replace("{1}", "{1, 2}"),
        source.replace("n: 2", "n: 0"),
    ] {
        replay_against(dir.path(), &model, Some(0));
    }
}

#[test]
fn replay_does_not_run_operations_on_the_final_attempt() {
    let dir = tempfile::tempdir().unwrap();
    let source = "
        effect Storage {
            action new() -> Self;
            action save(self, n: Int) -> Self;
        }
        struct Disk { last: Int }
        impl Storage for Disk {
            action new() -> Disk { Disk { last: 0 } }
            action save(self, n: Int) -> Disk { Disk { last: n } }
        }
        struct S { disk: any Storage, n: Int }
        impl S {
            action init() -> S { let disk = Storage::new(); S { disk, n: 0 } }
            action attempt(self, x: Int) -> S {
                require x == 1;
                let disk = self.disk.save(self.n);
                S { ..self, disk }
            }
            action next(self) -> S { any x in 0..=1 { self.attempt(x) } }
        }
        model m { type Storage = Disk; init = S::init; next = S::next; deadlock = false; }
    ";
    assert_eq!(generate_refusal(dir.path(), source)[0]["args"], json!([0]));
    // The other offered argument would commit and fault if replay enumerated real next.
    let fault = source.replace("last: n", "last: 1 / n");
    replay_against(dir.path(), &fault, None);
    // A possible acceptance for the same argument needs a partial operation.
    let partial = source
        .replace("Disk { last: n }", "require n == 0; Disk { last: n }")
        .replace("require x == 1;", "any i in 0..=1 { if i == 0 { require x == 1; self } else {")
        .replace("S { ..self, disk }", "S { ..self, disk } } }");
    replay_against(dir.path(), &partial, Some(0));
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

#[cfg(unix)]
mod import_root {
    use super::{FLAG, fs, spock};
    use serde_json::Value;
    use std::path::Path;

    const MODULE: &str = include_str!("../../../../examples/effects/ring_spec.spock");

    fn ring() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        assert!(!root.ancestors().any(|p| p.ends_with("spec")));
        fs::create_dir(root.join("sub")).unwrap();
        fs::write(
            root.join("sub/token_ring.spock"),
            include_str!("../../../../examples/effects/token_ring.spock"),
        )
        .unwrap();
        std::os::unix::fs::symlink("sub/token_ring.spock", root.join("token_ring.spock")).unwrap();
        fs::write(root.join("ring_spec.spock"), MODULE).unwrap();
        dir
    }

    fn generate(root: &Path, entry: &str, explicit: bool, expected: i32) {
        let path = root.join(entry);
        let cases = root.join("cases");
        let mut args = vec![
            "check",
            path.to_str().unwrap(),
            "--model",
            "bag",
            FLAG,
            "--cover",
            "negated-guards",
            "--cases",
            cases.to_str().unwrap(),
        ];
        if explicit {
            args.extend(["--root", root.to_str().unwrap()]);
        }
        let run = spock(&args);
        assert_eq!(run.code, expected, "{}{}", run.stdout, run.stderr);
    }

    fn replay(root: &Path, expected: i32) {
        let run = spock(&["cases", "check", root.join("cases").to_str().unwrap()]);
        assert_eq!(run.code, expected, "{}{}", run.stdout, run.stderr);
    }

    #[test]
    fn symlink_and_explicit_root_replay_when_target_has_no_module() {
        let dir = ring();
        let root = dir.path();
        generate(root, "token_ring.spock", false, 0);
        replay(root, 0);
        // Replay must be independent of the link once the identity is saved.
        fs::remove_file(root.join("token_ring.spock")).unwrap();
        generate(root, "sub/token_ring.spock", true, 0);
        replay(root, 0);
    }

    #[test]
    fn a_different_valid_module_cannot_replace_the_recorded_import() {
        let dir = ring();
        let root = dir.path();
        fs::write(root.join("sub/ring_spec.spock"), MODULE.replace("n == 0", "n == 1")).unwrap();
        generate(root, "token_ring.spock", false, 0);
        replay(root, 0);
        fs::remove_file(root.join("ring_spec.spock")).unwrap();
        replay(root, 150);
        fs::write(root.join("ring_spec.spock"), MODULE).unwrap();

        let manifest = root.join("cases/goals.json");
        let mut goals: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
        let case = root.join("cases").join(goals["goals"][0]["case"].as_str().unwrap());
        let mut record: Value = serde_json::from_slice(&fs::read(&case).unwrap()).unwrap();
        // 0d030960 saved the canonical entry without its invocation root.
        // It cannot distinguish the two source graphs, even when both load.
        for (path, data) in [(&manifest, &mut goals), (&case, &mut record)] {
            data.as_object_mut().unwrap().remove("root");
            fs::write(path, data.to_string()).unwrap();
        }
        replay(root, 150);
        generate(root, "sub/token_ring.spock", false, 150);
        assert_eq!(fs::read_to_string(&manifest).unwrap(), goals.to_string());

        // A retained symlink spelling cannot recover an explicit --root either.
        for (path, data) in [(&manifest, &mut goals), (&case, &mut record)] {
            data["spec"] = root.join("token_ring.spock").to_str().unwrap().into();
            fs::write(path, data.to_string()).unwrap();
        }
        replay(root, 150);
        generate(root, "sub/token_ring.spock", true, 150);
        assert_eq!(fs::read_to_string(&manifest).unwrap(), goals.to_string());
        assert_eq!(fs::read_to_string(case).unwrap(), record.to_string());
    }
}

// Before roots were recorded, both the manifest and each case kept only the
// command-line spelling of the entry, even with an explicit --root.
fn legacy_record(path: &std::path::Path, spec: &str) {
    let mut record: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    record.as_object_mut().unwrap().remove("root");
    record["spec"] = spec.into();
    fs::write(path, record.to_string()).unwrap();
}

#[test]
fn relative_imported_cases_cannot_recover_an_explicit_root() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let spec = "sub/token_ring.spock";
    let module = include_str!("../../../../examples/effects/ring_spec.spock");
    fs::create_dir(root.join("sub")).unwrap();
    fs::write(root.join(spec), include_str!("../../../../examples/effects/token_ring.spock"))
        .unwrap();
    fs::write(root.join("ring_spec.spock"), module).unwrap();
    fs::write(root.join("sub/ring_spec.spock"), module.replace("n == 0", "n == 1")).unwrap();
    let generate = [
        "check",
        spec,
        "--root",
        ".",
        "--model",
        "bag",
        FLAG,
        "--cover",
        "negated-guards",
        "--cases",
        "cases",
    ];
    let check = ["cases", "check", "cases"];
    let run = spock_in(root, &generate);
    assert_eq!(run.code, 0, "{}", run.stderr);
    assert_eq!(spock_in(root, &check).code, 0);
    let manifest = root.join("cases/goals.json");
    let goal = manifest_goal(&root.join("cases"), "negated_guard", "State::pass", None).unwrap();
    let case = root.join("cases").join(goal["case"].as_str().unwrap());
    let reject = |args: &[&str]| {
        let run = spock_in(root, args);
        assert_eq!(run.code, 150, "{}{}", run.stdout, run.stderr);
        assert!(run.stderr.contains("regenerate these cases"), "{}", run.stderr);
    };
    // A current manifest cannot vouch for a retained rootless case.
    legacy_record(&case, spec);
    reject(&check);
    reject(&generate);
    legacy_record(&manifest, spec);
    reject(&check);
    reject(&generate);
    reject(&["cases", "check", "cases", "--spec", spec]);
    // Report the lost root even if the inferred module cannot be read.
    fs::remove_file(root.join("sub/ring_spec.spock")).unwrap();
    reject(&check);
}

#[test]
fn relative_legacy_cases_without_imports_still_replay() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let spec = "keyed_log.spock";
    fs::write(root.join(spec), include_str!("../../../../examples/effects/keyed_log.spock"))
        .unwrap();
    let run = spock_in(
        root,
        &["check", spec, "--model", "mem", FLAG, "--cover", "negated-guards", "--cases", "cases"],
    );
    assert_eq!(run.code, 0, "{}", run.stderr);
    for file in fs::read_dir(root.join("cases")).unwrap() {
        legacy_record(&file.unwrap().path(), spec);
    }
    let run = spock_in(root, &["cases", "check", "cases", "--json"]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    let report: serde_json::Value = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(report["agree"].as_array().unwrap().len(), 2);
}
