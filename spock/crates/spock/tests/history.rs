//! F0027 experimental CLI and case contract.
#![cfg(feature = "experimental-history-goals")]

use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

const FORK: &str = include_str!("../../spock_engine/tests/fixtures/history_fork.spock");

fn run(dir: &Path, args: &[&str], code: i32) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir)
        .env("SPOCK_CACHE_DIR", dir.join("cache"))
        .args(args)
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?}\n{stdout}\n{stderr}");
    if code == 2 { stderr } else { stdout }
}

fn cover(dir: &Path, source: &str, extra: &[&str], code: i32) -> Value {
    fs::write(dir.join("m.spock"), source).unwrap();
    let mut args = vec![
        "check",
        "--experimental-history-goals",
        "--cover",
        "history",
        "--json",
        "--workers",
        "1",
        "m.spock",
    ];
    args.extend(extra);
    serde_json::from_str::<Value>(&run(dir, &args, code)).unwrap()["coverage"].take()
}

#[test]
fn opt_in_walks_empty_inventory_and_lint() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("m.spock"), FORK).unwrap();
    assert!(
        run(d, &["check", "--cover", "history", "m.spock"], 2)
            .contains("requires --experimental-history-goals")
    );
    assert!(
        run(d, &["check", "--experimental-history-goals", "--cover", "guards", "m.spock"], 2)
            .contains("requires --cover history")
    );
    for flag in ["--history-seeds", "--history-stage-max-distinct"] {
        assert!(
            run(
                d,
                &[
                    "check",
                    "--experimental-history-goals",
                    "--cover",
                    "history",
                    flag,
                    "0",
                    "m.spock"
                ],
                2
            )
            .contains(flag)
        );
    }
    for (walk, value) in
        [("--walk-seed", "1"), ("--walk-seeds", "1..3"), ("--walk-plans", "missing")]
    {
        assert!(
            run(
                d,
                &[
                    "check",
                    "--experimental-history-goals",
                    "--cover",
                    "history",
                    walk,
                    value,
                    "--json",
                    "m.spock"
                ],
                2
            )
            .contains("walk")
        );
    }
    assert!(
        run(d, &["lint", "--no-search", "--json", "m.spock"], 0)
            .contains("experimental-history-goals")
    );
    let ordinary = run(d, &["check", "--cover", "guards", "--json", "m.spock"], 0);
    let ordinary: Value = serde_json::from_str(&ordinary).unwrap();
    assert!(ordinary["coverage"].get("history").is_none());
    let empty = FORK.replace("covers = [Reads::started, Reads::done];", "");
    assert_eq!(cover(d, &empty, &[], 0)["history"], json!([]));
}

#[test]
fn stable_ids_bounded_seeds_and_ordinary_family_parity() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let base = cover(d, FORK, &[], 0);
    let h = &base["history"];
    assert_eq!(h[0]["goal"], "Reads::started");
    assert_eq!(h[0]["carrier"], "#reads");
    assert_eq!(h[0]["shortest"], true);
    assert_eq!(h[1]["stage"], 2);
    assert_eq!(h[1]["shortest"], false);
    assert_eq!(h[1]["status"], "reached");
    assert_eq!(h[1]["trace"].as_array().unwrap().len(), 3);
    let bounded = cover(d, FORK, &["--history-seeds", "1"], 20);
    assert_eq!(bounded["history"][1]["status"], "budget_exhausted");
    assert_eq!(bounded["history"][1]["seeds"].as_array().unwrap().len(), 1);
    let reformatted = FORK.replace("self.#n == 3", "(self.#n  ==  3)");
    let mixed = cover(d, &reformatted, &["--cover", "guards,writes"], 0);
    assert_eq!(mixed["history"][1]["id"], h[1]["id"]);
    let plain: Value = serde_json::from_str(&run(
        d,
        &["check", "--cover", "guards,writes", "--json", "m.spock"],
        0,
    ))
    .unwrap();
    for family in ["guards", "writes"] {
        assert_eq!(mixed[family], plain["coverage"][family]);
    }
    let changed = cover(d, &FORK.replace("self.#n == 3", "self.#n == 2"), &[], 0);
    assert_ne!(changed["history"][1]["id"], h[1]["id"]);
    let limited =
        cover(d, &FORK.replace("Reads::started, ", ""), &["--history-stage-max-distinct", "1"], 20);
    assert_eq!(limited["history"][0]["status"], "budget_exhausted");
    assert_eq!(limited["complete"], true);
}

#[test]
fn cases_check_replays_initial_and_later_goals_and_rejects_wrong_prefixes() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let source = FORK.replace("Reads::started,", "Reads::empty, Reads::started,");
    let result = cover(d, &source, &["--cases", "out"], 0);
    let h = &result["history"];
    let file = |i: usize| d.join(format!("out/{}.json", h[i]["id"].as_str().unwrap()));
    let case = |i| serde_json::from_slice::<Value>(&fs::read(file(i)).unwrap()).unwrap();
    assert_eq!(case(0)["inputs"], json!([]));
    let mut final_case = case(2);
    assert_eq!(final_case["family"], "history");
    assert_eq!(final_case["stages"][0]["input_index"], 0);
    assert_eq!(final_case["stages"][2]["input_index"], 2);
    assert_eq!(final_case["inputs"].as_array().unwrap().len(), 2);
    assert!(
        final_case["inputs"]
            .as_array()
            .unwrap()
            .iter()
            .all(|i| i["expect"] == "taken" && i.get("ops").is_none())
    );
    run(d, &["cases", "check", "out"], 0);
    // The prefix is legal, but the final predicate is false after just start(2).
    final_case["inputs"].as_array_mut().unwrap().pop();
    final_case["stages"][2]["input_index"] = 1.into();
    final_case["stages"][2]["depth"] = 0.into();
    fs::write(file(2), serde_json::to_vec(&final_case).unwrap()).unwrap();
    run(d, &["cases", "check", "out"], 21);
    cover(d, &source, &["--cases", "out"], 21);
    assert_eq!(case(2), final_case);
}

#[test]
fn keyed_replay_observes_repeated_initial_hits_and_the_exact_final_key() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let source = FORK
        .replace("any Reads", "Map<Key, any Reads>")
        .replace("n: 0, #reads: h", "n: 0, #reads: { k -> h for k: Key }")
        .replace(
            "let (h, _) = self.#reads.record",
            "let at = 2; let (h, _) = self.#reads[at].record",
        )
        .replace("#reads: h }", "#reads: self.#reads.update(at, h) }")
        .replace("Reads::started, Reads::done", "Reads::empty, Reads::empty, Reads::done");

    // Key 1 stays empty throughout. Retain just the earliest seed so the
    // final witness must include both observations at the initial state.
    let result = cover(d, &source, &["--history-seeds", "1", "--cases", "out"], 0);
    let file = d.join(format!("out/{}.json", result["history"][2]["id"].as_str().unwrap()));
    let mut case: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    assert_eq!(case["stages"][1]["input_index"], 0);
    assert_eq!(case["stages"][2]["key"], 2);
    run(d, &["cases", "check", "out"], 0);
    case["stages"][2]["key"] = 1.into();
    fs::write(file, serde_json::to_vec(&case).unwrap()).unwrap();
    run(d, &["cases", "check", "out"], 21);
}

#[test]
fn history_cases_share_one_path_and_obey_step_constraints() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    // Give start an internal choice so one real input has two successors.
    // Only k=1 satisfies the first predicate immediately. Only k=2 can
    // finish, at which point both predicates hold.
    let source = FORK
        .replace("self.#n > 0", "self.#n == 1 || self.#n == 3")
        .replace("start(self, k: Key) -> State {", "start(self) -> State { any k: Key {")
        .replace("n: k, #reads: h }", "n: k, #reads: h } }")
        .replace("any k: Key { self.start(k) }", "self.start()");
    let result = cover(d, &source, &["--cases", "out"], 0);
    let file = d.join(format!("out/{}.json", result["history"][1]["id"].as_str().unwrap()));
    let mut case: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    assert_eq!(case["stages"][0]["input_index"], 2);
    assert_eq!(case["inputs"][0]["args"], json!([]));
    run(d, &["cases", "check", "out"], 0);
    let constrained = source
        .replace(
            "action next(self)",
            "fn keep(self, after: State) -> Bool { after.n < 3 } action next(self)",
        )
        .replace("deadlock = false;", "deadlock = false; step_constraints = [State::keep];");
    fs::write(d.join("bounded.spock"), constrained).unwrap();
    run(d, &["cases", "check", "out", "--spec", "bounded.spock"], 21);
    case["stages"][0]["input_index"] = 1.into();
    case["stages"][0]["depth"] = 1.into();
    case["stages"][1]["depth"] = 1.into();
    fs::write(file, serde_json::to_vec(&case).unwrap()).unwrap();
    run(d, &["cases", "check", "out"], 21);
}

#[test]
fn mixed_cases_preserve_ordinary_files_and_manifest_entries() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    cover(d, FORK, &["--cover", "guards,writes", "--cases", "mixed"], 0);
    run(
        d,
        &["check", "--workers", "1", "--cover", "guards,writes", "--cases", "plain", "m.spock"],
        0,
    );
    let manifest = |dir: &str| -> Value {
        serde_json::from_slice(&fs::read(d.join(dir).join("goals.json")).unwrap()).unwrap()
    };
    let plain = manifest("plain");
    let mut mixed = manifest("mixed");
    let goals = mixed["goals"].as_array_mut().unwrap();
    assert_eq!(goals.iter().filter(|g| g["family"] == "history").count(), 2);
    goals.retain(|g| g["family"] != "history");
    assert_eq!(mixed, plain);
    let mut compared = 0;
    for file in plain["goals"].as_array().unwrap().iter().filter_map(|g| g["case"].as_str()) {
        assert_eq!(
            fs::read(d.join("mixed").join(file)).unwrap(),
            fs::read(d.join("plain").join(file)).unwrap(),
            "{file}"
        );
        compared += 1;
    }
    assert!(compared > 0);
    run(d, &["cases", "check", "mixed"], 0);
}

#[test]
fn let_initializer_edit_invalidates_a_still_satisfying_history_case() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let source = FORK.replace("self.#n == 3", "let hit = self.#n == 3; hit");
    let original = cover(d, &source, &["--cases", "old"], 0);
    run(d, &["cases", "check", "old"], 0);
    let formatted = source.replace("self.#n == 3", "(self.#n  ==  3)");
    let same = cover(d, &formatted, &[], 0);
    assert_eq!(original["history"][1]["id"], same["history"][1]["id"]);
    run(d, &["cases", "check", "old"], 0);
    // The old path ends at 3 and still satisfies the weaker predicate.
    // Only the change in goal identity can invalidate that old witness.
    let edited = source.replace("self.#n == 3", "self.#n >= 2");
    let changed = cover(d, &edited, &["--cases", "new"], 0);
    run(d, &["cases", "check", "new"], 0);
    run(d, &["cases", "check", "old"], 21);
    assert_ne!(original["history"][1]["id"], changed["history"][1]["id"]);
    assert_eq!(original["history"][0]["id"], changed["history"][0]["id"]);
}
