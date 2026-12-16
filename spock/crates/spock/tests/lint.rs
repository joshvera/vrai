//! `spock lint`: findings with a fix, a way to verify it, and measured reductions.
//!
//! Adapted from Josh Vera's `tests/lint.rs` in `vrai-lang/vrai` (MIT).

use std::process::Command;

use serde_json::{Value, json};

fn lint(args: &[&str]) -> (i32, Value) {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args(["lint", "--json"])
        .args(args)
        .output()
        .expect("spock runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let report = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {stdout}"));
    (output.status.code().unwrap_or(-1), report)
}

/// `spock ARGS`'s JSON report, from the repository's root.
fn spock_json(args: &[&str]) -> (i32, Value) {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args(args)
        .output()
        .expect("spock runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let report = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{e}: {stdout}"));
    (output.status.code().unwrap_or(-1), report)
}

#[test]
fn an_undeclared_symmetry_is_suggested_and_measured() {
    let (code, report) =
        lint(&["specs/two_phase.spock", "--model", "three_rms", "--measure", "100000"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(report["version"], 1);
    let lints = report["lints"].as_array().unwrap();
    assert_eq!(lints.len(), 1, "{report}");
    let l = &lints[0];
    assert_eq!(l["code"], "symmetry-undeclared");
    assert_eq!(l["class"], "exact");
    assert!(l["fix"].as_str().unwrap().contains("symmetry = [RM];"), "{l}");
    let m = &l["measured"];
    assert_eq!(m["complete"], true, "{m}");
    assert_eq!(m["same_answer"], true, "{m}");
    let (without, with) = (m["without"]["distinct"].as_u64(), m["with"]["distinct"].as_u64());
    assert!(with.unwrap() < without.unwrap(), "{m}");
}

#[test]
fn a_choose_that_may_break_the_symmetry_is_a_soundness_warning() {
    let (code, report) =
        lint(&["crates/spock/tests/fixtures/symmetry_choose.spock", "--model", "sym"]);
    assert_eq!(code, 0, "{report}");
    let lints = report["lints"].as_array().unwrap();
    // And a note that the coverage search stopped at the tie, as the check does.
    assert_eq!(lints.len(), 2, "{report}");
    assert_eq!(lints[1]["code"], "coverage-unavailable", "{report}");
    let l = &lints[0];
    assert_eq!(l["code"], "symmetry-choose");
    assert_eq!(l["class"], "soundness");
    assert_eq!(l["location"]["line"], 22);
    assert!(l["verify"].as_str().unwrap().starts_with("model plain checks"), "{l}");
}

#[test]
fn the_fixture_shows_the_symmetric_check_stopping_at_the_tie() {
    // What the warning is for: the plain model fails, and the symmetric one stops with an
    // error at the tie, where it used to report ok (RFD0007, "The symmetric evaluator").
    let check = |model: &str| {
        Command::new(env!("CARGO_BIN_EXE_spock"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .args(["check", "crates/spock/tests/fixtures/symmetry_choose.spock", "--no-cache"])
            .arg("--ignore-expect")
            .args(["--model", model])
            .output()
            .expect("spock runs")
            .status
            .code()
    };
    assert_eq!(check("plain"), Some(12));
    assert_eq!(check("sym"), Some(150));
}

#[test]
fn a_type_a_choose_may_break_isnt_suggested() {
    let (_, report) = lint(&[
        "crates/spock/tests/fixtures/symmetry_choose.spock",
        "--model",
        "plain",
        "--no-search",
    ]);
    assert_eq!(report["lints"], serde_json::json!([]), "{report}");
}

#[test]
fn a_dead_action_is_found_and_a_domain_guard_isnt_redundant() {
    let (code, report) = lint(&["crates/spock/tests/fixtures/lint_dead.spock"]);
    assert_eq!(code, 0, "{report}");
    let lints = report["lints"].as_array().unwrap();
    let codes: Vec<&str> = lints.iter().filter_map(|l| l["code"].as_str()).collect();
    // `never` is never enabled; `m in self.sent` never refuses, since `next` draws `m` from
    // `sent`, but it is `recv`'s contract for a driver's input, so it isn't reported.
    assert_eq!(codes, ["dead-action"], "{report}");
    assert!(lints[0]["message"].as_str().unwrap().starts_with("State::never is never taken"));
    assert_eq!(lints[0]["location"]["line"], 13);
}

#[test]
fn a_guard_another_implies_is_redundant() {
    let (_, report) = lint(&["specs/token_ring.spock", "--model", "six", "--no-search"]);
    assert!(
        report["lints"].as_array().unwrap().iter().all(|l| l["code"] != "redundant-guard"),
        "--no-search skips the coverage search: {report}"
    );
    let (_, report) = lint(&["specs/token_ring.spock", "--model", "six"]);
    let guard = report["lints"]
        .as_array()
        .unwrap()
        .iter()
        .find(|l| l["code"] == "redundant-guard")
        .unwrap_or_else(|| panic!("{report}"));
    assert!(guard["message"].as_str().unwrap().starts_with("`i != 0` never alone refuses"));
    // Deleting it was checked to change nothing.
    let m = &guard["measured"];
    assert_eq!(m["models"]["six"]["answer"], "ok", "{m}");
    assert!(m["models"]["six"]["distinct"].as_u64().unwrap() > 0, "{m}");
    assert_eq!(m["unchecked"], json!([]), "{m}");
}

#[test]
fn a_guard_another_model_needs_isnt_redundant() {
    // `self.n < 3` never alone refuses `inc` in `small`, whose `MAX` stops it first, but
    // `big` needs it for `low`; each model's other require changes its own states.
    for model in ["small", "big"] {
        let (_, report) =
            lint(&["crates/spock/tests/fixtures/lint_models.spock", "--model", model]);
        let codes: Vec<&str> =
            report["lints"].as_array().unwrap().iter().filter_map(|l| l["code"].as_str()).collect();
        assert!(!codes.contains(&"redundant-guard"), "{model}: {report}");
    }
}

#[test]
fn a_viewed_sibling_blocks_unqualified_guard_removal() {
    let source = include_str!("fixtures/lint_models.spock")
        .replace("fn low(", "fn identity(self) -> State { self } fn low(")
        .replace("model big {", "model big { view = State::identity;");
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("models.spock");
    std::fs::write(&spec, source).unwrap();
    let args = [spec.to_str().unwrap(), "--model", "small"];
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .arg("lint")
        .args(args)
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("small"), "{text}");
    assert!(!text.contains("[redundant-guard]"), "{text}");

    let (code, report) = lint(&args);
    assert_eq!(code, 0, "{report}");
    assert_eq!(report["model"], "small");
    assert!(report["lints"].as_array().unwrap().iter().all(|l| l["code"] != "redundant-guard"));
}

#[test]
fn a_guard_that_filters_an_any_choice_isnt_redundant() {
    // Its unique-cause goal is unreachable, as some choice always passes it, but deleting
    // it adds steps, as Paxos's value rule in `accept` would.
    let (code, report) = lint(&["crates/spock/tests/fixtures/lint_choice.spock"]);
    assert_eq!(code, 0, "{report}");
    let codes: Vec<&str> =
        report["lints"].as_array().unwrap().iter().filter_map(|l| l["code"].as_str()).collect();
    assert!(!codes.contains(&"redundant-guard"), "{report}");
    let (_, check) = spock_json(&[
        "check",
        "crates/spock/tests/fixtures/lint_choice.spock",
        "--cover",
        "guards",
        "--json",
    ]);
    let unreachable = check["coverage"]["guards"]
        .as_array()
        .unwrap()
        .iter()
        .any(|g| g["action"] == "State::step" && g["status"] == "unreachable");
    assert!(unreachable, "the candidate is there: {check}");
}

#[test]
fn a_search_the_budget_stops_reports_no_dead_action() {
    let (_, report) = lint(&["crates/spock/tests/fixtures/lint_dead.spock", "--max-distinct", "2"]);
    let codes: Vec<&str> =
        report["lints"].as_array().unwrap().iter().filter_map(|l| l["code"].as_str()).collect();
    assert_eq!(codes, ["coverage-incomplete"], "{report}");
}

#[test]
fn a_measure_the_budget_stops_compares_at_equal_depth() {
    let (_, report) =
        lint(&["specs/two_phase.spock", "--model", "three_rms", "--measure", "200", "--no-search"]);
    let m = &report["lints"][0]["measured"];
    assert_eq!(m["complete"], false, "{m}");
    assert!(m.get("factor").is_none(), "no whole-search factor from stopped runs: {m}");
    let d = &m["at_depth"];
    assert!(d["depth"].as_u64().unwrap() >= 1, "{m}");
    assert!(d["with"].as_u64().unwrap() <= d["without"].as_u64().unwrap(), "{m}");
}

#[test]
fn an_arm_no_model_takes_is_a_spec_bug_and_one_another_model_takes_is_configuration() {
    let spec = "crates/spock/tests/fixtures/dead_arm.spock";
    let arms = |model: &str| {
        let (code, report) = lint(&[spec, "--model", model]);
        assert_eq!(code, 0, "{report}");
        let mut got: Vec<(u64, String, String)> = report["lints"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|l| l["code"] == "dead-arm")
            .map(|l| {
                let line = l["location"]["line"].as_u64().unwrap();
                (line, l["severity"].as_str().unwrap().into(), l["class"].as_str().unwrap().into())
            })
            .collect();
        got.sort();
        got
    };
    let note = |line: u64| (line, "note".to_string(), "configuration".to_string());
    let bug = (21, "warning".to_string(), "spec-bug".to_string());
    // `ON` and `self.x == 1`: model `on` takes their `then` arms. `self.x > 5`: no model does.
    assert_eq!(arms("off"), [note(18), note(19), bug.clone()]);
    // `ON`'s `else` arm: model `off` takes it.
    assert_eq!(arms("on"), [note(18), bug]);
}

#[test]
fn a_viewed_sibling_can_witness_an_arm_but_cannot_rule_it_out() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("arms.spock");
    // Merging 0 and 1 hides the arm reached at 1. Distinguishing 1 preserves the witness.
    for (view, witnessed) in [("self.x < 2", false), ("self.x == 1", true)] {
        let source = include_str!("fixtures/dead_arm.spock")
            .replace("impl State {", &format!("impl State {{ fn key(self) -> Bool {{ {view} }}"))
            .replace("model on {", "model on { view = State::key;");
        std::fs::write(&spec, source).unwrap();
        let (code, report) = lint(&[spec.to_str().unwrap(), "--model", "off"]);
        assert_eq!(code, 0, "{report}");
        let arms: Vec<_> = report["lints"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|l| l["code"] == "dead-arm")
            .collect();
        assert!(
            arms.iter().all(|l| l["class"] == "configuration" && l["severity"] == "note"),
            "{report}"
        );
        let witnessed_in_on = |decision: &str| {
            arms.iter().any(|l| {
                let message = l["message"].as_str().unwrap();
                message.contains(decision) && message.contains("model on takes it")
            })
        };
        assert!(witnessed_in_on("`ON`"), "{report}");
        assert_eq!(witnessed_in_on("self.x == 1"), witnessed, "{report}");
    }
}

#[test]
fn a_symmetry_over_one_atom_is_inert() {
    let (code, report) = lint(&[
        "crates/spock/tests/fixtures/symmetry_inert.spock",
        "--model",
        "sym",
        "--no-search",
    ]);
    assert_eq!(code, 0, "{report}");
    let lints = report["lints"].as_array().unwrap();
    assert_eq!(lints.len(), 1, "{report}");
    let l = &lints[0];
    assert_eq!(l["code"], "symmetry-inert");
    assert_eq!(l["class"], "simplify");
    assert!(l["message"].as_str().unwrap().contains("names W, which has 1 atom"), "{l}");
    assert_eq!(l["fix"], "declare `symmetry = [P];` in sym");
}

#[test]
fn trait_effect_is_advisory_and_opt_in_only() {
    for (spec, model, enabled, count) in [
        ("bench/traits/dual_pipeline_traits.spock", "dual_8", false, 0),
        ("bench/traits/dual_pipeline_traits.spock", "dual_8", true, 1),
        ("examples/effects/two_counters.spock", "m", true, 0),
    ] {
        let mut args = vec![spec, "--model", model, "--no-search"];
        if enabled {
            args.push("--experimental-trait-effect");
        }
        let (code, report) = lint(&args);
        assert_eq!(code, 0, "{report}");
        let notes: Vec<_> = report["lints"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|l| l["code"] == "trait-effect")
            .map(|l| &l["severity"])
            .collect();
        assert_eq!(notes, vec!["note"; count], "{report}");
    }
}

#[test]
fn a_static_choose_warning_needs_no_search() {
    let (code, report) = lint(&[
        "crates/spock/tests/fixtures/symmetry_choose.spock",
        "--model",
        "sym",
        "--no-search",
    ]);
    assert_eq!(code, 0, "{report}");
    let lints = report["lints"].as_array().unwrap();
    assert_eq!(lints.len(), 1, "{report}");
    let l = &lints[0];
    assert_eq!(l["code"], "symmetry-choose");
    assert_eq!(l["class"], "soundness");
    assert!(l["message"].as_str().unwrap().contains("stops a check under the symmetry"), "{l}");
    assert_eq!(l["location"]["line"], 22);
    assert!(l["verify"].as_str().unwrap().starts_with("model plain checks"), "{l}");
}

#[test]
fn lint_discovers_all_models_across_files_and_default_spec_dir() {
    let dir = tempfile::tempdir().unwrap();
    let spec_dir = dir.path().join("spec");
    std::fs::create_dir_all(&spec_dir).unwrap();
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    std::fs::copy(
        manifest.join("tests/fixtures/lint_models.spock"),
        spec_dir.join("lint_models.spock"),
    )
    .unwrap();
    std::fs::copy(
        manifest.join("tests/fixtures/symmetry_inert.spock"),
        spec_dir.join("symmetry_inert.spock"),
    )
    .unwrap();

    // Bare `spock lint --json` in a project discovers ./spec and lints every model as JSON lines.
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir.path())
        .args(["lint", "--json"])
        .output()
        .expect("run spock lint");
    assert!(
        out.status.success(),
        "bare spock lint failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let reports: Vec<Value> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).unwrap_or_else(|e| panic!("bad json line {e}: {l}")))
        .collect();
    let models: Vec<&str> = reports.iter().filter_map(|r| r["model"].as_str()).collect();
    assert_eq!(
        models,
        vec!["small", "big", "sym"],
        "expected all 3 models in discovery order: {models:?}"
    );

    // `--filter` narrows to matching FILE MODEL entries.
    let filtered = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir.path())
        .args(["lint", "--filter", "symmetry_inert", "--json"])
        .output()
        .expect("run spock lint --filter");
    assert!(filtered.status.success());
    let single: Value = serde_json::from_slice(&filtered.stdout).expect("single filtered JSON");
    assert_eq!(single["model"], "sym");
    assert!(single["lints"].as_array().unwrap().iter().any(|l| l["code"] == "symmetry-inert"));
}

#[test]
fn suite_selection_keeps_trait_effect_opt_in_and_located() {
    for enabled in [false, true] {
        let mut args = vec![
            "--root",
            "bench/traits",
            "--filter",
            "dual_pipeline_traits.spock dual_8",
            "--no-search",
        ];
        if enabled {
            args.push("--experimental-trait-effect");
        }
        let (code, report) = lint(&args);
        assert_eq!(code, 0, "{report}");
        assert_eq!(report["model"], "dual_8");
        let notes: Vec<_> = report["lints"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|l| l["code"] == "trait-effect")
            .collect();
        assert_eq!(notes.len(), usize::from(enabled), "{report}");
        if let Some(note) = notes.first() {
            assert_eq!(note["class"], "verification");
            assert_eq!(note["severity"], "note");
            assert_eq!(note["location"]["file"], report["spec"]);
            assert_eq!(note["location"]["line"], 10);
        }
    }
}

fn write_profiles(dir: &std::path::Path) -> std::path::PathBuf {
    let spec = dir.join("profiles.spock");
    std::fs::write(
        &spec,
        r#"
type P;
struct State { owner: Option<P> }
impl State {
    action init() -> State { State { owner: None } }
    action next(self) -> State { any p: P { Self { owner: Some(p) } } }
    fn empty(self) -> Bool { self.owner == None }
}
model concrete { type P = {a, b}; init = State::init; next = State::next; }
model negative {
    ..concrete;
    invariants = [State::empty];
    expect = invariant(State::empty);
}
model unbounded { init = State::init; next = State::next; }
"#,
    )
    .unwrap();
    spec
}

#[test]
fn negative_and_unbounded_models_skip_coverage_and_symmetry_measurement() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_profiles(dir.path());
    for model in ["concrete", "negative", "unbounded"] {
        let (code, report) = lint(&[
            spec.to_str().unwrap(),
            "--model",
            model,
            "--max-distinct",
            "1",
            "--measure",
            "10",
        ]);
        assert_eq!(code, 0, "{report}");
        assert_eq!(report["model"], model);
        let lints = report["lints"].as_array().unwrap();
        if model == "concrete" {
            assert_eq!(lints.len(), 2, "{report}");
            assert_eq!(lints[0]["code"], "symmetry-undeclared");
            assert_eq!(lints[0]["measured"]["complete"], true);
            assert_eq!(lints[1]["code"], "coverage-incomplete");
        } else {
            assert!(lints.is_empty(), "{report}");
        }
    }
}

#[test]
fn verbose_lint_reports_equal_depth_measurement_and_symmetry_limits() {
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args([
            "lint",
            "specs/two_phase.spock",
            "--model",
            "three_rms",
            "--no-search",
            "--measure",
            "200",
            "--verbose",
        ])
        .env("NO_COLOR", "1")
        .output()
        .expect("spock runs");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.lines().any(|l| l.contains("measured:") && l.contains("states at depth ")),
        "{text}"
    );
    assert!(text.contains("verify:") && text.contains("breaks:"), "{text}");
    assert!(text.contains("`spock walk` and `spock reach`"), "{text}");
}

#[test]
fn only_interchangeable_handlers_get_a_symmetry_suggestion() {
    let spec = "bench/effects/symmetry/two_phase_sym.spock";
    for model in ["broadcast", "lowest", "shared_wire"] {
        for measure in [true, false] {
            let mut args = vec![spec, "--model", model, "--no-search"];
            if measure {
                args.extend(["--measure", "10000"]);
            }
            let (code, report) = lint(&args);
            assert_eq!(code, 0, "{report}");
            let lints = report["lints"].as_array().unwrap();
            if model == "broadcast" {
                assert_eq!(lints.len(), 1, "{report}");
                let l = &lints[0];
                assert_eq!(l["code"], "symmetry-undeclared");
                assert!(l["fix"].as_str().unwrap().contains("symmetry = [RM]"));
                if measure {
                    assert_eq!(l["measured"]["complete"], true);
                    assert_eq!(l["measured"]["same_answer"], true);
                }
            } else {
                // Lowest chooses a least atom. SharedWire queues atoms in enumeration order.
                assert!(lints.iter().all(|l| l["code"] != "symmetry-undeclared"), "{report}");
            }
        }
    }
}

#[test]
fn a_symmetry_measurement_finishing_at_the_limit_is_complete() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_profiles(dir.path());
    for budget in ["3", "2", "4"] {
        let (code, report) = lint(&[
            spec.to_str().unwrap(),
            "--model",
            "concrete",
            "--no-search",
            "--measure",
            budget,
        ]);
        assert_eq!(code, 0, "{report}");
        let m = &report["lints"][0]["measured"];
        assert_eq!(m["without"]["distinct"], 3, "{m}");
        assert_eq!(m["with"]["distinct"], 2, "{m}");
        assert_eq!(m["with"]["complete"], true, "{m}");
        assert_eq!(m["with"]["answer"], "ok", "{m}");
        assert_eq!(m["complete"], budget != "2", "{m}");
        assert_eq!(m["without"]["complete"], budget != "2", "{m}");
        assert!(m.get("error").is_none(), "{m}");
        if budget == "2" {
            assert_eq!(m["without"]["answer"], "budget", "{m}");
            assert_eq!(m["at_depth"]["depth"], 1, "{m}");
            assert!(m.get("factor").is_none() && m.get("same_answer").is_none(), "{m}");
        } else {
            assert_eq!(m["without"]["answer"], "ok", "{m}");
            assert_eq!(m["same_answer"], true, "{m}");
            assert_eq!(m["factor"], 1.5, "{m}");
            assert!(m.get("at_depth").is_none(), "{m}");
        }
    }
}

fn check_rejected_measurement(source: &str, reason: &str, plain_answer: &str, budget: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("rejected.spock");
    std::fs::write(&spec, source).unwrap();
    let args = [spec.to_str().unwrap(), "--no-search", "--measure", budget];
    let (code, report) = lint(&args);
    assert_eq!(code, 0, "{report}");
    let finding = &report["lints"][0];
    let m = &finding["measured"];
    assert_eq!(m["complete"], false, "{m}");
    assert_eq!(m["without"]["answer"], plain_answer, "{m}");
    assert_eq!(m["without"]["complete"], plain_answer == "ok", "{m}");
    assert_eq!(m["with"]["answer"], "error", "{m}");
    assert_eq!(m["with"]["complete"], false, "{m}");
    assert!(m["error"].as_str().unwrap().contains(reason), "{m}");
    for key in ["factor", "same_answer", "at_depth"] {
        assert!(m.get(key).is_none(), "{m}");
    }
    assert_ne!(finding["class"], "exact", "{finding}");
    assert!(!finding["fix"].as_str().unwrap().contains("symmetry ="), "{finding}");
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .arg("lint")
        .args(args)
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("rejected by check") && text.contains(reason), "{text}");
    assert!(!text.contains(" -> ") && !text.contains("fewer states"), "{text}");
}

#[test]
fn a_renamed_constant_rejects_the_comparison_even_if_the_plain_search_stopped() {
    let source = r#"
type P;
const LEADER: P;
struct State { owner: Option<P> }
impl State {
    action init() -> State { State { owner: Some(LEADER) } }
    action next(self) -> State { any p: P { Self { owner: Some(p) } } }
}
model biased { type P = {a, b}; const LEADER = a; init = State::init; next = State::next; }
"#;
    for (budget, answer) in [("10", "ok"), ("1", "budget")] {
        check_rejected_measurement(source, "constant LEADER", answer, budget);
    }
}

#[test]
fn two_evaluation_errors_are_not_matching_answers() {
    let source = r#"
type P;
struct State { owner: Option<P>, n: Int }
impl State {
    action init() -> State { State { owner: None, n: 0 } }
    action next(self) -> State { any p: P { Self { owner: Some(p), n: 1 / self.n } } }
}
model broken { type P = {a, b}; init = State::init; next = State::next; }
"#;
    check_rejected_measurement(source, "division by zero", "error", "10");
}

#[test]
fn symmetry_advice_counts_only_the_added_type_even_when_the_product_overflows() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("combined.spock");
    let atoms = |prefix: &str, n: usize| {
        (0..n).map(|i| format!("{prefix}{i}")).collect::<Vec<_>>().join(", ")
    };
    // 20! * 3! fits in u64, 20! * 4! does not. The extra symmetry is still P alone.
    for (p, q) in [(20, 3), (20, 4), (21, 4)] {
        let source = format!(
            "type P; type Q;
             struct State {{ owner: Option<P>, other: Option<Q> }}
             impl State {{
                 action init() -> State {{ State {{ owner: None, other: None }} }}
                 action next(self) -> State {{ any x: P {{ Self {{ ..self, owner: Some(x) }} }} }}
             }}
             model combined {{
                 type P = {{{}}}; type Q = {{{}}};
                 init = State::init; next = State::next; symmetry = [Q];
             }}",
            atoms("p", p),
            atoms("q", q)
        );
        std::fs::write(&spec, source).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_spock"))
            .args(["lint", "--no-search", "--json"])
            .arg(&spec)
            .output()
            .unwrap();
        assert!(out.status.success(), "{p}, {q}: {}", String::from_utf8_lossy(&out.stderr));
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        let findings = report["lints"].as_array().unwrap();
        assert_eq!(findings.len(), 1, "{report}");
        let finding = &findings[0];
        assert_eq!(finding["code"], "symmetry-undeclared");
        assert!(finding["fix"].as_str().unwrap().contains("symmetry = [Q, P]"));
        let message = finding["message"].as_str().unwrap();
        if p == 20 {
            assert!(message.ends_with("at most 2432902008176640000x fewer states"), "{message}");
        } else {
            assert!(message.contains("21! permutations of P"), "{message}");
            assert!(!message.contains("x fewer states"), "{message}");
        }
    }
}
