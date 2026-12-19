use std::process::Command;

use serde_json::Value;

fn spock() -> Command {
    Command::new(env!("CARGO_BIN_EXE_spock"))
}

fn has_z3() -> bool {
    Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success())
}

fn write_spec(dir: &tempfile::TempDir, name: &str, body: &str) -> String {
    let path = dir.path().join(name);
    std::fs::write(&path, body).unwrap();
    path.to_str().unwrap().to_owned()
}

#[test]
fn prove_succeeds_and_emits_json() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "counter.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    fn nonneg(self) -> Bool { self.x >= 0 }
    fn small(self) -> Bool { self.x <= 1000 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::nonneg];
    constraints = [State::small];
}
"#,
    );

    let out = spock().args(["prove", "--ignore-expect", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("m: proved "), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");
    // The proof is of the constrained model, and says so.
    assert!(
        stdout.contains("note: assumed by `spock prove`: constraints State::small"),
        "stdout: {stdout}"
    );

    let out = spock().args(["prove", "--ignore-expect", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["outcome"]["kind"], "proved");
    assert_eq!(v["assumed"], serde_json::json!(["State::small"]));
    assert_eq!(v["failed"], 0);
    assert!(v["proved"].as_u64().unwrap() > 0);
}

#[test]
fn prove_reports_cti_and_quote_on_failure() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "bad.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn x_nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::x_nonneg];
}
"#,
    );

    let out = spock().args(["prove", "--ignore-expect", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("doesn't preserve State::x_nonneg"), "stdout: {stdout}");
    assert!(stdout.contains("counterexample to induction:"), "stdout: {stdout}");
    assert!(stdout.contains("  pre-state:\n"), "stdout: {stdout}");
    assert!(stdout.contains("  step: State::step\n"), "stdout: {stdout}");
    assert!(!stdout.contains("1  State::init"), "CTI pre-state is not initial:\n{stdout}");
    assert!(stdout.contains("— Spock"), "stdout: {stdout}");

    let out = spock().args(["prove", "--ignore-expect", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["outcome"]["kind"], "failed");
    assert!(!v["failures"].as_array().unwrap().is_empty());
    assert!(v["failures"][0]["pre"].is_object());
    assert!(v["failures"][0]["post"].is_object());
}

#[test]
fn check_symbolic_finds_bug_and_passes_safe_model() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let bad = write_spec(
        &dir,
        "bad_sym.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    fn below_three(self) -> Bool { self.x < 3 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::below_three];
}
"#,
    );

    let out = spock()
        .args(["check", "--ignore-expect", &bad, "--symbolic", "--depth", "5"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("invariant State::below_three is violated"), "stdout: {stdout}");
    assert!(stdout.contains("4 states"), "stdout: {stdout}");
    assert!(stdout.contains("— Spock"), "stdout: {stdout}");

    let out = spock()
        .args(["check", "--ignore-expect", &bad, "--symbolic", "--depth", "5", "--json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["mode"], "symbolic");
    assert_eq!(v["outcome"]["kind"], "invariant");
    assert_eq!(v["trace"].as_array().unwrap().len(), 4);

    // Within depth 2, x reaches at most 2 < 3 so symbolic check passes.
    let out = spock()
        .args(["check", "--ignore-expect", &bad, "--symbolic", "--depth", "2"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("ok, symbolic up to depth 2"), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");
}

#[test]
fn prove_handles_unbound_abstract_types_and_consts() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "tcommit_unbounded.spock",
        r#"
type RM;

const N: Int;

type RmState =
    | Working
    | Prepared
    | Committed
    | Aborted

struct State {
    rm: Map<RM, RmState>,
    count: Int,
}

fn n_pos() -> Bool {
    N >= 1
}

impl State {
    action init() -> State {
        State { rm: {r -> Working for r: RM}, count: 0 }
    }

    action prepare(self, r: RM) -> State {
        require self.rm[r] == Working;
        Self {
            ..self,
            rm: self.rm.update(r, Prepared),
            count: self.count + 1,
        }
    }

    action commit(self, r: RM) -> State {
        require self.rm[r] == Prepared;
        require all other: RM {
            self.rm[other] == Prepared || self.rm[other] == Committed
        };
        Self {
            ..self,
            rm: self.rm.update(r, Committed),
        }
    }

    action abort(self, r: RM) -> State {
        require self.rm[r] == Working || self.rm[r] == Prepared;
        require all other: RM {
            self.rm[other] != Committed
        };
        Self {
            ..self,
            rm: self.rm.update(r, Aborted),
        }
    }

    action next(self) -> State {
        any r: RM { self.prepare(r), self.commit(r), self.abort(r), }
    }

    fn consistent(self) -> Bool {
        all r1: RM,
        r2: RM {
            !(self.rm[r1] == Aborted && self.rm[r2] == Committed)
        }
    }

    fn ind_inv(self) -> Bool {
        self.consistent()
        && self.count >= 0
        && (
            all r: RM {
                self.rm[r] == Committed
                ==> all o: RM {
                    self.rm[o] != Working
                }
            }
        )
    }
    fn countable(self) -> Bool { self.count <= 1000000 }
}

model unbounded {
    init = State::init;
    next = State::next;
    assumptions = [n_pos];
    invariants = [State::consistent];
    inductive = [State::ind_inv];
    constraints = [State::countable];
}
"#,
    );

    let out =
        spock().args(["prove", "--ignore-expect", &spec, "--model", "unbounded"]).output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("unbounded: proved "), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");

    // The shared suite automatically proves an abstract model with applicable obligations.
    let chk =
        spock().args(["check", "--ignore-expect", &spec, "--model", "unbounded"]).output().unwrap();
    assert_eq!(chk.status.code(), Some(0), "{}", String::from_utf8_lossy(&chk.stderr));
    assert!(String::from_utf8_lossy(&chk.stdout).contains("unbounded: proved "));
}

#[test]
fn prove_and_symbolic_report_unchecked_deadlock_and_liveness() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "live.spock",
        r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        Self {
            ..self,
            x: self.x + 1,
        }
    }

    fn nonneg(self) -> Bool {
        self.x >= 0
    }

    fn small(self) -> Bool {
        self.x <= 1000
    }

    fn reaches_five() -> Temporal {
        eventually(fn(s: State) { s.x == 5 })
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::nonneg];
    constraints = [State::small];
    properties = [State::reaches_five];
}
"#,
    );

    let out = spock().args(["prove", "--ignore-expect", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("warning: not checked by `spock prove`: deadlock, State::reaches_five"),
        "stdout: {stdout}"
    );

    let out = spock().args(["prove", "--ignore-expect", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["unchecked"], serde_json::json!(["deadlock", "State::reaches_five"]));

    let out = spock()
        .args(["check", "--ignore-expect", &spec, "--symbolic", "--depth", "2", "--json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["unchecked"], serde_json::json!(["deadlock", "State::reaches_five"]));
}

#[test]
fn prove_conjunct_failure_shows_source_span_and_liveness_only_says_nothing_to_prove() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let split = write_spec(
        &dir,
        "split.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn both(self) -> Bool { self.x >= 0 && self.y <= 10 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::both];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &split]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("--> "), "expected source span for split conjunct:\n{stdout}");
    assert!(stdout.contains("fn both"), "expected span on `fn both`:\n{stdout}");

    let liveness_only = write_spec(
        &dir,
        "live_only.spock",
        r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action step(self) -> State {
        Self {
            ..self,
            x: 5,
        }
    }

    fn reaches_five() -> Temporal {
        eventually(fn(s: State) { s.x == 5 })
    }
}

model m {
    init = State::init;
    next = State::step;
    properties = [State::reaches_five];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &liveness_only]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("nothing to prove (0 obligations"), "stdout:\n{stdout}");
    assert!(!stdout.contains("proved 0/0"), "stdout:\n{stdout}");
    assert!(
        stdout.contains("warning: not checked by `spock prove`: State::reaches_five"),
        "stdout:\n{stdout}"
    );
}

#[test]
fn prove_exits_10_on_contradictory_assumptions() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let vacuous = write_spec(
        &dir,
        "vacuous.spock",
        r#"
const N: Int;
fn bad_a() -> Bool { N > 5 }
fn bad_b() -> Bool { N < 0 }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::next;
    assumptions = [bad_a, bad_b];
    invariants = [State::ok];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &vacuous]).output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(10),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn prove_triages_reachable_and_unreachable_ctis() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();

    // Unreachable CTI: y is always 0, so x_nonneg holds on all reachable states, but isn't
    // inductive without `y >= 0`.
    let weak = write_spec(
        &dir,
        "weak.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn x_nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::x_nonneg];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &weak]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("triage: pre-state is unreachable within 6 steps (strengthen `inductive`)"),
        "stdout:\n{stdout}"
    );
    let out_json = spock().args(["prove", "--ignore-expect", &weak, "--json"]).output().unwrap();
    assert_eq!(out_json.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out_json.stdout).unwrap();
    assert_eq!(v["failures"][0]["reachability"]["kind"], "unreachable");
    assert_eq!(v["failures"][0]["reachability"]["depth"], 6);

    // `--triage-depth 0` skips triage cleanly.
    let out_no_triage = spock()
        .args(["prove", "--ignore-expect", &weak, "--triage-depth", "0", "--json"])
        .output()
        .unwrap();
    assert_eq!(out_no_triage.status.code(), Some(12));
    let v_off: Value = serde_json::from_slice(&out_no_triage.stdout).unwrap();
    assert!(v_off["failures"][0].get("reachability").is_none());

    // Reachable CTI: real protocol bug reached in 1 step (`x = 0 -> 1`, then `step` yields `2`).
    let bug = write_spec(
        &dir,
        "bug.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { Self { ..self, x: self.x + 1 } }
    fn small(self) -> Bool { self.x < 2 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::small];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &bug]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("triage: pre-state is reachable in 1 step (real bug):"),
        "stdout:\n{stdout}"
    );
    let out_json = spock().args(["prove", "--ignore-expect", &bug, "--json"]).output().unwrap();
    assert_eq!(out_json.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out_json.stdout).unwrap();
    assert_eq!(v["failures"][0]["reachability"]["kind"], "reachable");
    assert_eq!(v["failures"][0]["reachability"]["steps"], 1);
    assert_eq!(v["failures"][0]["reachability"]["witness"].as_array().unwrap().len(), 2);
}

/// F0017 ML-S: a liveness property stops being reported as not checked only for a model whose
/// ranking's obligations are all proved.
#[test]
fn prove_reports_a_liveness_property_as_checked_only_with_a_proved_ranking() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "ranked.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { require self.x < 5; Self { x: self.x + 1 } }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 5 }
    fn done(self) -> Bool { self.x == 5 }
    fn left(self) -> Int { 5 - self.x }
    fn up(self) -> Int { self.x }
    fn live() -> Temporal { eventually(State::done) }
}
model unranked {
    init = State::init;
    next = State::inc;
    deadlock = false;
    fairness = [weakly_fair(State::inc)];
    invariants = [State::bounded];
    properties = [State::live];
}
model ranked {
    ..unranked;
    rankings = [ranking(State::live, [(State::left, State::inc)])];
}
model misranked {
    ..unranked;
    rankings = [ranking(State::live, [(State::up, State::inc)])];
}
"#,
    );
    let prove = |model: &str| {
        let out = spock()
            .args(["prove", "--ignore-expect", &spec, "--model", model, "--json"])
            .output()
            .unwrap();
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        (out.status.code(), v)
    };
    let live = serde_json::json!(["State::live"]);
    let (_, unranked) = prove("unranked");
    assert_eq!(unranked["unchecked"], live);
    assert!(unranked.get("liveness").is_none(), "{unranked}");

    let (code, ranked) = prove("ranked");
    assert_eq!(code, Some(0), "{ranked}");
    assert_eq!(ranked["unchecked"], serde_json::json!([]));
    assert_eq!(ranked["liveness"]["certified"], live);
    assert_eq!(ranked["liveness"]["agree"], "yes");
    assert_eq!(ranked["liveness"]["sub_actions"][0]["by"], "next itself");

    let (code, misranked) = prove("misranked");
    assert_ne!(code, Some(0), "{misranked}");
    assert_eq!(misranked["outcome"]["kind"], "failed");
    assert_eq!(misranked["unchecked"], live);
    assert_eq!(misranked["liveness"]["certified"], serde_json::json!([]));

    let out =
        spock().args(["prove", "--ignore-expect", &spec, "--model", "ranked"]).output().unwrap();
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("note: rankings certify State::live"), "stdout: {stdout}");
    assert!(!stdout.contains("not checked by `spock prove`"), "stdout: {stdout}");
}

#[test]
fn nonvacuity_is_an_explicit_local_policy() {
    let help = spock().args(["prove", "--help"]).output().unwrap();
    assert!(help.status.success());
    let text = String::from_utf8(help.stdout).unwrap();
    assert!(text.contains("--require-nonvacuity"), "{text}");
    assert!(!text.contains("--experimental-nonvacuity"), "{text}");
    for flag in ["--require-nonvacuity", "--experimental-nonvacuity"] {
        let out = spock().args(["prove", flag, "example.spock"]).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("--local"), "{out:?}");
    }
}

#[test]
fn nonvacuity_can_reject_a_successful_proof() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "nonvacuity.spock",
        r#"
fn hidden_flag() -> Bool { false ==> false }
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action stay(self) -> State { self }
    action escape(self) -> State { State { n: 1 } }
    fn zero(self) -> Bool { self.n == 0 }
    fn one(self) -> Bool { self.n == 1 }
    fn unreachable() -> Temporal { always(State::one ==> State::zero) }
    fn reachable() -> Temporal { always(State::zero ==> State::zero) }
    fn helper(self) -> Bool { self.zero() ==> self.zero() }
    fn hidden() -> Temporal { always(State::helper) }
    fn history_trigger() -> Temporal { always(State::one ==> once(State::zero)) }
    fn bounded_trigger() -> Temporal { within(1) { leads_to(State::one, State::zero) } }
    fn history_only() -> Temporal { always(once(State::zero)) }
    fn bounded_only() -> Temporal { within(1) { inevitably(State::zero) } }
}
model base {
    init = State::init; next = State::stay;
    invariants = [State::zero]; deadlock = false;
}
model stuck { ..base; fairness = [weakly_fair(State::escape)]; }
model vacuous { ..base; properties = [State::unreachable]; }
model hit { ..base; properties = [State::reachable]; }
model domain_case {
    ..base;
    properties = [all b in {hidden_flag()} { always(State::zero ==> State::zero) }];
}
model helper_case { ..base; properties = [State::hidden]; }
model history_case { ..base; properties = [State::history_trigger]; }
model bounded_case { ..base; properties = [State::bounded_trigger]; }
model no_trigger { ..base; properties = [State::history_only, State::bounded_only]; }
"#,
    );
    let run = |model: &str, flags: &[&str]| {
        spock()
            .args(["prove", "--local", "--no-cache", "--model", model, &spec])
            .args(flags)
            .output()
            .unwrap()
    };
    let flag = "--require-nonvacuity";
    let legacy = run("vacuous", &["--experimental-nonvacuity", "--ignore-expect"]);
    assert_eq!(legacy.status.code(), Some(10), "{legacy:?}");
    // History and branching-time lowering move implications out of the linear tree.
    // Neither may disappear just because the invariant proved and the machine is closed.
    for model in ["history_case", "bounded_case", "helper_case"] {
        let out = run(model, &[flag, "--ignore-expect", "--json"]);
        let json: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(json["outcome"]["kind"], "proved", "{model}: {json}");
        let diag = &json["nonvacuity"];
        assert_eq!(diag["machine_closed"], true, "{model}: {json}");
        assert_eq!(diag["triggers"].as_array().unwrap().len(), 1, "{model}: {json}");
        assert_eq!(diag["triggers"][0]["status"], "unsupported", "{model}: {json}");
        assert_eq!(diag["policy"], "inconclusive");
        assert_eq!(diag["coverage"], "unsupported");
        assert_eq!(json["passed"], false);
        assert_eq!(out.status.code(), Some(15), "{out:?}");
    }
    let mixed = run("domain_case", &[flag, "--ignore-expect", "--json"]);
    let json: Value = serde_json::from_slice(&mixed.stdout).unwrap();
    assert_eq!(json["outcome"]["kind"], "proved", "{json}");
    let diag = &json["nonvacuity"];
    assert_eq!(diag["machine_closed"], true, "{json}");
    let rows = diag["triggers"].as_array().unwrap();
    assert!(rows.iter().any(|row| row["status"] == "witnessed"), "{json}");
    assert_eq!(mixed.status.code(), Some(15), "{json}");
    assert_eq!(diag["policy"], "inconclusive");
    assert_eq!(diag["coverage"], "unsupported");
    assert_eq!(json["passed"], false);
    assert!(rows.iter().any(|row| row["status"] == "unsupported"), "{json}");

    let plain = run("no_trigger", &[flag, "--ignore-expect", "--json"]);
    let json: Value = serde_json::from_slice(&plain.stdout).unwrap();
    assert_eq!(json["outcome"]["kind"], "proved");
    assert_eq!(json["nonvacuity"]["machine_closed"], true);
    assert_eq!(plain.status.code(), Some(15), "{json}");
    assert_eq!(json["passed"], false);
    assert!(json["nonvacuity"]["triggers"].as_array().unwrap().is_empty());
    assert_eq!(json["nonvacuity"]["coverage"], "no_applicable_trigger");
    assert_eq!(json["nonvacuity"]["policy"], "inconclusive");
    let text = run("no_trigger", &[flag]);
    assert!(String::from_utf8_lossy(&text.stdout).contains("no applicable trigger"));

    for (model, reason) in
        [("vacuous", "vacuous antecedent (unreachable)"), ("stuck", "machine not closed")]
    {
        let baseline = run(model, &["--ignore-expect", "--json"]);
        assert!(baseline.status.success(), "{baseline:?}");
        let proof: Value = serde_json::from_slice(&baseline.stdout).unwrap();
        assert_eq!(proof["outcome"]["kind"], "proved");
        assert!(proof.get("nonvacuity").is_none());

        let out = run(model, &[flag, "--ignore-expect", "--json"]);
        assert_eq!(out.status.code(), Some(10), "{out:?}");
        let json: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(json["outcome"], proof["outcome"]);
        assert_eq!(json["passed"], false);
        let diag = &json["nonvacuity"];
        assert_eq!(diag["status"], "complete");
        assert_eq!(diag["policy"], "failed");
        if model == "stuck" {
            assert_eq!(diag["machine_closed"], false);
            assert_eq!(diag["fair_states"], 0);
            assert_eq!(diag["blocked_prefix"].as_array().unwrap().len(), 1);
        } else {
            assert_eq!(diag["machine_closed"], true);
            assert_eq!(diag["triggers"][0]["status"], "unreachable");
        }
        let text = run(model, &[flag]);
        assert_eq!(text.status.code(), Some(1), "{text:?}");
        assert!(String::from_utf8_lossy(&text.stdout).contains(reason), "{text:?}");
    }
    let ok = run("hit", &[flag, "--ignore-expect", "--json"]);
    assert!(ok.status.success(), "{ok:?}");
    let json: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(json["nonvacuity"]["triggers"][0]["status"], "witnessed");
    assert_eq!(json["nonvacuity"]["machine_closed"], true);
    assert_eq!(json["nonvacuity"]["policy"], "passed");
    assert_eq!(json["nonvacuity"]["coverage"], "witnessed");
    // A fair hit does not prove the implication.
    assert_eq!(run("hit", &[flag]).status.code(), Some(15));
    assert_eq!(run("base", &[flag]).status.code(), Some(15));
    assert_eq!(run("base", &[flag, "--no-vacuity"]).status.code(), Some(2));
}
