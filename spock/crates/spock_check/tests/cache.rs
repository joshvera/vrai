//! The cache answers a run only with the report of the same build on the same program and
//! options (RFD0002): every edit that can change the answer misses, and nothing else does.

use spock_check::{Cache, Checked, Source, check};
use spock_engine::{Options, Outcome, Report};
use spock_ir::Program;

/// A counter with two models: `a` violates `small` after 4 states, `b` stops at 2.
const SPEC: &str = "const N: Int;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < N;
        Self { ..self, x: self.x + 1 }
    }
    fn small(self) -> Bool { self.x < 3 }
}
model a { const N = 5; init = State::init; next = State::next; invariants = [State::small]; }
model b { const N = 2; init = State::init; next = State::next; deadlock = false; }
";

fn load(source: &str, model: &str) -> Program {
    spock_types::load("test.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("test.spock", source)))
}

#[test]
fn no_history_goals_preserves_program_cache_digest() {
    // Program component of the cache key at c96e9ae6, before Model::covers.
    let p = load(SPEC, "a");
    assert!(p.model.covers.is_empty());
    assert_eq!(
        spock_cache::Digest::of(&p).to_string(),
        "d8d856af4899ca958dc2481e0647b06bb602cbfdb78deedde1d23da9f4d056e4"
    );
}

fn options(workers: usize) -> Options {
    Options { workers, progress: false, max_distinct: None, ..Options::default() }
}

/// What a report says, without how long the run took.
fn answer(report: &Report) -> (u64, u64, u32, Outcome, Vec<String>) {
    let r = report;
    (r.distinct, r.generated, r.depth, r.outcome.clone(), r.unchecked.clone())
}

fn cached(checked: &Checked) -> bool {
    matches!(checked.source, Source::Cache { .. })
}

struct Fixture {
    _dir: tempfile::TempDir,
    cache: Cache,
}

fn cache() -> Fixture {
    let dir = tempfile::tempdir().unwrap();
    let cache = Cache::open(dir.path()).expect("a cache in a fresh directory");
    Fixture { _dir: dir, cache }
}

#[test]
fn a_second_run_is_answered_with_the_first_runs_report() {
    let f = cache();
    let program = load(SPEC, "a");
    let first = check(&program, &options(1), Some(&f.cache));
    assert!(!cached(&first));
    assert!(matches!(first.report.outcome, Outcome::InvariantViolated { .. }));
    let second = check(&program, &options(1), Some(&f.cache));
    assert!(cached(&second));
    assert_eq!(answer(&second.report), answer(&first.report));
    assert_eq!(second.report.elapsed, first.report.elapsed, "the time is the first run's");
    let fresh = check(&program, &options(1), None);
    assert!(!cached(&fresh));
    assert_eq!(answer(&fresh.report), answer(&first.report));
}

#[test]
fn the_worker_count_isnt_in_the_key() {
    let f = cache();
    let program = load(SPEC, "a");
    check(&program, &options(1), Some(&f.cache));
    let four = check(&program, &options(4), Some(&f.cache));
    assert!(cached(&four));
}

#[test]
fn every_edit_that_can_change_the_answer_misses() {
    let edits = [
        ("a constant", "model a { const N = 5;", "model a { const N = 6;"),
        ("an invariant", "self.x < 3 }", "self.x < 4 }"),
        ("next", "x: self.x + 1", "x: self.x + 2"),
        ("a span", "struct State", "\nstruct State"),
    ];
    for (what, old, new) in edits {
        let f = cache();
        check(&load(SPEC, "a"), &options(1), Some(&f.cache));
        assert_eq!(SPEC.matches(old).count(), 1, "{what}");
        let edited = check(&load(&SPEC.replace(old, new), "a"), &options(1), Some(&f.cache));
        assert!(!cached(&edited), "editing {what} misses");
    }
    let f = cache();
    let program = load(SPEC, "a");
    check(&program, &options(1), Some(&f.cache));
    let capped = Options { max_distinct: Some(2), ..options(1) };
    let first = check(&program, &capped, Some(&f.cache));
    assert!(!cached(&first), "another --max-distinct misses");
    assert!(matches!(first.report.outcome, Outcome::Error { .. }));
    assert!(cached(&check(&program, &capped, Some(&f.cache))), "and is kept under its own key");
}

#[test]
fn an_edit_to_another_model_keeps_the_key() {
    let f = cache();
    check(&load(SPEC, "a"), &options(1), Some(&f.cache));
    let edited = SPEC.replace("model b { const N = 2;", "model b { const N = 3;");
    assert!(cached(&check(&load(&edited, "a"), &options(1), Some(&f.cache))));
    assert!(!cached(&check(&load(&edited, "b"), &options(1), Some(&f.cache))));
}

#[test]
fn a_corrupt_store_is_a_miss_and_is_written_again() {
    let dir = tempfile::tempdir().unwrap();
    let cache = Cache::open(dir.path()).unwrap();
    let program = load(SPEC, "b");
    let first = check(&program, &options(1), Some(&cache));
    let store = dir.path().join("v1/store");
    let bytes = std::fs::read(&store).expect("a run writes the store");
    std::fs::write(&store, &bytes[..bytes.len() / 2]).unwrap();
    let again = check(&program, &options(1), Some(&cache));
    assert!(!cached(&again), "a truncated store is a miss");
    assert_eq!(answer(&again.report), answer(&first.report));
    assert!(cached(&check(&program, &options(1), Some(&cache))));
}

#[test]
fn a_cache_that_cant_be_created_isnt_opened() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("file");
    std::fs::write(&file, "").unwrap();
    assert!(Cache::open(&file.join("cache")).is_none());
}

#[test]
fn a_sweep_of_more_checks_than_the_paired_models_keeps_every_report() {
    let f = cache();
    let models: Vec<Program> = (0..200)
        .map(|n| {
            load(
                &SPEC.replace("model b { const N = 2;", &format!("model b {{ const N = {n};")),
                "b",
            )
        })
        .collect();
    for program in &models {
        assert!(!cached(&check(program, &options(1), Some(&f.cache))));
    }
    for program in &models {
        assert!(cached(&check(program, &options(1), Some(&f.cache))));
    }
}

#[test]
fn an_edit_misses_the_report_but_keeps_the_models_size() {
    let f = cache();
    assert_eq!(f.cache.expected_distinct(&load(SPEC, "b")), None);
    check(&load(SPEC, "b"), &options(1), Some(&f.cache));
    let edited = load(&SPEC.replace("model b { const N = 2;", "model b { const N = 3;"), "b");
    assert_eq!(f.cache.expected_distinct(&edited), Some(3), "the count of the last check of b");
    assert!(!cached(&check(&edited, &options(1), Some(&f.cache))));
    assert_eq!(f.cache.expected_distinct(&edited), Some(4));
    assert_eq!(f.cache.expected_distinct(&load(SPEC, "a")), None, "another model's isn't");
}

#[test]
fn session_batches_hits_and_misses_into_one_commit() {
    let f = cache();
    let models: Vec<Program> = (0..16)
        .map(|n| {
            load(
                &SPEC.replace("model b { const N = 2;", &format!("model b {{ const N = {n};")),
                "b",
            )
        })
        .collect();
    // Cold session: all misses, single commit populates the store.
    {
        let session = f.cache.session();
        for program in &models {
            assert!(!cached(&spock_check::check_in(program, &options(1), Some(&session))));
        }
        session.commit();
    }
    // Warm session: all hits answered from the single snapshot.
    {
        let session = f.cache.session();
        for program in &models {
            let hit = spock_check::check_in(program, &options(1), Some(&session));
            assert!(cached(&hit));
            assert_eq!(hit.report.outcome, Outcome::Ok);
        }
        session.commit();
    }
}

#[test]
fn sessions_share_keys_and_retain_model_sizes_across_edits() {
    let f = cache();
    let original = load(SPEC, "b");
    let edited = load(&SPEC.replace("model b { const N = 2;", "model b { const N = 3;"), "b");
    let first = check(&original, &options(1), Some(&f.cache));
    {
        let session = f.cache.session();
        let hit = spock_check::check_in(&original, &options(4), Some(&session));
        assert!(cached(&hit));
        assert_eq!(answer(&hit.report), answer(&first.report));
        let fresh = spock_check::check_in(&edited, &options(1), Some(&session));
        assert!(!cached(&fresh));
        assert_eq!(fresh.report.distinct, 4);
        assert_eq!(f.cache.expected_distinct(&edited), Some(3));
    }
    assert_eq!(f.cache.expected_distinct(&edited), Some(4));
    assert!(cached(&check(&edited, &options(1), Some(&f.cache))));
    assert_eq!(f.cache.expected_distinct(&load(SPEC, "a")), None);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_session_memory_stop_preserves_the_previous_hint_and_allows_a_retry() {
    let f = cache();
    let original = load(SPEC, "b");
    let edited = load(&SPEC.replace("model b { const N = 2;", "model b { const N = 3;"), "b");
    check(&original, &options(1), Some(&f.cache));
    let limited = Options { max_memory_bytes: Some(1), ..options(1) };
    for _ in 0..2 {
        let session = f.cache.session();
        let stopped = spock_check::check_in(&edited, &limited, Some(&session));
        assert!(!cached(&stopped));
        assert!(stopped.report.outcome.is_out_of_memory());
        session.commit();
        assert_eq!(f.cache.expected_distinct(&edited), Some(3));
    }
    let session = f.cache.session();
    let retry = spock_check::check_in(&edited, &options(1), Some(&session));
    assert!(!cached(&retry));
    assert_eq!(retry.report.outcome, Outcome::Ok);
    session.commit();
    assert_eq!(f.cache.expected_distinct(&edited), Some(4));
    assert!(cached(&check(&edited, &options(1), Some(&f.cache))));
}
