//! Checks a model, answered from the cache when nothing the answer depends on changed
//! (RFD0002, stage 1: results).
//!
//! A report's key is the spock build, the lowered program with its spans, and the options that
//! change the answer. The program is what the engine reads, so the key covers every file the
//! model was lowered from and nothing else. `SPOCK_PACK=0` is in it too, since the report names
//! the seen set the search used. The worker count isn't in it: the engine reports the
//! same with any number of workers, violations included (RFD0004).
//!
//! It also remembers how many distinct states the last check of each spec file's model found,
//! by file and model name, whatever changed in them since: a check that misses starts its seen
//! set with room for that many (`Options::expected_distinct`), instead of growing to it. Editing
//! a spec misses the report, but rarely changes the size of the model much.
//!
//! The cache never changes an answer: anything missing, corrupt or unreadable is a miss, and
//! anything unwritable is skipped.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Mutex,
    time::SystemTime,
};

use serde::{Deserialize, Serialize};
use spock_cache::{BuildId, CacheDir, Digest, Generation, Retention, Store};
use spock_engine::{Options, Report};
use spock_ir::Program;

/// The on-disk layout. Another version's directory is never read.
const FORMAT: &str = "v1";
/// Where the digests of the binaries that used the cache are remembered.
const BUILDS: &str = "builds";
/// Where reports are kept, by key.
const STORE: &str = "store";
/// Where the distinct-state counts of the last check of each model are kept, by
/// [`HintKey`].
const HINTS: &str = "hints";
/// The most models whose counts are kept: past it, the file starts over.
const MAX_HINTS: usize = 4096;
/// How long reports are kept. A generation is one check that found something new, so a sweep of
/// the paired models is 150 of them, and this keeps a few builds' sweeps. Reports are small (the
/// 150 models' take 36 KB), and the store is read whole on every check: the size cap bounds that.
const RETENTION: Retention = Retention { generations: 4096, max_bytes: 16 << 20 };

/// A cache of reports, for the running build.
pub struct Cache {
    dir: CacheDir,
    build: BuildId,
    /// Serializes read-modify-write of `STORE` when several threads check models in parallel.
    write: Mutex<()>,
}

impl Cache {
    /// The cache in `path`, created if needed. `None` if it can't be created, or the running
    /// binary can't be read to tell its build: then a check runs without a cache.
    pub fn open(path: &Path) -> Option<Cache> {
        let dir = CacheDir::open(&path.join(FORMAT))?;
        let build = BuildId::current(&dir, BUILDS)?;
        Some(Cache { dir, build, write: Mutex::new(()) })
    }

    /// Open a cache directory with an explicit [`BuildId`] (for tests and WASI targets where the
    /// running executable path isn't exposed via `dladdr`).
    pub fn open_with_build(path: &Path, build: BuildId) -> Option<Cache> {
        let dir = CacheDir::open(&path.join(FORMAT))?;
        Some(Cache { dir, build, write: Mutex::new(()) })
    }

    /// Where the cache is unless a run says otherwise: `$SPOCK_CACHE_DIR`, or spock's folder in
    /// the user's cache directory, which every worktree shares.
    pub fn default_path() -> Option<PathBuf> {
        if let Some(dir) = std::env::var_os("SPOCK_CACHE_DIR") {
            return Some(dir.into());
        }
        let home = || std::env::var_os("HOME").map(PathBuf::from);
        if cfg!(target_os = "macos") {
            return Some(home()?.join("Library/Caches/spock"));
        }
        match std::env::var_os("XDG_CACHE_HOME") {
            Some(dir) => Some(PathBuf::from(dir).join("spock")),
            None => Some(home()?.join(".cache/spock")),
        }
    }

    /// Opens a suite-level cache session: reads the store from disk once into an immutable
    /// snapshot, serves all hits from memory, and merges all `used`/`added` keys in a single
    /// atomic commit when [`Session::commit`] is called (or when the session is dropped).
    pub fn session(&self) -> Session<'_> {
        let snapshot: Store = self.dir.read(STORE).unwrap_or_default();
        Session {
            cache: self,
            snapshot,
            hints: self.dir.read(HINTS).unwrap_or_default(),
            pending: Mutex::new(Pending::default()),
            committed: std::sync::atomic::AtomicBool::new(false),
        }
    }

    /// Merges what a run used and found into the store as it is on disk now, so that runs side
    /// by side lose as little as possible.
    fn commit(&self, generation: &Generation) {
        let _guard = self.write.lock().unwrap_or_else(|e| e.into_inner());
        let mut store: Store = self.dir.read(STORE).unwrap_or_default();
        if store.commit(generation, RETENTION) {
            self.dir.write(STORE, &store);
        }
    }
}

/// What a hint is kept by: the spec file and the model, not their contents, so that it
/// outlives an edit.
#[derive(Serialize)]
struct HintKey<'a> {
    file: Option<&'a str>,
    model: &'a str,
}

impl Cache {
    fn hint_key(program: &Program) -> Option<String> {
        let key =
            HintKey { file: program.files.first().map(String::as_str), model: &program.model.name };
        Digest::try_of(&key).map(|digest| digest.to_string())
    }

    /// How many distinct states the last check of `program`'s model found, if one was kept.
    pub fn expected_distinct(&self, program: &Program) -> Option<u64> {
        let hints: BTreeMap<String, u64> = self.dir.read(HINTS)?;
        hints.get(&Cache::hint_key(program)?).copied()
    }

    // Merge only this run's updates to preserve other sessions' hints for unrelated models.
    fn keep_hints(&self, updates: impl IntoIterator<Item = (String, u64)>) {
        let _guard = self.write.lock().unwrap_or_else(|e| e.into_inner());
        let mut hints: BTreeMap<String, u64> = self.dir.read(HINTS).unwrap_or_default();
        let mut changed = false;
        for (key, distinct) in updates {
            if hints.get(&key) == Some(&distinct) {
                continue;
            }
            if hints.len() >= MAX_HINTS {
                hints.clear();
            }
            hints.insert(key, distinct);
            changed = true;
        }
        if changed {
            self.dir.write(HINTS, &hints);
        }
    }
}

#[derive(Default)]
struct Pending {
    reports: Generation,
    hints: BTreeMap<String, u64>,
}

/// A suite-scoped snapshot of a [`Cache`] that amortizes disk reads and writes across many models.
pub struct Session<'a> {
    cache: &'a Cache,
    snapshot: Store,
    hints: BTreeMap<String, u64>,
    pending: Mutex<Pending>,
    committed: std::sync::atomic::AtomicBool,
}

impl Session<'_> {
    /// Merge reports in one batch, then persist the updated sizing hints.
    pub fn commit(mut self) {
        self.flush();
    }

    fn flush(&mut self) {
        if self.committed.swap(true, std::sync::atomic::Ordering::AcqRel) {
            return;
        }
        let pending = self.pending.get_mut().unwrap_or_else(|e| e.into_inner());
        if !pending.reports.is_empty() {
            self.cache.commit(&pending.reports);
        }
        if !pending.hints.is_empty() {
            self.cache.keep_hints(std::mem::take(&mut pending.hints));
        }
    }
}

impl Drop for Session<'_> {
    fn drop(&mut self) {
        self.flush();
    }
}

/// A report, and where it came from.
pub struct Checked {
    pub report: Report,
    pub source: Source,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// The engine checked the model.
    Checked,
    /// The report of an earlier run of the same build on the same program and options, which
    /// finished at `when`.
    Cache { when: SystemTime },
}

impl Source {
    /// What to tell a person about where the report came from, if it wasn't this run's check:
    /// "answered from the cache (checked 2026-11-29T10:31:07Z)".
    pub fn note(&self) -> Option<String> {
        match self {
            Source::Checked => None,
            Source::Cache { when } => Some(format!(
                "answered from the cache (checked {})",
                humantime::format_rfc3339_seconds(*when)
            )),
        }
    }
}

/// What the cache keeps for a key.
#[derive(Serialize, Deserialize)]
struct Kept {
    report: Report,
    when: SystemTime,
}

/// What a report depends on.
#[derive(Serialize)]
struct Key<'a> {
    format: &'static str,
    build: BuildId,
    program: &'a Program,
    max_distinct: Option<u64>,
    /// Whether the search may pack its states (`SPOCK_PACK=0` says no): the report names the
    /// seen set it used, so a run without packing mustn't print a packed run's report.
    packing: bool,
    coi: bool,
    por: bool,
}

impl Cache {
    fn report_key(&self, program: &Program, options: &Options) -> Option<Digest> {
        Digest::try_of(&Key {
            format: FORMAT,
            build: self.build,
            program,
            max_distinct: options.max_distinct,
            packing: spock_engine::seen::packing_allowed(),
            coi: options.coi,
            por: options.por,
        })
    }
}

/// Checks `program` as `spock_engine::check` does, answered from `session`'s in-memory snapshot
/// when present and batching cache updates until [`Session::commit`].
pub fn check_in(program: &Program, options: &Options, session: Option<&Session<'_>>) -> Checked {
    let Some(session) = session else {
        return Checked { report: spock_engine::check(program, options), source: Source::Checked };
    };
    let key = session.cache.report_key(program, options);
    let Some(key) = key else {
        return Checked { report: spock_engine::check(program, options), source: Source::Checked };
    };
    if let Some(kept) =
        session.snapshot.get(&key).and_then(|bytes| postcard::from_bytes::<Kept>(bytes).ok())
    {
        session.pending.lock().unwrap_or_else(|e| e.into_inner()).reports.used.push(key);
        return Checked { report: kept.report, source: Source::Cache { when: kept.when } };
    }
    let hint_key = Cache::hint_key(program);
    let hinted = Options {
        expected_distinct: options
            .expected_distinct
            .or_else(|| hint_key.as_ref().and_then(|key| session.hints.get(key).copied())),
        ..*options
    };
    let report = spock_engine::check(program, &hinted);
    if report.outcome.is_engine_failure() || report.outcome.is_out_of_memory() {
        return Checked { report, source: Source::Checked };
    }
    let kept = Kept { report, when: SystemTime::now() };
    let bytes = postcard::to_stdvec(&kept);
    let mut pending = session.pending.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(hint_key) = hint_key {
        pending.hints.insert(hint_key, kept.report.distinct);
    }
    if let Ok(bytes) = bytes {
        pending.reports.added.push((key, bytes.into()));
    }
    Checked { report: kept.report, source: Source::Checked }
}

/// Checks `program` as `spock_engine::check` does, answered from `cache` when it has the report
/// of the same build on the same program and options.
pub fn check(program: &Program, options: &Options, cache: Option<&Cache>) -> Checked {
    let Some(cache) = cache else {
        return Checked { report: spock_engine::check(program, options), source: Source::Checked };
    };
    let key = cache.report_key(program, options);
    // A program that doesn't serialize can't be keyed: it is checked without the cache.
    let Some(key) = key else {
        return Checked { report: spock_engine::check(program, options), source: Source::Checked };
    };
    let store: Store = cache.dir.read(STORE).unwrap_or_default();
    if let Some(kept) = store.get(&key).and_then(|bytes| postcard::from_bytes::<Kept>(bytes).ok()) {
        cache.commit(&Generation { used: vec![key], added: Vec::new() });
        return Checked { report: kept.report, source: Source::Cache { when: kept.when } };
    }
    drop(store);
    let hinted = Options {
        expected_distinct: options.expected_distinct.or_else(|| cache.expected_distinct(program)),
        ..*options
    };
    let report = spock_engine::check(program, &hinted);
    // An engine failure or host memory stop is not an answer about the model.
    if report.outcome.is_engine_failure() || report.outcome.is_out_of_memory() {
        return Checked { report, source: Source::Checked };
    }
    if let Some(hint_key) = Cache::hint_key(program) {
        cache.keep_hints([(hint_key, report.distinct)]);
    }
    let kept = Kept { report, when: SystemTime::now() };
    if let Ok(bytes) = postcard::to_stdvec(&kept) {
        cache.commit(&Generation { used: Vec::new(), added: vec![(key, bytes.into())] });
    }
    Checked { report: kept.report, source: Source::Checked }
}

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
#[test]
fn a_memory_stop_preserves_the_hint_and_leaves_the_report_uncached() {
    let dir = tempfile::tempdir().unwrap();
    let cache = Cache::open(dir.path()).unwrap();
    let source = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x < 2; State { x: self.x + 1 } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }";
    let original = spock_types::load("counter.spock", source, Some("m")).unwrap();
    let edited =
        spock_types::load("counter.spock", &source.replace("< 2", "< 3"), Some("m")).unwrap();
    let options = Options { workers: 1, ..Options::default() };
    let limited = Options { max_memory_bytes: Some(1), ..options };

    check(&original, &options, Some(&cache));
    assert_eq!(cache.expected_distinct(&edited), Some(3));
    for _ in 0..2 {
        let stopped = check(&edited, &limited, Some(&cache));
        assert!(stopped.report.outcome.is_out_of_memory());
        assert_eq!(stopped.source, Source::Checked);
        assert_eq!(cache.expected_distinct(&edited), Some(3));
    }
    let retry = check(&edited, &options, Some(&cache));
    assert_eq!(retry.source, Source::Checked);
    assert_eq!(retry.report.outcome, spock_engine::Outcome::Ok);
    assert_eq!(cache.expected_distinct(&edited), Some(4));
    assert!(matches!(check(&edited, &options, Some(&cache)).source, Source::Cache { .. }));
}
