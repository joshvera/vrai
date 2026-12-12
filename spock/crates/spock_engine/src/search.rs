//! The compiled engine's search (RFD0004): breadth first, level by level, on every core, with
//! the counts and the counterexample a one-worker TLC gives.
//!
//! Workers claim runs of the frontier and expand them with compiled code. A successor goes
//! into the one seen set with its position: the index of its parent in the frontier and its
//! own index among the parent's successors. A state found again in the same level keeps the
//! least position it was found at, which is where a one-worker search finds it first; the
//! next frontier is the level's new states sorted by position, so every level is in TLC's
//! order. A problem cuts the level: what lies after it in that order doesn't count, and the
//! counts are the ones a one-worker search reports when it stops there.
//!
//! Under a symmetry the seen set compares keys, each state's least renaming (RFD0007), and
//! keeps for each key the state found at its least position: a worker that finds a key
//! again at a lower position in the same level records its state, and the search puts it in
//! place after the level ([`Search::keep`]). Since the state kept may change, an invariant
//! violation doesn't cut the level then; the first problem is chosen after it.

use std::{
    any::Any,
    panic::AssertUnwindSafe,
    sync::{
        Arc, Barrier, Condvar, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
    },
    thread::Scope,
    time::Duration,
};

use spock_ir::{ActionId, Program};

mod probability_check;

use crate::{
    Backend, branch,
    clock::Instant,
    code::{Arg, Compiled, Fields, ImageCheck, Predicate, Src},
    compile::{CompileOptions, compile},
    live,
    pack::Codec,
    past,
    properties::{self, Live, Lowered, Needs, Setting},
    report::{
        Coverage, ENGINE_FAILED, Ending, Options, Outcome, Report, State, Value, Witness, decode,
        decode_fields, decode_overflowing, decode_state,
    },
    rt::{Error, ErrorKind, Heap},
    seen::{EntryHash, Inserted, PackedSeen, PlainSeen, Seen, SeenSet, StateId},
    split::Splitter,
    store::{FIRST_LOG2, Store},
    symmetry::{Renamer, Symmetry},
    threads,
    vm::Vm,
    word::Word,
};

/// Bits of a position for the successor's index; the rest are the parent's.
const SUCC_BITS: u32 = 32;
const SUCC_MASK: u64 = (1u64 << SUCC_BITS) - 1;
/// Frontier states a worker claims at once.
const CLAIM: usize = 32;

/// A state's words as the seen set stores them. A model without variables has one state,
/// stored as a word of zeros.
fn as_u32(words: &[Word]) -> &[u32] {
    if words.is_empty() {
        return &[0, 0];
    }
    // SAFETY: a `Word` is a `u64` (`repr(transparent)`), so its memory is two `u32`s.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u32>(), words.len() * 2) }
}

fn as_words(words: &[u32]) -> &[Word] {
    debug_assert!(words.as_ptr().cast::<u64>().is_aligned() && words.len().is_multiple_of(2));
    // SAFETY: the seen set's entries are 8-aligned, and a state is whole words.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<Word>(), words.len() / 2) }
}

enum Problem {
    /// A state the constraints exclude fails its types or an invariant: RFD0001 checks it,
    /// as TLC does, though it isn't counted or explored. What it fails, and its fields.
    Invariant(Violation, Vec<Value>),
    /// A state the constraints let in, outside its types because a map field holds a key
    /// outside its slots, so the seen set can't hold it: the name of its first field outside
    /// its type, and its fields. It counts as found, as a new state that breaks an invariant.
    Overflow(String, Vec<Value>),
    StepProperty(String, Vec<Word>),
    Deadlock,
    Error(Error),
}

struct Level {
    /// The frontier's place in [`Search::frontiers`].
    index: usize,
    frontier: Arc<[StateId]>,
    /// Each arena's length when the level began: states past it are new in this level.
    watermarks: Vec<usize>,
    claim: AtomicUsize,
    /// The frontier index of the first problem found yet: later states don't matter.
    cut: AtomicUsize,
    /// Each frontier state's successors.
    counts: Vec<AtomicU64>,
}

#[derive(Default)]
struct Found {
    new: Vec<StateId>,
    /// New states that violate an invariant, or fail evaluating one.
    violations: Vec<(StateId, Result<Violation, Error>)>,
    /// The first problem met, by position.
    event: Option<(u64, Problem)>,
    /// When finding initial states: each unit of `init` run, with the states it found.
    units: Vec<(u64, u64)>,
    /// The steps explored, if recorded: from a frontier state to a state found.
    steps: Vec<(StateId, StateId)>,
    /// Under a symmetry, states whose key was found before in this level, at a higher
    /// position: the key's id, the position, and the state.
    kept: Vec<(StateId, u64, Vec<Word>)>,
}

/// A worker's way to a state's seen-set entry: the state itself, or under a symmetry the
/// state and then its key (RFD0007).
#[derive(Default)]
struct Keys {
    renamer: Renamer,
    entry: Vec<Word>,
}

impl Keys {
    fn entry<'e>(
        &'e mut self,
        compiled: &Compiled,
        heap: &mut Heap,
        state: &'e [Word],
    ) -> &'e [Word] {
        let Some(symmetry) = &compiled.symmetry else { return state };
        let key = self.renamer.key(symmetry, heap, state);
        self.entry.clear();
        self.entry.extend_from_slice(state);
        self.entry.extend_from_slice(key);
        &self.entry
    }
}

/// What the workers do between the barriers.
#[derive(Clone)]
enum Task {
    /// Find the initial states, splitting `init` among them.
    Init,
    Level(Arc<Level>),
    /// Evaluate the liveness check's predicates on the graph (RFD0006).
    Live(Arc<LiveTask>),
}

/// Some of the liveness check's predicates to evaluate, on the graph whose states' ids are
/// `ids`.
struct LiveTask {
    eval: Arc<live::Eval>,
    job: live::Job,
    ids: Arc<[StateId]>,
}

/// The units of `init` handed out, and the first with a problem.
struct InitUnits {
    next: AtomicU64,
    cut: AtomicU64,
}

/// Lets a worker grow the tables while every other one waits.
/// Whether the workers may start: `None` while their threads are being made, then whether
/// they all were. A worker waits here before its first barrier, so a thread that can't be
/// made leaves the others to stop, not to wait at a barrier they can never pass.
#[derive(Default)]
struct Launch {
    started: Mutex<Option<bool>>,
    cv: Condvar,
}

impl Launch {
    fn open(&self, started: bool) {
        *self.started.lock().unwrap_or_else(PoisonError::into_inner) = Some(started);
        self.cv.notify_all();
    }

    /// Whether every worker thread started.
    fn wait(&self) -> bool {
        let mut started = self.started.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if let Some(started) = *started {
                return started;
            }
            started = self.cv.wait(started).unwrap_or_else(PoisonError::into_inner);
        }
    }
}

struct Grow {
    requested: AtomicBool,
    state: Mutex<GrowState>,
    cv: Condvar,
    /// A test's injected failure: every grow fails, as when memory runs out.
    #[cfg(test)]
    fail: bool,
}

impl Grow {
    fn new() -> Self {
        Grow {
            requested: AtomicBool::new(false),
            state: Mutex::new(GrowState::new(0)),
            cv: Condvar::new(),
            #[cfg(test)]
            fail: threads::tests::FAIL_GROW.get(),
        }
    }
}

/// Who is in the task, and how its grows went. Read and written under the grow lock.
struct GrowState {
    /// Workers still in the task.
    active: usize,
    /// Workers waiting in `park` for the tables to grow.
    parked: usize,
    /// How many times the tables grew, or failed to: a parked worker waits for it to change.
    generation: u64,
    /// Why growing the tables failed, if it did: every worker that parks then stops with it,
    /// so the task ends with the error instead of waiting for a grow that won't come.
    failed: Option<String>,
}

impl GrowState {
    fn new(active: usize) -> Self {
        GrowState { active, parked: 0, generation: 0, failed: None }
    }
}

struct Shared<'a> {
    workers: usize,
    program: &'a Program,
    compiled: &'a Compiled,
    seen: &'a SeenSet,
    store: &'a Store,
    start: Barrier,
    end: Barrier,
    task: Mutex<Task>,
    init: InitUnits,
    found: Mutex<Vec<Found>>,
    grow: Grow,
    /// Opened once every worker thread has started, or shut if one couldn't be.
    launch: Launch,
    done: AtomicBool,
    /// Whether to record the steps explored, for the liveness check (RFD0006).
    record: bool,
    /// With `--cover`, each action's first step, found as the levels are explored.
    firsts: Option<Firsts>,
}

/// For each action, by id, the first step that takes it: its level, and its position in
/// that level (the parent's place in the frontier, then the successor's among the
/// parent's), the least, as the coverage walk of the levels in order would meet it. A level
/// sets an action's entries only while no earlier level has, so they stay the earliest.
struct Firsts {
    level: Vec<AtomicUsize>,
    pos: Vec<AtomicU64>,
}

impl Firsts {
    fn new(actions: usize) -> Firsts {
        Firsts {
            level: (0..actions).map(|_| AtomicUsize::new(usize::MAX)).collect(),
            pos: (0..actions).map(|_| AtomicU64::new(u64::MAX)).collect(),
        }
    }

    fn saw(&self, action: usize, level: usize, pos: u64) {
        let at = self.level[action].load(Ordering::Relaxed);
        if at < level {
            return;
        }
        if at != level {
            self.level[action].store(level, Ordering::Relaxed);
        }
        self.pos[action].fetch_min(pos, Ordering::Relaxed);
    }

    /// The level and position of `action`'s first step, if a step took it.
    fn get(&self, action: usize) -> Option<(usize, u64)> {
        let level = self.level[action].load(Ordering::Relaxed);
        (level != usize::MAX).then(|| (level, self.pos[action].load(Ordering::Relaxed)))
    }
}

impl<'s> Shared<'s> {
    /// The fields of the state whose slots are `slots`.
    fn fields(&self, store: &Store, slots: &[Word]) -> Vec<Value> {
        decode_fields(self.program, &self.compiled.code.layout, store, slots)
    }

    fn needs_growth(&self) -> bool {
        self.seen.len() * 2 > self.seen.capacity() || self.store.len() * 2 > self.store.capacity()
    }

    /// # Safety
    ///
    /// No other thread may use the tables until it returns.
    unsafe fn grow_tables(&self) {
        // Every worker waits meanwhile, so the rehashing goes on as many threads.
        while self.seen.len() * 2 > self.seen.capacity() {
            // SAFETY: the caller guarantees no one else uses the tables.
            unsafe { self.seen.grow(self.workers) };
        }
        while self.store.len() * 2 > self.store.capacity() {
            let log2 = self.store.capacity().trailing_zeros() + 1;
            // SAFETY: as above.
            unsafe { self.store.grow(log2, self.workers) };
        }
    }

    /// The grow lock. A panic while it is held can't leave it poisoned for good: the grows
    /// catch their own panics, and what the lock guards stays consistent between steps.
    fn grow_state(&self) -> MutexGuard<'_, GrowState> {
        self.grow.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Grows the tables while every other worker in the task waits in `park`, and wakes them.
    /// If growing fails, as when memory runs out, records why, so each of them stops with it,
    /// and returns the panic.
    ///
    /// # Safety
    ///
    /// As [`Shared::grow_tables`]: every other worker in the task waits in `park`, and the
    /// rest are done.
    unsafe fn grow_parked(&self, state: &mut GrowState) -> Result<(), Box<dyn Any + Send>> {
        let grown = std::panic::catch_unwind(AssertUnwindSafe(|| {
            #[cfg(test)]
            if self.grow.fail {
                panic!("out of memory for a bigger table (injected)");
            }
            // SAFETY: the caller's.
            unsafe { self.grow_tables() }
        }));
        match &grown {
            Ok(()) => self.grow.requested.store(false, Ordering::Release),
            Err(panic) => state.failed = Some(panic_why(&**panic)),
        }
        state.parked = 0;
        state.generation += 1;
        self.grow.cv.notify_all();
        grown
    }

    /// Waits for every worker in the level to stop, and grows the tables. Panics, for
    /// `perform` to report, if growing them failed.
    fn park(&self) {
        let mut state = self.grow_state();
        if let Some(why) = state.failed.clone() {
            drop(state);
            panic!("{why}");
        }
        if !self.grow.requested.load(Ordering::Acquire) {
            return;
        }
        state.parked += 1;
        if state.parked == state.active {
            // SAFETY: every other worker in the level waits here, and the rest are done.
            if let Err(panic) = unsafe { self.grow_parked(&mut state) } {
                drop(state);
                std::panic::resume_unwind(panic);
            }
        } else {
            let generation = state.generation;
            while state.generation == generation {
                state = self.grow.cv.wait(state).unwrap_or_else(PoisonError::into_inner);
            }
            if let Some(why) = state.failed.clone() {
                drop(state);
                panic!("{why}");
            }
        }
    }

    /// Has every worker do `task`, and waits until they have: each on its thread, or the one
    /// worker `crew` on this one.
    fn run_task<'c>(&'c self, task: Task, crew: Option<&mut Worker<'c, 's>>) {
        *self.task.lock().expect("the task") = task.clone();
        *self.grow_state() = GrowState::new(self.workers);
        match crew {
            None => {
                self.start.wait();
                self.end.wait();
            }
            Some(worker) => {
                let found = worker.perform(self, &task);
                self.found.lock().expect("found").push(found);
                self.leave();
            }
        }
    }

    /// A worker is done with the level. If the others wait to grow the tables, it grows them.
    /// It never panics: it runs outside `perform`, and a worker that died here would leave
    /// the others waiting at the end of the task. A failed grow is reported by the workers
    /// it wakes, which there is at least one of.
    fn leave(&self) {
        let mut state = self.grow_state();
        state.active -= 1;
        if self.grow.requested.load(Ordering::Acquire)
            && state.failed.is_none()
            && state.active > 0
            && state.parked == state.active
        {
            // SAFETY: every worker still in the level waits in `park`.
            let _ = unsafe { self.grow_parked(&mut state) };
        }
    }
}

/// The first of the checks that fails, in `cur` or on the step to `next`. A check of one
/// state that reads none of the fields in `changed` is skipped: those of a successor, when
/// the state it came from holds every check, as a state the search explores does.
#[inline]
/// Whether the step from `cur` to `succ` is in the model: `succ` holds the state constraints
/// and the step the step constraints. Only coverage asks this of every step; the search asks
/// it of the successors it stores.
fn constrained_in<'s>(
    vm: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    compiled: &Compiled,
    cur: &[Word],
    succ: &[Word],
) -> Result<bool, Error> {
    Ok(failing(vm, heap, &compiled.constraints, succ, None, Fields::ALL)?.is_none()
        && failing(vm, heap, &compiled.step_constraints, cur, Some(succ), Fields::ALL)?.is_none())
}

pub(crate) fn failing<'s>(
    vm: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    checks: &[Predicate],
    cur: &[Word],
    next: Option<&[Word]>,
    changed: Fields,
) -> Result<Option<String>, Error> {
    // Most models leave most kinds of checks out, and this runs several times a successor.
    if checks.is_empty() {
        return Ok(None);
    }
    failing_among(vm, heap, checks, cur, next, changed)
}

fn failing_among<'s>(
    vm: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    checks: &[Predicate],
    cur: &[Word],
    next: Option<&[Word]>,
    changed: Fields,
) -> Result<Option<String>, Error> {
    for check in checks.iter().filter(|check| changed == Fields::ALL || check.reads.meets(changed))
    {
        let held = vm.holds(heap, &check.entry, cur, next).map_err(|e| e.context(&check.name))?;
        if !held {
            return Ok(Some(check.name.clone()));
        }
    }
    Ok(None)
}

/// Each refinement's spec steps without error from the image of `state`: checked once per
/// image a machine meets, since the check reads the image alone.
fn spec_images<'s>(
    vm: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    images: &[ImageCheck],
    state: &[Word],
) -> Result<(), Error> {
    for (i, image) in images.iter().enumerate() {
        let value = vm
            .value_with(heap, &image.map, &[], state, None)
            .map_err(|e| e.context(&image.name))?;
        let key = (i as u32, value);
        if !vm.images.contains(&key) {
            vm.value_with(heap, &image.check, &[value], state, None)
                .map_err(|e| e.context(&image.name))?;
            vm.images.insert(key);
        }
    }
    Ok(())
}

/// A check a state fails.
#[derive(Debug)]
enum Violation {
    /// Its types or an invariant.
    Invariant(String),
    /// A part of a temporal property about the first state, failed by an initial state.
    Initial(String),
}

impl Violation {
    fn outcome(&self, trace: Vec<State>) -> Outcome {
        match self {
            Violation::Invariant(name) => Outcome::InvariantViolated { name: name.clone(), trace },
            Violation::Initial(name) => {
                Outcome::TemporalViolated { name: name.clone(), trace, ending: Ending::Prefix }
            }
        }
    }
}

/// The first check `state` fails: its types (RFD0001), then the invariants, then, for an
/// initial state, the parts of temporal properties about the first state, as TLC orders them.
/// Its `parent`, if it has one, is a state the search explores, within its types; a state
/// without one is initial. `changed` holds at least the fields the step from `parent` changed.
fn violated<'s>(
    vm: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    compiled: &Compiled,
    state: &[Word],
    parent: Option<&[Word]>,
    changed: Fields,
) -> Result<Option<Violation>, Error> {
    if let Some(name) = compiled.types.failing(heap.store, state, parent) {
        return Ok(Some(Violation::Invariant(name.to_owned())));
    }
    if let Some(name) = failing(vm, heap, &compiled.invariants, state, None, changed)? {
        return Ok(Some(Violation::Invariant(name)));
    }
    spec_images(vm, heap, &compiled.images, state)?;
    if parent.is_none()
        && let Some(name) = failing(vm, heap, &compiled.initial, state, None, Fields::ALL)?
    {
        return Ok(Some(Violation::Initial(name)));
    }
    Ok(None)
}

/// The fields of `state` that checks of one state must look at again: those the step from
/// its `parent`, a state the search explores, changed, and all of them in an initial state.
/// Nothing is worked out when there are no such checks.
fn changes(compiled: &Compiled, state: &[Word], parent: Option<&[Word]>) -> Fields {
    let checks = compiled.constraints.len() + compiled.invariants.len();
    match parent {
        Some(parent) if checks > 0 => compiled.code.layout.changed(parent, state),
        _ => Fields::ALL,
    }
}

/// The problem of a state outside its types whose map fields in `overflow` hold a key outside
/// their slots, and which the constraints let in or not.
fn overflowing(
    shared: &Shared,
    heap: &Heap,
    state: &[Word],
    overflow: &[Option<Word>],
    in_model: bool,
) -> Problem {
    let (compiled, store) = (shared.compiled, heap.store);
    let name = compiled.types.overflowing(store, state, overflow);
    let name = name.expect("an overflowing field has a range in its key type").to_owned();
    let layout = &compiled.code.layout;
    let fields = decode_overflowing(shared.program, layout, store, state, overflow);
    if in_model {
        Problem::Overflow(name, fields)
    } else {
        Problem::Invariant(Violation::Invariant(name), fields)
    }
}

/// Compiles `program` and checks it on `options.workers` cores, with the safety parts of its
/// temporal properties.
pub(crate) fn check(program: &Program, options: &Options, backend: Backend) -> Report {
    checked(program, options, backend, Mode::Check, None).0
}

/// Where a run with arms ([`check_arms`], [`walk_arms`]) leaves them: each arm of the
/// model's decisions, and whether a state the run expanded took it.
pub(crate) type Arms = Mutex<Vec<(crate::report::Arm, bool)>>;

/// [`check`], recording which arms of the model's decisions some reachable state's
/// successors took (`spock check --arms`).
pub(crate) fn check_arms(
    program: &Program,
    options: &Options,
    backend: Backend,
) -> (Report, Vec<(crate::report::Arm, bool)>) {
    let arms = Arms::default();
    let report = checked(program, options, backend, Mode::Check, Some(&arms)).0;
    (report, arms.into_inner().expect("the arms"))
}

/// [`walk`], recording which arms the walk took. Each state of the walk has every successor
/// computed, so an arm counts when the step to any of them took it, not only the step the
/// walk chose (per-step attribution is not built: report M4).
pub(crate) fn walk_arms(
    program: &Program,
    options: &Options,
    backend: Backend,
    walk: &crate::walk::Walk,
) -> (Report, Vec<(crate::report::Arm, bool)>) {
    let arms = Arms::default();
    let report = checked(program, options, backend, Mode::Walk(walk), Some(&arms)).0;
    (report, arms.into_inner().expect("the arms"))
}

/// What a run of the engine does after the initial states.
#[derive(Clone, Copy)]
enum Mode<'r> {
    /// Explore every reachable state.
    Check,
    /// [`Mode::Check`], then a shortest behavior to a step of each action.
    Cover,
    /// Explore nothing: walk from an initial state at random ([`crate::walk`]).
    Walk(&'r crate::walk::Walk),
    /// Explore nothing: take many walks, one after another ([`crate::walks`]).
    Walks(&'r crate::walk::Walks<'r>),
    /// Replay the inputs, then search the levels until each state the replay went through
    /// is found ([`crate::walk::Reach`]).
    Reach(&'r crate::walk::Reach<'r>),
    /// Explore nothing: replay a case's inputs from the initial states, checking whether the
    /// model takes each one as the case expects ([`crate::walk::Replay`]).
    Replay(&'r crate::walk::Replay<'r>),
    /// [`Mode::Check`], then a certificate for one of the model's refinements (F0014),
    /// left in the request.
    Certify(&'r crate::cert::Request),
}

/// [`crate::certify`]: the check, and if it passes, the certificate in `request.found`.
pub(crate) fn certify(
    program: &Program,
    options: &Options,
    backend: Backend,
    request: &crate::cert::Request,
) -> Report {
    checked(program, options, backend, Mode::Certify(request), None).0
}

/// Whether the model takes each of `replay`'s inputs as the case expects.
pub(crate) fn replay(
    program: &Program,
    options: &Options,
    backend: Backend,
    replay: &crate::walk::Replay<'_>,
) -> Report {
    checked(program, options, backend, Mode::Replay(replay), None).0
}

/// The shortest behaviors to the states a replay of `reach`'s inputs goes through.
pub(crate) fn reach(
    program: &Program,
    options: &Options,
    backend: Backend,
    reach: &crate::walk::Reach<'_>,
) -> Report {
    checked(program, options, backend, Mode::Reach(reach), None).0
}

/// A random walk through `program`'s model ([`crate::walk`]): the report of its initial
/// states; the walk, or why there is none, is left in `walk.found`.
pub(crate) fn walk(
    program: &Program,
    options: &Options,
    backend: Backend,
    walk: &crate::walk::Walk,
) -> Report {
    checked(program, options, backend, Mode::Walk(walk), None).0
}

/// Many walks through `program`'s model ([`crate::walks`]).
pub(crate) fn walks(
    program: &Program,
    options: &Options,
    backend: Backend,
    walks: &crate::walk::Walks<'_>,
) -> Report {
    checked(program, options, backend, Mode::Walks(walks), None).0
}

/// [`check`], then the coverage of `next`'s actions when nothing was violated
/// ([`crate::cover_actions`]).
pub(crate) fn cover_actions(
    program: &Program,
    options: &Options,
    backend: Backend,
) -> (Report, Option<Coverage>) {
    checked(program, options, backend, Mode::Cover, None)
}

fn checked(
    program: &Program,
    options: &Options,
    backend: Backend,
    mode: Mode<'_>,
    arms: Option<&Arms>,
) -> (Report, Option<Coverage>) {
    // Flattening opaque trait fields renames the state's fields, which a walk's, a replay's
    // or a certificate's caller reads, so only a check and a cover's search get it. The
    // reductions answer safety and deadlock only: a plain check. `SPOCK_SROA=0` turns the
    // flattening off and `SPOCK_SROA=handlers` flattens effect handlers in every check and
    // cover, so a test can show it changes no answer.
    let sroa = std::env::var("SPOCK_SROA").ok();
    let flattens = matches!(mode, Mode::Check | Mode::Cover) && sroa.as_deref() != Some("0");
    let reduces = matches!(mode, Mode::Check) && arms.is_none();
    let options = &Options { coi: options.coi && reduces, por: options.por && reduces, ..*options };
    let (flat, coi) = match flattens {
        true => flattened(program, options, sroa.as_deref() == Some("handlers")),
        false => (None, None),
    };
    let active = flat.as_ref().map_or(program, |f| &f.program);
    let search_prog = coi.as_ref().map_or(active, |c| &c.program);
    let (mut report, mut coverage) = checked_inner(search_prog, options, backend, mode, arms);
    if let Some(c) = &coi {
        replay_coi_trace(active, &c.live_fields, &mut report, backend);
    }
    if let Some(f) = &flat {
        unflatten_report(&mut report, &f.unflatten);
        if let Some(cov) = &mut coverage {
            for (_, trace) in &mut cov.witnesses {
                for state in trace {
                    state.fields = f.unflatten.unflatten_fields(&state.fields);
                }
            }
        }
    }
    (report, coverage)
}

/// `program` with its opaque trait fields flattened (`spock_ir::sroa`), and its dead fields
/// projected out when `options` asks for COI. With a reduction asked for, an effect handler's
/// field is flattened too, if that lets COI project a field or POR find an ample set: the
/// engine already lays a handler out as its fields, so flattening it pays only through them
/// (`spock_ir::sroa::flatten_with_handlers`). `handlers` flattens them in any case.
fn flattened(
    program: &Program,
    options: &Options,
    handlers: bool,
) -> (Option<spock_ir::sroa::FlattenedProgram>, Option<spock_ir::coi::CoiProgram>) {
    let coi = |p: &Program| options.coi.then(|| spock_ir::coi::project_dead_fields(p)).flatten();
    if (handlers || options.coi || options.por)
        && let Some(flat) = spock_ir::sroa::flatten_with_handlers(program)
    {
        let projected = coi(&flat.program);
        if handlers
            || !flat.handlers
            || projected.is_some()
            || (options.por && !crate::por::plan(&flat.program).is_empty())
        {
            return (Some(flat), projected);
        }
    }
    let flat = spock_ir::sroa::flatten_opaque_fields(program);
    let projected = coi(flat.as_ref().map_or(program, |f| &f.program));
    (flat, projected)
}

/// Replays a counterexample trace found on a COI-projected program back onto `original` so that
/// every state in the reported trace has genuine concrete values for all fields (including dead
/// subfields eliminated during search).
fn replay_coi_trace(
    original: &Program,
    live_fields: &[usize],
    report: &mut Report,
    backend: Backend,
) {
    let trace = match &mut report.outcome {
        Outcome::Ok | Outcome::AssumptionViolated { .. } => return,
        Outcome::InvariantViolated { trace, .. }
        | Outcome::PropertyViolated { trace, .. }
        | Outcome::TemporalViolated { trace, .. }
        | Outcome::Deadlock { trace }
        | Outcome::Error { trace, .. } => trace,
    };
    if trace.is_empty() {
        return;
    }
    if let Some(replayed) = replay_projected_trace(original, live_fields, trace, backend) {
        *trace = replayed;
    }
}

fn replay_projected_trace(
    original: &Program,
    live_fields: &[usize],
    projected: &[State],
    backend: Backend,
) -> Option<Vec<State>> {
    threads::on_big_stack(|| {
        let store = Store::new(FIRST_LOG2, 2);
        let mut heap = Heap::new(store.writer(0));
        let compiled =
            compile(original, &[], &[], &mut heap, backend, CompileOptions::default()).ok()?;
        let mut vm = Vm::new(&compiled.code, compiled.vars);

        let matches = |heap: &Heap, words: &[Word], target: &State| -> Option<State> {
            let full =
                crate::report::decode_state(original, &compiled.code.layout, heap.store, words);
            if live_fields
                .iter()
                .zip(&target.fields)
                .all(|(&orig_idx, val)| full.fields.get(orig_idx) == Some(val))
            {
                Some(full)
            } else {
                None
            }
        };

        let mut cur_words: Option<Vec<Word>> = None;
        let mut cur_state: Option<State> = None;
        let _ = vm.run(&mut heap, &compiled.init, &[], &mut |heap, words, emit| {
            if emit.overflow.is_some() {
                return Ok(true);
            }
            if let Some(full) = matches(heap, words, &projected[0]) {
                cur_words = Some(words.to_vec());
                cur_state = Some(full);
                return Ok(false);
            }
            Ok(true)
        });
        let mut cur = cur_words?;
        let mut out = Vec::with_capacity(projected.len());
        out.push(cur_state?);

        for target in &projected[1..] {
            let mut next_words: Option<Vec<Word>> = None;
            let mut next_fields: Option<Vec<Value>> = None;
            let mut site: Option<u32> = None;
            let _ = vm.run(&mut heap, &compiled.next, &cur, &mut |heap, words, emit| {
                if emit.overflow.is_some() {
                    return Ok(true);
                }
                if let Some(full) = matches(heap, words, target) {
                    next_words = Some(words.to_vec());
                    next_fields = Some(full.fields);
                    site = Some(emit.site);
                    return Ok(false);
                }
                Ok(true)
            });
            let fields = next_fields?;
            let state = if let Some(site_idx) = site {
                let s = &compiled.code.sites[site_idx as usize];
                let action = &original.actions[s.action as usize];
                let skip = usize::from(action.locals.first().is_some_and(|l| l.name == "self"));
                let params = &action.locals[skip..action.params as usize];
                let layout = &compiled.code.layout;
                let parent =
                    Value::Struct(original.state, decode_fields(original, layout, &store, &cur));
                let args = s.args.iter().zip(params).map(|(arg, param)| match arg {
                    Arg::Reg(reg) => decode(original, &store, vm.regs[*reg as usize], param.ty),
                    Arg::Cur => parent.clone(),
                    Arg::Next => Value::Struct(original.state, fields.clone()),
                });
                State { action: Some(ActionId(s.action)), args: args.collect(), fields }
            } else {
                State { action: None, args: Vec::new(), fields }
            };
            cur = next_words?;
            out.push(state);
        }
        Some(out)
    })
    .ok()
    .flatten()
}

fn unflatten_report(report: &mut Report, plan: &spock_ir::sroa::UnflattenPlan) {
    let remap_trace = |trace: &mut [State]| {
        for state in trace {
            state.fields = plan.unflatten_fields(&state.fields);
        }
    };
    match &mut report.outcome {
        Outcome::Ok | Outcome::AssumptionViolated { .. } => {}
        Outcome::InvariantViolated { name, trace } => {
            *name = plan.remap_type_violation(name);
            remap_trace(trace);
        }
        Outcome::PropertyViolated { trace, .. }
        | Outcome::TemporalViolated { trace, .. }
        | Outcome::Deadlock { trace }
        | Outcome::Error { trace, .. } => {
            remap_trace(trace);
        }
    }
    for witness in &mut report.witnesses {
        remap_trace(&mut witness.trace);
    }
}

fn checked_inner(
    program: &Program,
    options: &Options,
    backend: Backend,
    mode: Mode<'_>,
    arms: Option<&Arms>,
) -> (Report, Option<Coverage>) {
    let started = Instant::now();
    // Lowering the properties recurses over the spec too, so it runs on the big stack.
    let joined = threads::on_big_stack(|| {
        let lowered = match program
            .probability_model()
            .map_err(|message| Error::new(message).at(program.model.span))
            .and_then(|_| {
                let cert = match mode {
                    Mode::Certify(request) => Some(request.refinement),
                    _ => None,
                };
                let probe = matches!(mode, Mode::Walks(batch) if batch.probe);
                properties::lower_for(program, cert, probe)
            }) {
            Ok(lowered) => lowered,
            Err(err) => {
                let report = Report {
                    distinct: 0,
                    generated: 0,
                    depth: 0,
                    elapsed: started.elapsed(),
                    outcome: temporal_error(err),
                    witnesses: Vec::new(),
                    unchecked: program.model.properties.iter().map(|p| p.name.clone()).collect(),
                    search: None,
                };
                return (report, None);
            }
        };
        let (mut report, reached_graph_checks, coverage) =
            run(&lowered, options, backend, mode, arms);
        if !reached_graph_checks {
            report.unchecked = lowered.unchecked_names();
        } else if lowered.past.plan.is_some() {
            report.unchecked = lowered
                .unchecked_names()
                .into_iter()
                .filter(|name| report.unchecked.contains(name))
                .collect();
        }
        (report, coverage)
    });
    joined.unwrap_or_else(|panic| {
        let report = Report {
            distinct: 0,
            generated: 0,
            depth: 0,
            elapsed: started.elapsed(),
            outcome: failed(&*panic),
            witnesses: Vec::new(),
            unchecked: Vec::new(),
            search: None,
        };
        (report, None)
    })
}

/// Result of [`crate::seed`]: evaluated constants and initial states, or a finished report
/// when assumptions, compilation, or initial states already decided the check.
pub enum Seed {
    Done(Report),
    Ready {
        consts: Vec<spock_ir::Value>,
        init_states: Vec<Vec<spock_ir::Value>>,
        init_generated: u64,
    },
}

/// A scalar engine word inspected directly without allocating a [`spock_ir::Value`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawScalar {
    Bool(bool),
    Int(i64),
    Atom(u32),
    Ctor(u32),
    Absent,
    Compound,
}

/// Read-only view over the engine's initial frontier states before decoding into
/// `Vec<Vec<spock_ir::Value>>`, allowing alternate backends (such as `spock_gpu`) to inspect
/// and bit-pack states directly without materializing per-state heap `BTreeMap`s.
pub struct RawSeed<'a> {
    program: &'a Program,
    layout: &'a crate::layout::Layout,
    store: &'a Store,
    seen: &'a SeenSet,
    vars: usize,
    init_ids: &'a [StateId],
    consts: &'a [Value],
    init_generated: u64,
    workers: usize,
}

pub enum RawSeedResult<'a> {
    Done(Report),
    Ready(RawSeed<'a>),
}

impl RawSeed<'_> {
    pub fn consts(&self) -> &[Value] {
        self.consts
    }

    pub fn len(&self) -> usize {
        self.init_ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.init_ids.is_empty()
    }

    pub fn init_generated(&self) -> u64 {
        self.init_generated
    }

    pub fn workers(&self) -> usize {
        self.workers
    }

    /// The slots of initial state `state_idx`, copied out: a packed seen set unpacks a state
    /// rather than lending its words.
    #[inline]
    fn state_slots(&self, state_idx: usize) -> Vec<Word> {
        if self.vars == 0 {
            return Vec::new();
        }
        // SAFETY: `self.init_ids[state_idx]` was inserted into `self.seen` during `initial()`.
        let got = unsafe { self.seen.state(self.init_ids[state_idx]) };
        as_words(&got)[..self.vars].to_vec()
    }

    #[inline]
    fn classify(&self, w: Word) -> RawScalar {
        if w == Word::ABSENT {
            return RawScalar::Absent;
        }
        match w.tag() {
            crate::word::Tag::Bool => RawScalar::Bool(w == Word::TRUE),
            crate::word::Tag::Int => RawScalar::Int(w.as_small().unwrap()),
            crate::word::Tag::Big => RawScalar::Int(self.store.words(w)[0].raw() as i64),
            crate::word::Tag::Atom => RawScalar::Atom(w.index()),
            crate::word::Tag::Ctor => RawScalar::Ctor(w.index()),
            crate::word::Tag::Data
            | crate::word::Tag::Tuple
            | crate::word::Tag::Set
            | crate::word::Tag::Seq
            | crate::word::Tag::Map
            | crate::word::Tag::BitVec
            | crate::word::Tag::Float
            | crate::word::Tag::Char
            | crate::word::Tag::String => RawScalar::Compound,
        }
    }

    /// Reads a non-slotted state field as a [`RawScalar`] (or `Compound` if it lives in the
    /// store or is a slotted map).
    #[inline]
    pub fn scalar_field(&self, state_idx: usize, field: usize) -> RawScalar {
        let at = self.layout.fields[field];
        if at.keys.is_some() || at.parts.is_some() {
            return RawScalar::Compound;
        }
        self.classify(self.state_slots(state_idx)[at.slot as usize])
    }

    /// Decodes the canonical key list of slotted map field `field`, or `None` if `field` is
    /// not stored with one slot per key.
    pub fn slotted_map_keys(&self, field: usize) -> Option<Vec<Value>> {
        let keys_id = self.layout.fields[field].keys?;
        let spock_ir::Type::Map(k_ty, _) = self.program.ty(self.program.state_fields()[field].ty)
        else {
            return None;
        };
        let ks = &self.layout.domains[keys_id as usize].keys;
        Some(
            ks.iter().map(|&w| crate::report::decode(self.program, self.store, w, *k_ty)).collect(),
        )
    }

    /// Reads entry `key_idx` of slotted map field `field` in `state_idx` as a [`RawScalar`].
    #[inline]
    pub fn slotted_map_entry(&self, state_idx: usize, field: usize, key_idx: usize) -> RawScalar {
        let at = self.layout.fields[field];
        self.classify(self.state_slots(state_idx)[at.slot as usize + key_idx])
    }

    /// Whether every initial state has all slots of slotted map field `field` populated
    /// (none equal to `Word::ABSENT`).
    pub fn slotted_map_all_present(&self, field: usize) -> bool {
        let Some(keys_id) = self.layout.fields[field].keys else {
            return false;
        };
        let start = self.layout.fields[field].slot as usize;
        let width = self.layout.domains[keys_id as usize].keys.len();
        let check_slice = |ids: &[StateId]| -> bool {
            for &id in ids {
                let got = unsafe { self.seen.state(id) };
                let words = as_words(&got);
                if words[start..start + width].contains(&Word::ABSENT) {
                    return false;
                }
            }
            true
        };
        if self.workers > 1 && self.init_ids.len() >= 4_096 {
            let chunk_len = self.init_ids.len().div_ceil(self.workers);
            std::thread::scope(|s| {
                let handles: Vec<_> = self
                    .init_ids
                    .chunks(chunk_len)
                    .map(|c| s.spawn(move || check_slice(c)))
                    .collect();
                handles.into_iter().all(|h| h.join().expect("total-map scan worker"))
            })
        } else {
            check_slice(self.init_ids)
        }
    }

    /// Whether every integer anywhere in every initial state lies in `lo..=hi` (and no
    /// bit-vector values appear), matching `spock_gpu`'s `val_fits_u3` predicate without
    /// decoding values.
    pub fn all_ints_in_range(&self, lo: i64, hi: i64) -> bool {
        fn word_ok(store: &Store, w: Word, lo: i64, hi: i64) -> bool {
            if w == Word::ABSENT {
                return true;
            }
            match w.tag() {
                crate::word::Tag::Bool | crate::word::Tag::Atom | crate::word::Tag::Ctor => true,
                crate::word::Tag::Int => (lo..=hi).contains(&w.as_small().unwrap()),
                crate::word::Tag::Big => (lo..=hi).contains(&(store.words(w)[0].raw() as i64)),
                crate::word::Tag::BitVec
                | crate::word::Tag::Float
                | crate::word::Tag::Char
                | crate::word::Tag::String => false,
                crate::word::Tag::Data => {
                    store.words(w)[1..].iter().all(|&x| word_ok(store, x, lo, hi))
                }
                crate::word::Tag::Tuple
                | crate::word::Tag::Set
                | crate::word::Tag::Seq
                | crate::word::Tag::Map => {
                    store.words(w).iter().all(|&x| word_ok(store, x, lo, hi))
                }
            }
        }
        let vars = self.vars;
        if vars == 0 {
            return true;
        }
        let check_slice = |ids: &[StateId]| -> bool {
            for &id in ids {
                let got = unsafe { self.seen.state(id) };
                let words = as_words(&got);
                if !words[..vars].iter().all(|&w| word_ok(self.store, w, lo, hi)) {
                    return false;
                }
            }
            true
        };
        if self.workers > 1 && self.init_ids.len() >= 4_096 {
            let chunk_len = self.init_ids.len().div_ceil(self.workers);
            std::thread::scope(|s| {
                let handles: Vec<_> = self
                    .init_ids
                    .chunks(chunk_len)
                    .map(|c| s.spawn(move || check_slice(c)))
                    .collect();
                handles.into_iter().all(|h| h.join().expect("u3 scan worker"))
            })
        } else {
            check_slice(self.init_ids)
        }
    }

    /// Decodes a single field `field` of initial state `state_idx` into a [`spock_ir::Value`].
    pub fn decode_state_field(&self, state_idx: usize, field: usize) -> Value {
        let slots = self.state_slots(state_idx);
        let f = &self.program.state_fields()[field];
        let at = self.layout.fields[field];
        if at.parts.is_some() {
            // A struct laid out as its fields: its parts' slots follow the state's fields.
            return decode_fields(self.program, self.layout, self.store, &slots).swap_remove(field);
        }
        let (Some(keys), spock_ir::Type::Map(k, v)) = (at.keys, self.program.ty(f.ty)) else {
            return crate::report::decode(self.program, self.store, slots[at.slot as usize], f.ty);
        };
        let keys = &self.layout.domains[keys as usize].keys;
        let held =
            keys.iter().zip(self.layout.slots(field, &slots)).filter(|(_, w)| **w != Word::ABSENT);
        Value::Map(
            held.map(|(key, w)| {
                (
                    crate::report::decode(self.program, self.store, *key, *k),
                    crate::report::decode(self.program, self.store, *w, *v),
                )
            })
            .collect(),
        )
    }

    /// Decodes every initial state into `Vec<Vec<Value>>`.
    pub fn decode_all(&self) -> Vec<Vec<Value>> {
        let decode_slice = |ids: &[StateId]| -> Vec<Vec<Value>> {
            let mut out = Vec::with_capacity(ids.len());
            for &id in ids {
                let got = unsafe { self.seen.state(id) };
                let words = as_words(&got);
                let slots = if self.vars == 0 { &[][..] } else { &words[..self.vars] };
                out.push(decode_fields(self.program, self.layout, self.store, slots));
            }
            out
        };
        if self.workers > 1 && self.init_ids.len() >= 4_096 {
            let chunk_len = self.init_ids.len().div_ceil(self.workers);
            let parts: Vec<Vec<Vec<Value>>> = std::thread::scope(|ds| {
                let handles: Vec<_> = self
                    .init_ids
                    .chunks(chunk_len)
                    .map(|chunk| ds.spawn(|| decode_slice(chunk)))
                    .collect();
                handles.into_iter().map(|h| h.join().expect("init decode worker")).collect()
            });
            let mut all = Vec::with_capacity(self.init_ids.len());
            for part in parts {
                all.extend(part);
            }
            all
        } else {
            decode_slice(self.init_ids)
        }
    }
}

/// [`crate::seed`], on a big stack like [`check`]: compiling recurses once per level of the
/// spec, and a spec of 10,000 nested steps overflowed the caller's stack, `spock check
/// --gpu`'s main thread (P1-AB).
pub(crate) fn seed(program: &Program, options: &Options, backend: Backend) -> Seed {
    seed_with(program, options, backend, |res| match res {
        RawSeedResult::Done(report) => Seed::Done(report),
        RawSeedResult::Ready(raw) => Seed::Ready {
            consts: raw.consts().to_vec(),
            init_states: raw.decode_all(),
            init_generated: raw.init_generated(),
        },
    })
}

pub(crate) fn seed_with<R: Send>(
    program: &Program,
    options: &Options,
    backend: Backend,
    f: impl FnOnce(RawSeedResult<'_>) -> R + Send,
) -> R {
    let started = Instant::now();
    // Wrap `f` in Option so if `on_big_stack` itself fails to spawn/panics we still report
    // cleanly through a fallback only when `f` wasn't consumed.
    let mut f = Some(f);
    match threads::on_big_stack(|| seed_here(program, options, backend, f.take().unwrap())) {
        Ok(res) => res,
        Err(panic) => {
            let report = Report {
                distinct: 0,
                generated: 0,
                depth: 0,
                elapsed: started.elapsed(),
                outcome: failed(&*panic),
                witnesses: Vec::new(),
                unchecked: Vec::new(),
                search: None,
            };
            match f {
                Some(f) => f(RawSeedResult::Done(report)),
                None => std::panic::resume_unwind(panic),
            }
        }
    }
}

fn seed_here<R: Send>(
    program: &Program,
    options: &Options,
    backend: Backend,
    f: impl FnOnce(RawSeedResult<'_>) -> R + Send,
) -> R {
    let started = Instant::now();
    let rejected = |err| Report {
        distinct: 0,
        generated: 0,
        depth: 0,
        elapsed: started.elapsed(),
        outcome: temporal_error(err),
        witnesses: Vec::new(),
        unchecked: program.model.properties.iter().map(|p| p.name.clone()).collect(),
        search: None,
    };
    match program.probability_model() {
        Ok(false) => {}
        Ok(true) => {
            return f(RawSeedResult::Done(rejected(
                Error::new("random models require the CPU reachable-graph check")
                    .at(program.model.span),
            )));
        }
        Err(message) => {
            return f(RawSeedResult::Done(rejected(Error::new(message).at(program.model.span))));
        }
    }
    let lowered = match properties::lower(program) {
        Ok(lowered) => lowered,
        Err(err) => return f(RawSeedResult::Done(rejected(err))),
    };
    if !lowered.branch.formulas.is_empty() {
        return f(RawSeedResult::Done(rejected(
            Error::new("branching properties require the CPU reachable-graph check")
                .at(program.model.span),
        )));
    }
    if lowered.past.plan.is_some() {
        return f(RawSeedResult::Done(rejected(
            Error::new("past properties require the CPU reachable-graph check")
                .at(program.model.span),
        )));
    }
    let (program, initial) = (&*lowered.program, &lowered.initial[..]);
    let unchecked = &lowered.unchecked_names();
    let workers = threads::workers(options.workers);
    let store = Store::new(FIRST_LOG2, workers + 1);
    let mut heap = Heap::new(store.writer(0));
    let report = |distinct: usize, generated: u64, depth: u32, outcome: Outcome| Report {
        distinct: distinct as u64,
        generated,
        depth,
        outcome,
        elapsed: started.elapsed(),
        witnesses: Vec::new(),
        unchecked: unchecked.clone(),
        search: None,
    };
    let compiled =
        match compile(program, initial, &[], &mut heap, backend, CompileOptions::default()) {
            Ok(compiled) => compiled,
            Err(err) => {
                let outcome = Outcome::Error {
                    message: err.message,
                    span: err.span,
                    trace: Vec::new(),
                    kind: err.kind,
                };
                return f(RawSeedResult::Done(report(0, 0, 0, outcome)));
            }
        };
    if let Some(outcome) = assumptions(&compiled, &mut heap) {
        return f(RawSeedResult::Done(report(0, 0, 0, outcome)));
    }
    let consts: Vec<spock_ir::Value> = compiled
        .consts
        .iter()
        .zip(&program.consts)
        .map(|(w, c)| decode(program, &store, *w, c.ty))
        .collect();

    let vars = compiled.vars;
    let seen = seen_set(program, &compiled, &store, workers, options.expected_distinct);
    let shared = Shared {
        workers,
        program,
        compiled: &compiled,
        seen: &seen,
        store: &store,
        start: Barrier::new(threads::parties(workers)),
        end: Barrier::new(threads::parties(workers)),
        task: Mutex::new(Task::Init),
        init: InitUnits { next: AtomicU64::new(0), cut: AtomicU64::new(u64::MAX) },
        found: Mutex::new(Vec::new()),
        grow: Grow::new(),
        launch: Launch::default(),
        done: AtomicBool::new(false),
        record: false,
        firsts: None,
    };
    std::thread::scope(|s| {
        let crew = match crew(s, &shared) {
            Ok(crew) => crew,
            Err(message) => return f(RawSeedResult::Done(report(0, 0, 0, internal(message)))),
        };
        let mut search = Search {
            shared: &shared,
            heap,
            walk: Vm::new(&compiled.code, vars),
            crew,
            frontiers: Vec::new(),
            steps: Vec::new(),
            distinct: 0,
            generated: 0,
            started,
            last_progress: started,
            options,
            budget_spent: false,
            targets: None,
        };
        let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
            if let Some((outcome, depth)) = search.initial() {
                return Some(report(search.distinct, search.generated, depth, outcome));
            }
            let init_ids = search.frontiers.first().map(|f| f.as_ref()).unwrap_or(&[]);
            if init_ids.is_empty() {
                return Some(report(0, search.generated, 0, Outcome::Ok));
            }
            None
        }));
        shared.done.store(true, Ordering::Release);
        shared.start.wait();
        match res {
            Ok(None) => {
                let init_ids = search.frontiers.first().map(|f| f.as_ref()).unwrap_or(&[]);
                let raw = RawSeed {
                    program,
                    layout: &compiled.code.layout,
                    store: &store,
                    seen: &seen,
                    vars,
                    init_ids,
                    consts: &consts,
                    init_generated: search.generated,
                    workers,
                };
                f(RawSeedResult::Ready(raw))
            }
            Ok(Some(done)) => f(RawSeedResult::Done(done)),
            Err(panic) => f(RawSeedResult::Done(report(
                search.distinct,
                search.generated,
                0,
                failed(&*panic),
            ))),
        }
    })
}

/// The seen set of a search without a symmetry, by `workers` workers: one that packs its
/// states when the state's types let it pack them into fewer words (`crate::pack`), unless
/// `SPOCK_PACK=0`. It starts with room for `expected` states, when given.
fn seen_set(
    program: &Program,
    compiled: &Compiled,
    store: &Store,
    workers: usize,
    expected: Option<u64>,
) -> SeenSet {
    let width = 2 * compiled.vars.max(1);
    let codec = crate::seen::packing_allowed()
        .then(|| Codec::new(program, &compiled.code.layout, store, &compiled.consts, workers + 1))
        .flatten();
    let log2 = first_seen_log2(expected);
    match codec {
        Some(codec) => PackedSeen::new(width, codec, log2, workers + 1).into(),
        None => PlainSeen::new(width, log2, workers + 1).into(),
    }
}

/// The most slots a hint starts a seen set with: 2^30, 8 GiB of slots, room for 2^29 states.
/// A bigger search grows past it as it would without the hint.
const MAX_HINTED_LOG2: u32 = 30;

/// The log2 of the slots a seen set starts with, for about `expected` states: the fewest at
/// which they fill at most half of it, so it need not grow (`Shared::needs_growth`),
/// and never fewer than `FIRST_LOG2`.
fn first_seen_log2(expected: Option<u64>) -> u32 {
    let Some(expected) = expected else { return FIRST_LOG2 };
    let wanted = expected.saturating_mul(2).checked_next_power_of_two().unwrap_or(1 << 63);
    wanted.trailing_zeros().clamp(FIRST_LOG2, MAX_HINTED_LOG2.max(FIRST_LOG2))
}

/// The report of a bug in the engine: a panic, caught so a check ends instead of hanging.
fn failed(panic: &(dyn std::any::Any + Send)) -> Outcome {
    internal(panic_message(panic))
}

/// A bug in the engine, or a resource it ran out of, reported with `message`.
fn internal(message: String) -> Outcome {
    Outcome::Error { message, span: None, trace: Vec::new(), kind: ErrorKind::Internal }
}

/// What to report of a panic in the engine.
pub(crate) fn panic_message(panic: &(dyn std::any::Any + Send)) -> String {
    format!("{ENGINE_FAILED}: {}", panic_why(panic))
}

/// A panic's message.
fn panic_why(panic: &(dyn std::any::Any + Send)) -> String {
    panic
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| panic.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic".to_string())
}

fn temporal_error(err: Error) -> Outcome {
    Outcome::Error { message: err.message, span: err.span, trace: Vec::new(), kind: err.kind }
}

/// The report, whether the post-search properties were reached, and, if `cover` and nothing
/// was violated, the coverage of `next`'s actions.
fn run(
    lowered: &Lowered<'_>,
    options: &Options,
    backend: Backend,
    mode: Mode<'_>,
    arms: Option<&Arms>,
) -> (Report, bool, Option<Coverage>) {
    let (program, initial, live, branch, past) =
        (&*lowered.program, &lowered.initial, &lowered.live, &lowered.branch, &lowered.past);
    let started = Instant::now();
    let workers = threads::workers(options.workers);
    let store = Store::new(FIRST_LOG2, workers + 1);
    let mut heap = Heap::new(store.writer(0));
    let report = |distinct: usize, generated: u64, depth: u32, outcome: Outcome| Report {
        distinct: distinct as u64,
        generated,
        depth,
        outcome,
        elapsed: started.elapsed(),
        witnesses: Vec::new(),
        unchecked: Vec::new(),
        search: None,
    };
    // A walk decides none of the properties that need the whole graph: it lists them
    // unchecked, so it refuses none of them either.
    let graphs = !matches!(mode, Mode::Walk(_) | Mode::Walks(_));
    if graphs
        && past.plan.is_some()
        && let Err(err) = past::product::check_model(&program.model)
    {
        return (report(0, 0, 0, temporal_error(err)), false, None);
    }
    let probability = &lowered.probability;
    let mut fns = live.fns.clone();
    fns.extend(probability.iter().map(|&(_, _, f)| (f, 1, 0)));
    fns.extend(branch.predicates.iter().chain(&past.predicates).map(|&(f, _)| (f, 1, 0)));
    // A cover's walks gate its goals: a walk skips a goal it has already seen. `SPOCK_GATES=0`
    // turns that off, so a test can show it changes no answer.
    let gates = match mode {
        Mode::Walks(batch) if !std::env::var_os("SPOCK_GATES").is_some_and(|v| v == "0") => {
            batch.walks.first().and_then(|w| w.pick_below)
        }
        _ => None,
    };
    // POR preserves unbounded safety & deadlock reachability (TypedTLA/POR.lean),
    // not bounded exploration budgets because delaying an independent action can lengthen paths.
    let mut compiled = match compile(
        program,
        initial,
        &fns,
        &mut heap,
        backend,
        CompileOptions {
            arms: arms.is_some(),
            gates,
            ops: false,
            por: options.por && options.max_distinct.is_none(),
        },
    ) {
        Ok(compiled) => compiled,
        Err(err) => {
            let outcome = Outcome::Error {
                message: err.message,
                span: err.span,
                trace: Vec::new(),
                kind: err.kind,
            };
            return (report(0, 0, 0, outcome), false, None);
        }
    };
    // BFS C3-BFS proviso requires deterministic single-worker SeenSet lookups.
    let workers = if compiled.por_candidates.is_empty() { workers } else { 1 };
    if let Some(outcome) = assumptions(&compiled, &mut heap) {
        return (report(0, 0, 0, outcome), false, None);
    }
    // The symmetry checks that no renaming changes a constant, which TLC doesn't. It comes
    // after the assumptions, so a model whose constants break both is reported as TLC
    // reports it, by the false assumption. So does the refusal below: the assumptions are
    // checked in full either way.
    compiled.symmetry =
        match Symmetry::new(program, &compiled.code.layout, &mut heap, &compiled.consts) {
            Ok(symmetry) => symmetry,
            Err(err) => {
                let outcome = Outcome::Error {
                    message: err.message,
                    span: err.span,
                    trace: Vec::new(),
                    kind: err.kind,
                };
                return (report(0, 0, 0, outcome), false, None);
            }
        };
    let renames = compiled.symmetry.is_some();
    if graphs
        && !live.properties.is_empty()
        && Needs::Liveness.refused_by(&program.model, renames).is_some()
    {
        let message = "the engine doesn't check liveness under symmetry yet: checking it on the \
                       classes of states can miss violations under fairness (RFD0007)";
        let outcome = Outcome::Error {
            message: message.into(),
            span: Some(program.model.span),
            trace: Vec::new(),
            kind: ErrorKind::Internal,
        };
        return (report(0, 0, 0, outcome), false, None);
    }
    if graphs
        && !branch.formulas.is_empty()
        && let Some(setting) = Needs::Branching.refused_by(&program.model, renames)
    {
        let why = match setting {
            Setting::Symmetry => "symmetry",
            Setting::Fairness => {
                "model fairness on ordinary path operators (use possibly_fair for fair reachability)"
            }
            Setting::Constraints => "state or step constraints",
            Setting::View => unreachable!("a view doesn't stop branching properties"),
        };
        let err = Error::new(format!("the engine doesn't check branching properties with {why}"))
            .at(program.model.span);
        return (report(0, 0, 0, temporal_error(err)), false, None);
    }
    let vars = compiled.vars;
    // Under a symmetry, an entry is the state and then its key, of the same width.
    let seen = match &compiled.symmetry {
        Some(_) => PlainSeen::keyed(4 * vars, 2 * vars, 20, workers + 1).into(),
        None => seen_set(program, &compiled, &store, workers, options.expected_distinct),
    };
    let shared = Shared {
        workers,
        program,
        compiled: &compiled,
        seen: &seen,
        store: &store,
        start: Barrier::new(threads::parties(workers)),
        end: Barrier::new(threads::parties(workers)),
        task: Mutex::new(Task::Init),
        init: InitUnits { next: AtomicU64::new(0), cut: AtomicU64::new(u64::MAX) },
        found: Mutex::new(Vec::new()),
        grow: Grow::new(),
        launch: Launch::default(),
        done: AtomicBool::new(false),
        record: !live.properties.is_empty()
            || !branch.formulas.is_empty()
            || past.plan.is_some()
            || lowered.cert.is_some(),
        firsts: matches!(mode, Mode::Cover).then(|| Firsts::new(program.actions.len())),
    };
    let ran = std::thread::scope(|s| {
        let crew = match crew(s, &shared) {
            Ok(crew) => crew,
            Err(message) => return (report(0, 0, 0, internal(message)), false, None),
        };
        let mut search = Search {
            shared: &shared,
            heap,
            walk: Vm::new(&compiled.code, vars),
            crew,
            frontiers: Vec::new(),
            steps: Vec::new(),
            distinct: 0,
            generated: 0,
            started,
            last_progress: started,
            options,
            budget_spent: false,
            targets: None,
        };
        // The workers wait at the start of a task whenever this thread runs, so if it panics
        // they are released, and the check reports the bug.
        let mut witnesses = Vec::new();
        let mut coverage = None;
        let levels = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let (mut outcome, depth) = match (search.initial(), mode) {
                (Some(stopped), _) => stopped,
                (None, Mode::Walk(walk)) => (walk_outcome(search.walked(walk, None)), 0),
                (None, Mode::Walks(batch)) => {
                    for (i, walk) in batch.walks.iter().enumerate() {
                        // What `checked` would report for this walk alone: a walk reaches
                        // no graph check, so its unchecked are the lowering's.
                        let outcome = walk_outcome(search.walked(walk, lowered.probe.as_ref()));
                        let mut alone = report(search.distinct, search.generated, 0, outcome);
                        alone.unchecked = lowered.unchecked_names();
                        alone.search = Some(search.stats());
                        let walked = std::mem::take(&mut *walk.found.lock().expect("the walk"));
                        (batch.each)(i, alone, walked);
                    }
                    (Outcome::Ok, 0)
                }
                (None, Mode::Reach(reach)) => match search.reached(reach) {
                    Ok(stopped) => stopped,
                    Err(message) => (
                        Outcome::Error {
                            message,
                            span: None,
                            trace: Vec::new(),
                            kind: ErrorKind::Internal,
                        },
                        0,
                    ),
                },
                (None, Mode::Replay(replay)) => match search.replayed(replay) {
                    Ok(()) => (Outcome::Ok, 1),
                    Err(message) => (
                        Outcome::Error {
                            message,
                            span: None,
                            trace: Vec::new(),
                            kind: ErrorKind::Internal,
                        },
                        0,
                    ),
                },
                (None, _) => search.levels(),
            };
            if let Mode::Reach(reach) = mode
                && search.budget_spent
            {
                // The budget may stop the search at the initial states, before the replay.
                reach.found.lock().expect("the reach").budget_spent = true;
            }
            if let Mode::Walk(_) | Mode::Walks(_) | Mode::Reach(_) | Mode::Replay(_) = mode {
                // A walk explores one behavior, so no graph check has a graph to check.
                return (outcome, depth, false, Vec::new());
            }
            let cover = matches!(mode, Mode::Cover);
            // Every level is still kept, so the coverage walks them again before the graph
            // checks; it is kept only if they pass too.
            // A search the budget stopped still covers what it reached; what it didn't is
            // reported as not reached within the budget, not as unreachable.
            if cover && (outcome == Outcome::Ok || search.budget_spent) {
                match search.cover() {
                    Ok(mut found) => {
                        found.complete = !search.budget_spent;
                        found.depth = depth as usize;
                        found.constrained = !shared.compiled.constraints.is_empty()
                            || !shared.compiled.step_constraints.is_empty();
                        let code = &shared.compiled.code;
                        let mut undefined: Vec<ActionId> = (code.tries.iter())
                            .zip(&code.caught)
                            .filter(|(_, c)| c.load(Ordering::Relaxed))
                            .filter_map(|(t, _)| t.owner)
                            .collect();
                        undefined.sort();
                        undefined.dedup();
                        found.undefined = undefined;
                        coverage = Some(found);
                    }
                    Err(message) => {
                        outcome = Outcome::Error {
                            message,
                            span: None,
                            trace: Vec::new(),
                            kind: ErrorKind::Internal,
                        }
                    }
                }
            }
            // No graph check gets a partial graph (e.g. a state-limit stop).
            if outcome == Outcome::Ok {
                if !probability.is_empty() {
                    let (outcome, unchecked) = search.probability(probability);
                    return (outcome, depth, true, unchecked);
                }
                if shared.record {
                    let cert = match mode {
                        Mode::Certify(request) => lowered.cert.as_ref().map(|plan| (plan, request)),
                        _ => None,
                    };
                    let (outcome, unchecked) = search.temporal(live, branch, past, cert, &mut witnesses);
                    return (outcome, depth, true, unchecked);
                }
            }
            (outcome, depth, false, Vec::new())
        }));
        shared.done.store(true, Ordering::Release);
        shared.start.wait();
        match levels {
            Ok((outcome, depth, live, unchecked)) => {
                let coverage = coverage.filter(|_| outcome == Outcome::Ok || search.budget_spent);
                let mut report = report(search.distinct, search.generated, depth, outcome);
                report.unchecked = unchecked;
                report.search = Some(search.stats());
                report.witnesses = witnesses;
                (report, live, coverage)
            }
            Err(panic) => {
                let mut report = report(search.distinct, search.generated, 0, failed(&*panic));
                report.search = Some(search.stats());
                (report, false, None)
            }
        }
    });
    if let Some(arms) = arms {
        *arms.lock().expect("the arms") = shared.compiled.code.arm_hits();
    }
    ran
}

/// A walk's outcome: it ran, or why it couldn't (an internal error, as a refusal is one).
fn walk_outcome(walked: Result<Option<Outcome>, String>) -> Outcome {
    match walked {
        Ok(None) => Outcome::Ok,
        Ok(Some(violated)) => violated,
        Err(message) => {
            Outcome::Error { message, span: None, trace: Vec::new(), kind: ErrorKind::Internal }
        }
    }
}

/// The first of the model's assumptions that is false or fails, in order. TLC checks them
/// before the initial states, and so does this, before the workers start.
fn assumptions<'s>(compiled: &Compiled, heap: &mut Heap<'s>) -> Option<Outcome> {
    let mut vm = Vm::new(&compiled.code, compiled.vars);
    for assumption in &compiled.assumptions {
        // An assumption reads no state, so it runs in none.
        match vm.holds(heap, &assumption.entry, &[], None) {
            Ok(true) => {}
            Ok(false) => {
                return Some(Outcome::AssumptionViolated { name: assumption.name.clone() });
            }
            Err(err) => {
                let message = format!("evaluating {}: {}", assumption.name, err.message);
                return Some(Outcome::Error {
                    message,
                    span: err.span,
                    trace: Vec::new(),
                    kind: err.kind,
                });
            }
        }
    }
    None
}

struct Search<'a, 'm> {
    shared: &'a Shared<'m>,
    /// For finding the action that took each step of a trace, by running `next` again.
    heap: Heap<'m>,
    walk: Vm<'m, 'm>,
    /// The one worker of a search with one, whose part of each task the coordinator does
    /// itself (see [`threads`]). `None` when the workers have threads of their own.
    crew: Option<Worker<'a, 'm>>,
    /// Every level's states, in TLC's order.
    frontiers: Vec<Arc<[StateId]>>,
    /// The in-model steps, when recorded for the temporal checks.
    steps: Vec<(StateId, StateId)>,
    distinct: usize,
    generated: u64,
    started: Instant,
    last_progress: Instant,
    options: &'a Options,
    /// Whether the search stopped at `options.max_distinct`.
    budget_spent: bool,
    /// The states a [`Mode::Reach`] searches for; the levels stop once each is found.
    targets: Option<Targets<'a>>,
}

/// The places a [`Mode::Reach`] searches for, and where each was found first.
struct Targets<'r> {
    reach: &'r crate::walk::Reach<'r>,
    /// For each place in the replay, the level and id of its state, once found.
    found: Vec<Option<(usize, StateId)>>,
    left: usize,
    /// Whether the inputs from place `i` on replay from a state, by the state and `i`.
    rest: std::collections::HashMap<(Vec<Word>, usize), bool>,
}

/// A successor: the action and arguments that made it, and its slots.
type Successor = (ActionId, Vec<Value>, Vec<Word>);

/// Where an input takes the model from a state.
/// A successor's names, each an action and its arguments, and its slots.
type Named = (Vec<(ActionId, Vec<Value>)>, Vec<Word>);

enum Took {
    /// Nowhere: the model takes no step for it.
    None,
    /// To one state.
    One(Vec<Word>),
    /// To more than one state.
    Many,
}

impl<'a> Search<'a, '_> {
    /// Finds the initial states on every worker, in the order one worker running `init`
    /// alone would find them. Returns the outcome if the check stops there.
    fn initial(&mut self) -> Option<(Outcome, u32)> {
        let shared = self.shared;
        shared.run_task(Task::Init, self.crew.as_mut());
        if shared.needs_growth() {
            // SAFETY: the workers wait at the start barrier.
            unsafe { shared.grow_tables() };
        }
        shared.grow.requested.store(false, Ordering::Release);
        let mut found = std::mem::take(&mut *shared.found.lock().expect("found"));
        self.keep(&mut found, None);
        let seen = shared.seen;
        let mut new: Vec<(u64, StateId)> =
            found.iter().flat_map(|f| f.new.iter().map(|id| (seen.mark(*id), *id))).collect();
        new.sort_unstable();
        let mut units: Vec<(u64, u64)> =
            found.iter().flat_map(|f| f.units.iter().copied()).collect();
        units.sort_unstable();
        if let Some(stopped) = self.initial_problem(&found, &new, &units) {
            return Some(stopped);
        }
        self.generated = units.iter().map(|(_, n)| n).sum();
        self.distinct = new.len();
        self.frontiers.push(new.into_iter().map(|(_, id)| id).collect());
        if let Some(max) = self.options.max_distinct
            && self.distinct as u64 > max
        {
            let message = format!("stopped after {} distinct states (limit {max})", self.distinct);
            self.budget_spent = true;
            let kind = ErrorKind::Budget;
            return Some((Outcome::Error { message, span: None, trace: Vec::new(), kind }, 1));
        }
        None
    }

    /// The first problem among the initial states, in the order one worker would meet them,
    /// with the counts truncated to it, and the depth.
    fn initial_problem(
        &mut self,
        found: &[Found],
        new: &[(u64, StateId)],
        units: &[(u64, u64)],
    ) -> Option<(Outcome, u32)> {
        let shared = self.shared;
        let seen = shared.seen;
        let violation = found
            .iter()
            .flat_map(|f| f.violations.iter())
            .map(|(id, result)| (seen.mark(*id), *id, result))
            .min_by_key(|(mark, ..)| *mark);
        let event = found.iter().filter_map(|f| f.event.as_ref()).min_by_key(|(pos, _)| *pos);
        if violation.is_none() && event.is_none() {
            return None;
        }
        // The states found before `pos`: in the units before its unit, then in its unit.
        let before = |pos: u64| -> u64 {
            let earlier = units.iter().take_while(|(unit, _)| *unit < pos >> 32);
            earlier.map(|(_, n)| n).sum::<u64>() + (pos & 0xffff_ffff)
        };
        let error = |err: &Error, trace| Outcome::Error {
            message: format!("computing the initial states: {}", err.message),
            span: err.span,
            kind: err.kind,
            trace,
        };
        if let Some((mark, id, result)) = violation
            && event.is_none_or(|(pos, _)| mark <= *pos)
        {
            self.distinct = new.partition_point(|(m, _)| *m <= mark);
            self.generated = before(mark) + 1;
            let trace = vec![self.values(id)];
            let outcome = match result {
                Ok(violation) => violation.outcome(trace),
                Err(err) => error(err, trace),
            };
            return Some((outcome, 1));
        }
        let (pos, problem) = event.expect("an event");
        let counted = matches!(problem, Problem::Overflow(..));
        self.distinct = new.partition_point(|(m, _)| *m < *pos) + usize::from(counted);
        self.generated = before(*pos)
            + u64::from(matches!(problem, Problem::Invariant(..) | Problem::Overflow(..)));
        let initial = |fields: &[Value]| {
            vec![State { action: None, args: Vec::new(), fields: fields.to_vec() }]
        };
        let outcome = match problem {
            Problem::Invariant(violation, fields) => violation.outcome(initial(fields)),
            Problem::Overflow(name, fields) => {
                Outcome::InvariantViolated { name: name.clone(), trace: initial(fields) }
            }
            Problem::Error(err) => error(err, Vec::new()),
            Problem::StepProperty(..) | Problem::Deadlock => unreachable!("init takes no steps"),
        };
        Some((outcome, u32::from(self.distinct > 0)))
    }

    /// The search's facts beyond its totals, as far as it got.
    fn stats(&self) -> crate::SearchStats {
        let mut total = 0u64;
        let mut distinct_by_depth: Vec<u64> = (self.frontiers.iter())
            .map(|frontier| {
                total += frontier.len() as u64;
                total
            })
            .collect();
        // A last level that found nothing new adds no depth.
        while distinct_by_depth.len() >= 2
            && distinct_by_depth[distinct_by_depth.len() - 1]
                == distinct_by_depth[distinct_by_depth.len() - 2]
        {
            distinct_by_depth.pop();
        }
        if distinct_by_depth == [0] {
            distinct_by_depth.clear();
        }
        crate::SearchStats { seen: self.shared.seen.mode(), distinct_by_depth }
    }

    fn levels(&mut self) -> (Outcome, u32) {
        const INLINE_FRONTIER_MAX: usize = 128;
        const INLINE_GEN_MAX: u64 = 4096;
        const INLINE_LEVEL_US_MAX: u128 = 200;
        let shared = self.shared;
        let mut depth = u32::from(!self.frontiers[0].is_empty());
        let mut prev_generated: u64 = 0;
        let mut prev_level_us: u128 = 0;
        // Coordinator-owned writer & scratch for small, low-fanout frontiers: avoids waking
        // worker barriers on deep narrow graphs while keeping narrow high-fanout levels parallel.
        let mut inline_writer = shared.seen.writer(shared.workers);
        let mut inline_checks = Vm::new(&shared.compiled.code, shared.compiled.vars);
        let mut inline_keys = Keys::default();
        loop {
            let frontier = self.frontiers.last().expect("a frontier").clone();
            if frontier.is_empty() {
                return (Outcome::Ok, depth);
            }
            let arenas = shared.workers + 1;
            let level = Arc::new(Level {
                index: self.frontiers.len() - 1,
                watermarks: (0..arenas).map(|w| shared.seen.arena_len(w)).collect(),
                claim: AtomicUsize::new(0),
                cut: AtomicUsize::new(usize::MAX),
                counts: (0..frontier.len()).map(|_| AtomicU64::new(0)).collect(),
                frontier: frontier.clone(),
            });
            let level_start = Instant::now();
            let mut found = if frontier.len() <= INLINE_FRONTIER_MAX
                && prev_generated <= INLINE_GEN_MAX
                && prev_level_us <= INLINE_LEVEL_US_MAX
            {
                *shared.grow_state() = GrowState::new(1);
                let mut one = Found::default();
                expand_level(
                    shared,
                    &level,
                    &mut self.heap,
                    &mut inline_writer,
                    &mut self.walk,
                    &mut inline_checks,
                    &mut inline_keys,
                    &mut one,
                );
                shared.leave();
                vec![one]
            } else {
                shared.run_task(Task::Level(level.clone()), self.crew.as_mut());
                std::mem::take(&mut *shared.found.lock().expect("found"))
            };
            if shared.needs_growth() {
                // SAFETY: all workers wait at the start barrier.
                unsafe { shared.grow_tables() };
            }
            shared.grow.requested.store(false, Ordering::Release);
            self.keep(&mut found, Some(&level.frontier));
            if let Some((outcome, deeper)) = self.problem(&level, &found) {
                return (outcome, depth + u32::from(deeper));
            }
            for f in &found {
                self.steps.extend_from_slice(&f.steps);
            }
            let mut new: Vec<(u64, StateId)> = found
                .iter()
                .flat_map(|f| f.new.iter().map(|id| (shared.seen.mark(*id), *id)))
                .collect();
            new.sort_unstable();
            let level_gen: u64 =
                level.counts.iter().map(|c| c.load(Ordering::Relaxed)).sum::<u64>();
            prev_generated = level_gen;
            prev_level_us = level_start.elapsed().as_micros();
            self.generated += level_gen;
            self.distinct += new.len();
            if !new.is_empty() {
                depth += 1;
            }
            self.frontiers.push(new.into_iter().map(|(_, id)| id).collect());
            if self.targets.is_some() {
                let level = self.frontiers.len() - 1;
                let ids = self.frontiers[level].clone();
                match self.look(level, &ids) {
                    Ok(true) => return (Outcome::Ok, depth),
                    Ok(false) => {}
                    Err(message) => {
                        return (
                            Outcome::Error {
                                message,
                                span: None,
                                trace: Vec::new(),
                                kind: ErrorKind::Internal,
                            },
                            depth,
                        );
                    }
                }
            }
            if let Some(max) = self.options.max_distinct
                && self.distinct as u64 > max
            {
                let message =
                    format!("stopped after {} distinct states (limit {max})", self.distinct);
                self.budget_spent = true;
                let kind = ErrorKind::Budget;
                return (Outcome::Error { message, span: None, trace: Vec::new(), kind }, depth);
            }
            self.progress(depth);
        }
    }

    /// Under a symmetry, puts in place each key's state found at its mark, the least position
    /// it was found at in the level, and checks it in place of the state first stored, whose
    /// result is dropped (RFD0007). `frontier` is the level's, whose states are the parents;
    /// without one, the states are initial.
    fn keep(&mut self, found: &mut [Found], frontier: Option<&[StateId]>) {
        let shared = self.shared;
        let seen = shared.seen;
        let mut kept: Vec<(StateId, u64, Vec<Word>)> = found
            .iter_mut()
            .flat_map(|f| std::mem::take(&mut f.kept))
            .filter(|(id, pos, _)| seen.mark(*id) == *pos)
            .collect();
        if kept.is_empty() {
            return;
        }
        kept.sort_unstable_by_key(|(_, pos, _)| *pos);
        let replaced: std::collections::HashSet<StateId> = kept.iter().map(|k| k.0).collect();
        for f in found.iter_mut() {
            f.violations.retain(|(id, _)| !replaced.contains(id));
        }
        let vars = shared.compiled.vars;
        let keyed = seen.keyed().expect("a search with a symmetry keeps a keyed seen set");
        for (id, pos, state) in kept {
            // SAFETY: the id came from this set, and the workers wait at the start barrier.
            unsafe { keyed.replace(id, as_u32(&state)) };
            let parent = frontier.map(|frontier| {
                let id = frontier[(pos >> SUCC_BITS) as usize];
                // SAFETY: frontier ids came from this set.
                as_words(&unsafe { seen.state(id) })[..vars].to_vec()
            });
            let changed = changes(shared.compiled, &state, parent.as_deref());
            let checked = violated(
                &mut self.walk,
                &mut self.heap,
                shared.compiled,
                &state,
                parent.as_deref(),
                changed,
            );
            if !matches!(checked, Ok(None)) {
                found[0].violations.push((id, checked.map(|v| v.expect("a violation"))));
            }
        }
    }

    /// The post-search checkers share the complete user-state graph. The roots
    /// are the entire first frontier; empty Init makes the checks vacuous.
    fn temporal(
        &mut self,
        live: &Live,
        branch: &branch::Properties<'_>,
        past: &past::Properties,
        cert: Option<(&properties::CertPlan, &crate::cert::Request)>,
        witnesses: &mut Vec<Witness>,
    ) -> (Outcome, Vec<String>) {
        let ids: Arc<[StateId]> = self.frontiers.iter().flat_map(|f| f.iter().copied()).collect();
        if ids.is_empty() {
            return (Outcome::Ok, Vec::new());
        }
        let graph = match self.graph(&ids) {
            Ok(graph) => Arc::new(graph),
            Err(err) => {
                let unchecked = live
                    .properties
                    .iter()
                    .map(|p| p.name.clone())
                    .chain(branch.formulas.iter().map(|(name, _)| (*name).to_owned()))
                    .chain(past.names.iter().cloned())
                    .collect();
                return (temporal_error(err), unchecked);
            }
        };
        let initial: Vec<u32> = (0..self.frontiers[0].len() as u32).collect();
        if !live.properties.is_empty() {
            let outcome = self.liveness(live, &ids, graph.clone(), &initial);
            if outcome != Outcome::Ok {
                let unchecked = branch
                    .formulas
                    .iter()
                    .map(|(name, _)| (*name).to_owned())
                    .chain(past.names.iter().cloned())
                    .collect();
                return (outcome, unchecked);
            }
        }
        // A violation found above is a fair behavior, whatever else the fairness rules out.
        // That every fair behavior satisfies a property needs fair behaviors through every
        // reachable state, or the fairness rules out finite behaviors of the model and the
        // answer is vacuous there: the fairness must be machine closed (RFD0006).
        // `possibly_fair` asks for a fair path, which a state without one has not, so it can't
        // hold vacuously and isn't checked here.
        // Most fairness is of steps `next` takes, which the program shows: then no state needs
        // looking at (`live::all_sub_actions`).
        if !live.properties.is_empty()
            && !live.fairness.is_empty()
            && !live::all_sub_actions(self.shared.program)
        {
            let unfair = self.unfair_state(&live.fairness, &ids, &graph);
            let outcome = match unfair {
                Ok(None) => Outcome::Ok,
                Ok(Some(s)) => self.not_machine_closed(s),
                Err(err) => temporal_error(err),
            };
            if outcome != Outcome::Ok {
                let unchecked = live
                    .properties
                    .iter()
                    .map(|p| p.name.clone())
                    .chain(branch.formulas.iter().map(|(name, _)| (*name).to_owned()))
                    .chain(past.names.iter().cloned())
                    .collect();
                return (outcome, unchecked);
            }
        }
        if !branch.formulas.is_empty() {
            let (outcome, mut unchecked) =
                self.branching(branch, &live.fairness, &ids, graph.clone(), &initial, witnesses);
            if outcome != Outcome::Ok {
                unchecked.extend(past.names.iter().cloned());
                return (outcome, unchecked);
            }
        }
        let (outcome, unchecked) = self.past_safety(past, &ids, graph.clone(), &initial);
        if outcome == Outcome::Ok
            && let Some((plan, request)) = cert
        {
            let made = self.certificate(plan, &ids, &graph, initial.len());
            *request.found.lock().expect("the certificate") = Some(made);
        }
        (outcome, unchecked)
    }

    /// The certificate for `plan`'s refinement (F0014), from the graph the search found.
    fn certificate(
        &mut self,
        plan: &properties::CertPlan,
        ids: &[StateId],
        graph: &live::Graph,
        initial: usize,
    ) -> Result<crate::cert::Certificate, String> {
        let shared = self.shared;
        let program = shared.program;
        let model = &program.model;
        if model.view.is_some() {
            return Err("a certificate needs the full graph: the model has a view, so the \
                        search's graph is a quotient (F0014)"
                .to_owned());
        }
        if !model.constraints.is_empty() || !model.step_constraints.is_empty() {
            return Err(
                "certificates for models with constraints are not supported (F0014)".to_owned()
            );
        }
        if shared.compiled.symmetry.is_some() {
            return Err("a certificate needs the full graph: the model has a symmetry, so the \
                        search's graph is a quotient (F0014)"
                .to_owned());
        }
        if self.budget_spent {
            return Err("the search stopped early, so its graph is not the reachable graph".into());
        }
        let vars = shared.compiled.vars;
        let words: Vec<Vec<Word>> = ids
            .iter()
            // SAFETY: every id here came from this set, and the workers wait.
            .map(|id| as_words(&unsafe { shared.seen.state(*id) })[..vars].to_vec())
            .collect();
        // Encoded one at a time: a decoded tree per state would not fit for big states.
        let mut states = crate::cert::Nodes::new();
        for id in ids {
            states.push(&Value::Struct(program.state, self.values(*id).fields));
        }
        let n = ids.len();
        let succ: Vec<Vec<u32>> = (0..n).map(|s| graph.successors(s as u32).to_vec()).collect();
        let refinement = &model.refinements[plan.refinement];
        let mut spec = Vec::new();
        for (k, f) in plan.spec.iter().enumerate() {
            spec.extend(self.instances(f, k, &refinement.fairness[k].locals, &words, &succ)?);
        }
        let mut helpers = Vec::new();
        for (k, f) in plan.helpers.iter().enumerate() {
            helpers.extend(self.instances(f, k, &model.fairness[k].locals, &words, &succ)?);
        }
        crate::cert::build(crate::cert::Raw {
            refinement: plan.refinement,
            states,
            initial,
            succ,
            spec,
            helpers,
        })
    }

    /// Each instance of fairness `f` (one per combination of its binders), evaluated on every
    /// state and step of the graph.
    fn instances(
        &mut self,
        f: &properties::Fair,
        index: usize,
        locals: &[spock_ir::Local],
        words: &[Vec<Word>],
        succ: &[Vec<u32>],
    ) -> Result<Vec<crate::cert::Instance>, String> {
        let shared = self.shared;
        let params = &shared.compiled.params;
        let error = |e: Error| e.message;
        let mut all = Vec::new();
        {
            let any = words.first().map_or(&[][..], |w| &w[..]);
            let mut env = live::Env {
                params,
                store: shared.store,
                heap: &mut self.heap,
                vm: &mut self.walk,
                any,
            };
            let mut args = vec![Word::FALSE; f.locals];
            live::combinations(&f.binders, &mut args, &mut env, &mut all).map_err(error)?;
        }
        let enabled = params.get(&f.enabled).expect("fairness is compiled");
        let taken = params.get(&f.taken).expect("fairness is compiled");
        let mut out = Vec::new();
        for args in all {
            let binders = f
                .binders
                .iter()
                .map(|(x, _)| {
                    decode(shared.program, shared.store, args[x.index()], locals[x.index()].ty)
                })
                .collect();
            let mut en = Vec::with_capacity(words.len());
            let mut tk = Vec::with_capacity(words.len());
            for (s, w) in words.iter().enumerate() {
                let v =
                    self.walk.value_with(&mut self.heap, enabled, &args, w, None).map_err(error)?;
                en.push(self.heap.as_bool(v));
                let mut row = Vec::with_capacity(succ[s].len());
                for &t in &succ[s] {
                    let next = &words[t as usize][..];
                    let v = self
                        .walk
                        .value_with(&mut self.heap, taken, &args, w, Some(next))
                        .map_err(error)?;
                    row.push(self.heap.as_bool(v));
                }
                tk.push(row);
            }
            out.push(crate::cert::Instance {
                fairness: index,
                strong: f.strong,
                binders,
                enabled: en,
                taken: tk,
            });
        }
        Ok(out)
    }

    fn graph(&mut self, ids: &[StateId]) -> Result<live::Graph, Error> {
        if ids.len() >= u32::MAX as usize || self.steps.len() >= u32::MAX as usize {
            return Err(Error::limit("too many states or steps for the temporal graph"));
        }
        let graph = {
            // Each state's number, by the worker that stored it and its place in that worker's
            // arena, which are dense: a table, not a map.
            let mut number: Vec<Vec<u32>> = Vec::new();
            for (n, id) in ids.iter().enumerate() {
                if number.len() <= id.worker() {
                    number.resize_with(id.worker() + 1, Vec::new);
                }
                let at = &mut number[id.worker()];
                if at.len() <= id.index() {
                    at.resize(id.index() + 1, u32::MAX);
                }
                at[id.index()] = n as u32;
            }
            let of = |id: StateId| {
                number.get(id.worker())?.get(id.index()).copied().filter(|&n| n != u32::MAX)
            };
            let steps = std::mem::take(&mut self.steps);
            let steps = steps
                .into_iter()
                .map(|(s, t)| Some((of(s)?, of(t)?)))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| {
                    Error::new("a temporal graph step is outside the reachable states")
                })?;
            live::Graph::new(ids.len(), &steps)
        };
        Ok(graph)
    }

    /// Instantiate binder domains for a linear property or for the model's fair continuations.
    fn temporal_plan<T>(
        &mut self,
        first: StateId,
        make: impl FnOnce(&mut live::Env<'_, '_, '_>) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let shared = self.shared;
        let vars = shared.compiled.vars;
        // SAFETY: first is from the initial frontier of this set, and the workers wait.
        let first = unsafe { shared.seen.state(first) };
        let any = &as_words(&first)[..vars];
        let mut env = live::Env {
            params: &shared.compiled.params,
            store: shared.store,
            heap: &mut self.heap,
            vm: &mut self.walk,
            any,
        };
        make(&mut env)
    }

    /// Plans LTL here, has the workers evaluate its predicates, then searches the product.
    fn liveness(
        &mut self,
        live: &Live,
        ids: &Arc<[StateId]>,
        graph: Arc<live::Graph>,
        initial: &[u32],
    ) -> Outcome {
        let shared = self.shared;
        let plan = match self.temporal_plan(ids[0], |env| live::plan(live, env)) {
            Ok(plan) => plan,
            Err(err) => return temporal_error(err),
        };
        let eval = Arc::new(live::Eval::new(&plan, graph));
        if let Some(err) =
            run_live(shared, self.crew.as_mut(), &eval, ids, live::Job::formulas(&plan))
        {
            return temporal_error(err);
        }
        let values = eval.values();
        let mut found = None;
        for k in 0..plan.parts() {
            let part = live::PartSearch::new(&plan, k, &values, initial);
            if let Some(job) = part.fairness()
                && let Some(err) = run_live(shared, self.crew.as_mut(), &eval, ids, job)
            {
                return temporal_error(err);
            }
            found = part.finish();
            if found.is_some() {
                break;
            }
        }
        let Some(lasso) = found else {
            return Outcome::Ok;
        };
        let states: Vec<StateId> = lasso.states.iter().map(|n| ids[*n as usize]).collect();
        let mut trace = vec![self.values(states[0])];
        for step in states.windows(2) {
            trace.push(self.step_into(step[0], step[1]));
        }
        let last = *states.last().expect("a state");
        let ending = match lasso.back_to {
            to if to + 1 == states.len() => Ending::Stutters,
            to => Ending::Back { to, step: self.step_into(last, states[to]) },
        };
        Outcome::TemporalViolated { name: lasso.name, trace, ending }
    }

    fn past_safety(
        &mut self,
        past: &past::Properties,
        ids: &Arc<[StateId]>,
        graph: Arc<live::Graph>,
        initial: &[u32],
    ) -> (Outcome, Vec<String>) {
        let Some(monitor) = &past.plan else { return (Outcome::Ok, Vec::new()) };
        let plan = live::state_plan(&past.predicates);
        let eval = Arc::new(live::Eval::new(&plan, graph));
        if let Some(err) =
            run_live(self.shared, self.crew.as_mut(), &eval, ids, live::Job::formulas(&plan))
        {
            return (temporal_error(err), past.names.clone());
        }
        let values = eval.values();
        let failure = match past::product::check(
            &self.shared.program.model,
            &eval.graph,
            initial,
            monitor,
            self.options.max_distinct,
            |state, &atom| Ok(values.state(atom, state)),
        ) {
            Ok(None) => return (Outcome::Ok, Vec::new()),
            Ok(Some(failure)) => failure,
            Err(err) => return (temporal_error(err), past.names.clone()),
        };
        let states: Vec<_> = failure.states.iter().map(|&state| ids[state as usize]).collect();
        let mut trace = vec![self.values(states[0])];
        for step in states.windows(2) {
            trace.push(if step[0] == step[1] {
                self.values(step[1])
            } else {
                self.step_into(step[0], step[1])
            });
        }
        let name = past.names[failure.root].clone();
        // Only the failing root is decided; reaching it does not prove the others.
        let unchecked = past
            .names
            .iter()
            .enumerate()
            .filter(|&(k, _)| k != failure.root)
            .map(|(_, name)| name.clone())
            .collect();
        (Outcome::TemporalViolated { name, trace, ending: Ending::Prefix }, unchecked)
    }

    fn branching(
        &mut self,
        branch: &branch::Properties<'_>,
        fairness: &[properties::Fair],
        ids: &Arc<[StateId]>,
        graph: Arc<live::Graph>,
        initial: &[u32],
        witnesses: &mut Vec<Witness>,
    ) -> (Outcome, Vec<String>) {
        let remaining =
            |k: usize| branch.formulas[k..].iter().map(|(name, _)| (*name).to_owned()).collect();
        let mut check = branch::Check::new(&graph);
        if !fairness.is_empty() {
            let seeds = self.fair_cycle_seeds(fairness, ids, graph.clone(), initial);
            match seeds {
                Ok(seeds) => check = check.with_fair_cycles(&seeds),
                Err(err) => return (temporal_error(err), remaining(0)),
            }
        }
        let plan = live::state_plan(&branch.predicates);
        let eval = Arc::new(live::Eval::new(&plan, graph.clone()));
        if let Some(err) =
            run_live(self.shared, self.crew.as_mut(), &eval, ids, live::Job::formulas(&plan))
        {
            return (temporal_error(err), remaining(0));
        }
        let values = eval.values();
        for (k, (name, formula)) in branch.formulas.iter().enumerate() {
            let failure =
                match check.decide(formula, initial, |f, s| values.state(branch.indices[&f], s)) {
                    branch::Decision::Holds => continue,
                    branch::Decision::Witness { kind, states } => {
                        let trace = match self.witness_trace(ids, &states) {
                            Ok(trace) => trace,
                            Err(err) => return (temporal_error(err), remaining(k)),
                        };
                        witnesses.push(Witness { name: (*name).to_owned(), kind, trace });
                        continue;
                    }
                    branch::Decision::Fails(failure) => failure,
                };
            let states: Vec<_> = failure.states.iter().map(|&s| ids[s as usize]).collect();
            let mut trace = vec![self.values(states[0])];
            for step in states.windows(2) {
                trace.push(self.step_into(step[0], step[1]));
            }
            let ending = match failure.end {
                branch::End::Diagnostic => Ending::Branch,
                branch::End::Deadlock => Ending::Stutters,
                branch::End::Cycle(to) => {
                    let last = *states.last().expect("a state");
                    Ending::Back { to, step: self.step_into(last, states[to]) }
                }
            };
            return (
                Outcome::TemporalViolated { name: (*name).to_owned(), trace, ending },
                remaining(k + 1),
            );
        }
        (Outcome::Ok, Vec::new())
    }

    /// A successful example must replay: a missing action on a *change* is not a stutter.
    fn witness_trace(&mut self, ids: &[StateId], path: &[u32]) -> Result<Vec<State>, Error> {
        let mut trace = vec![self.values(ids[path[0] as usize])];
        for edge in path.windows(2) {
            let step = self.step_into(ids[edge[0] as usize], ids[edge[1] as usize]);
            if step.action.is_none() {
                return Err(Error::new("could not replay a reachability witness edge"));
            }
            trace.push(step);
        }
        Ok(trace)
    }

    /// The first state of `graph` no fair behavior goes through, if any ([`live::Closure`]).
    fn unfair_state(
        &mut self,
        fairness: &[properties::Fair],
        ids: &[StateId],
        graph: &live::Graph,
    ) -> Result<Option<u32>, Error> {
        let closure = self.temporal_plan(ids[0], |env| live::Closure::new(fairness, env))?;
        let shared = self.shared;
        let vars = shared.compiled.vars;
        let params = &shared.compiled.params;
        let words = |n: u32| -> Vec<Word> {
            // SAFETY: every id here came from this set, and the workers wait.
            as_words(&unsafe { shared.seen.state(ids[n as usize]) })[..vars].to_vec()
        };
        let (walk, heap) = (&mut self.walk, &mut self.heap);
        let mut holds = |pred: &live::Pred, s: u32, t: Option<u32>| -> Result<bool, Error> {
            let param = params.get(&pred.f).expect("fairness is compiled");
            let cur = words(s);
            let next = t.map(words);
            let v = walk.value_with(heap, param, &pred.args, &cur, next.as_deref())?;
            Ok(heap.as_bool(v))
        };
        closure.unfair_state(graph, &mut holds)
    }

    /// The error for a fairness that isn't machine closed: no fair behavior goes through
    /// graph state `s`, shown by a shortest behavior to it.
    fn not_machine_closed(&mut self, s: u32) -> Outcome {
        let (mut level, mut at) = (0, s as usize);
        while at >= self.frontiers[level].len() {
            at -= self.frontiers[level].len();
            level += 1;
        }
        let id = self.frontiers[level][at];
        let trace = self.trace(level, id);
        let span = self.shared.program.model.fairness.first().map(|f| f.span);
        Outcome::Error {
            message: "the fairness is not machine closed: no fair behavior goes through the last \
                      state of this trace, so every temporal property would hold of the behaviors \
                      through it vacuously"
                .to_owned(),
            span,
            trace,
            kind: crate::rt::ErrorKind::Fairness,
        }
    }

    fn fair_cycle_seeds(
        &mut self,
        fairness: &[properties::Fair],
        ids: &Arc<[StateId]>,
        graph: Arc<live::Graph>,
        initial: &[u32],
    ) -> Result<Vec<bool>, Error> {
        let plan = self.temporal_plan(ids[0], |env| live::Continuations::new(fairness, env))?;
        let eval = Arc::new(live::Eval::new(&plan.predicates, graph));
        plan.cycle_seeds(&eval.values(), initial, |job| {
            run_live(self.shared, self.crew.as_mut(), &eval, ids, job).map_or(Ok(()), Err)
        })
    }

    fn progress(&mut self, depth: u32) {
        if self.options.progress && self.last_progress.elapsed() >= Duration::from_secs(1) {
            self.last_progress = Instant::now();
            eprintln!(
                "depth {depth}: {} distinct, {} generated, {} on the queue, {:.1?}",
                self.distinct,
                self.generated,
                self.frontiers.last().map_or(0, |f| f.len()),
                self.started.elapsed()
            );
        }
    }

    /// For each action a step of `next` can be named by, the step of least position that takes
    /// it, and a shortest behavior through it; and the actions no reachable state takes. It
    /// runs `next` again on each level's states in TLC's order, stopping once every action has
    /// a step, so a model whose actions are all reachable early costs little.
    fn cover(&mut self) -> Result<Coverage, String> {
        let shared = self.shared;
        let (program, compiled) = (shared.program, shared.compiled);
        // Under a symmetry each level holds one state of each key: the state found at its least
        // position, a real successor of its parent (`keep`), so every witness here is a real
        // behavior, with the atoms its states had. A goal holds of a state iff it holds of each
        // renaming of it, since the spec can't name an atom of a symmetric type, so a goal no
        // kept state reaches is reached by no state.
        // State and step constraints only prune: every witness is a behavior of the model,
        // and a goal not reached is reported as unreachable within them (`constrained`).
        // The actions a step can be named by: those whose emits yield the state, except init.
        let state = spock_ir::Type::Def(program.state);
        let mut wanted: Vec<u32> = compiled
            .code
            .sites
            .iter()
            .map(|site| site.action)
            .filter(|&a| a != program.model.init.0)
            .filter(|&a| {
                let action = &program.actions[a as usize];
                action
                    .locals
                    .first()
                    .is_some_and(|l| l.name == "self" && *program.ty(l.ty) == state)
            })
            .collect();
        wanted.sort_unstable();
        wanted.dedup();
        // For each action, its first step: the parent's level, the parent, the successor's
        // index among the parent's, and the successor's slots. The search found them as it
        // explored each level, on every core.
        let mut first: std::collections::BTreeMap<u32, (usize, StateId, u64, Vec<Word>)> =
            Default::default();
        let firsts = shared.firsts.as_ref().expect("a search for coverage tracks first steps");
        let mut found: Vec<(u32, usize, u64)> = (0..program.actions.len())
            .filter_map(|a| firsts.get(a).map(|(level, pos)| (a as u32, level, pos)))
            .collect();
        // As the walk of the levels in order would: it stops after the parent of the last
        // wanted action's first step, so an action outside `wanted` counts only by then.
        let parent_of = |&(_, level, pos): &(u32, usize, u64)| (level, pos >> SUCC_BITS);
        let last = wanted
            .iter()
            .map(|a| found.iter().find(|f| f.0 == *a).map(parent_of))
            .collect::<Option<Vec<_>>>()
            .and_then(|places| places.into_iter().max());
        if let Some(last) = last {
            found.retain(|f| wanted.contains(&f.0) || parent_of(f) <= last);
        }
        for (action, level, pos) in found {
            let parent = self.frontiers[level][(pos >> SUCC_BITS) as usize];
            let k = pos & SUCC_MASK;
            let succ = self.successor(parent, k)?;
            first.insert(action, (level, parent, k, succ));
        }
        // A search the budget stopped kept a last level it didn't explore: its steps are
        // walked here, as before.
        let levels = self.frontiers.len();
        let from = if self.budget_spent { levels.saturating_sub(1) } else { levels };
        let mut checks = Vm::new(&compiled.code, compiled.vars);
        'levels: for level in from..levels {
            if wanted.iter().all(|a| first.contains_key(a)) {
                break;
            }
            let frontier = self.frontiers[level].clone();
            for &parent in frontier.iter() {
                // SAFETY: every id here came from this set.
                let cur = as_words(&unsafe { shared.seen.state(parent) })[..compiled.vars].to_vec();
                let mut hits: Vec<(u32, u64, Vec<Word>)> = Vec::new();
                let mut i = 0u64;
                let ran = self.walk.run(
                    &mut self.heap,
                    &compiled.next,
                    &cur,
                    &mut |heap, succ, emitted| {
                        let action = compiled.code.sites[emitted.site as usize].action;
                        let k = i;
                        i += 1;
                        // As the search counts steps: one the constraints exclude is none.
                        if succ != cur.as_slice()
                            && emitted.overflow.is_none()
                            && !constrained_in(&mut checks, heap, compiled, &cur, succ)?
                        {
                            return Ok(true);
                        }
                        if !first.contains_key(&action) && !hits.iter().any(|h| h.0 == action) {
                            hits.push((action, k, succ.to_vec()));
                        }
                        Ok(true)
                    },
                );
                if let Err(err) = ran {
                    return Err(format!("running next again for coverage: {}", err.message));
                }
                for (action, k, succ) in hits {
                    first.insert(action, (level, parent, k, succ));
                }
                if wanted.iter().all(|a| first.contains_key(a)) {
                    break 'levels;
                }
            }
        }
        let mut coverage = Coverage::default();
        for &action in &wanted {
            match first.remove(&action) {
                Some((level, parent, k, succ)) => {
                    let mut trace = self.trace(level, parent);
                    let fields = self.fields(&succ[..compiled.vars]);
                    trace.push(self.step_of(parent, k, fields));
                    coverage.witnesses.push((ActionId(action), trace));
                }
                None => coverage.unreachable.push(ActionId(action)),
            }
        }
        // A step named by an action not counted above (none, if the sites are all there is).
        for (action, (level, parent, k, succ)) in first {
            let mut trace = self.trace(level, parent);
            let fields = self.fields(&succ[..compiled.vars]);
            trace.push(self.step_of(parent, k, fields));
            coverage.witnesses.push((ActionId(action), trace));
        }
        Ok(coverage)
    }

    /// The successors of the state whose slots are `cur`: each one's action and arguments,
    /// and its slots, in the order `next` emits them.
    fn successors(&mut self, cur: &[Word]) -> Result<Vec<Successor>, String> {
        self.successors_of(cur, &|_| true)
    }

    /// [`Self::successors`], keeping only the successors of the actions `keep` names: the
    /// others' arguments and states are never decoded.
    fn successors_of(
        &mut self,
        cur: &[Word],
        keep: &dyn Fn(ActionId) -> bool,
    ) -> Result<Vec<Successor>, String> {
        let shared = self.shared;
        let (program, compiled, store) = (shared.program, shared.compiled, shared.store);
        let vars = compiled.vars;
        let layout = &compiled.code.layout;
        let mut out = Vec::new();
        let ran = self.walk.run(&mut self.heap, &compiled.next, cur, &mut |_, succ, emitted| {
            let site = &compiled.code.sites[emitted.site as usize];
            if !keep(ActionId(site.action)) {
                return Ok(true);
            }
            let action = &program.actions[site.action as usize];
            let skip = usize::from(action.locals.first().is_some_and(|l| l.name == "self"));
            let params = &action.locals[skip..action.params as usize];
            let args: Vec<Value> = site
                .args
                .iter()
                .zip(params)
                .map(|(arg, param)| match arg {
                    Arg::Reg(reg) => decode(program, store, emitted.regs[*reg as usize], param.ty),
                    Arg::Cur => {
                        Value::Struct(program.state, decode_fields(program, layout, store, cur))
                    }
                    Arg::Next => Value::Struct(
                        program.state,
                        decode_fields(program, layout, store, &succ[..vars]),
                    ),
                })
                .collect();
            out.push((ActionId(site.action), args, succ[..vars].to_vec()));
            Ok(true)
        });
        ran.map_err(|err| format!("running next: {}", err.message))?;
        Ok(out)
    }

    /// The successors of the state whose slots are `cur`, each with every name its step goes
    /// by (the innermost action, then each action that tail-called it, as `spock trace` takes
    /// any of them), with that action's arguments, and its slots.
    fn named_successors(&mut self, cur: &[Word]) -> Result<Vec<Named>, String> {
        let shared = self.shared;
        let (program, compiled, store) = (shared.program, shared.compiled, shared.store);
        let vars = compiled.vars;
        let layout = &compiled.code.layout;
        let mut out = Vec::new();
        let ran = self.walk.run(&mut self.heap, &compiled.next, cur, &mut |_, succ, emitted| {
            let site = &compiled.code.sites[emitted.site as usize];
            let names = site
                .names()
                .map(|(id, site_args, _)| {
                    let action = &program.actions[id as usize];
                    let skip = usize::from(action.locals.first().is_some_and(|l| l.name == "self"));
                    let params = &action.locals[skip..action.params as usize];
                    let args = site_args
                        .iter()
                        .zip(params)
                        .map(|(arg, param)| match arg {
                            Arg::Reg(reg) => {
                                decode(program, store, emitted.regs[*reg as usize], param.ty)
                            }
                            Arg::Cur => Value::Struct(
                                program.state,
                                decode_fields(program, layout, store, cur),
                            ),
                            Arg::Next => Value::Struct(
                                program.state,
                                decode_fields(program, layout, store, &succ[..vars]),
                            ),
                        })
                        .collect();
                    (ActionId(id), args)
                })
                .collect();
            out.push((names, succ[..vars].to_vec()));
            Ok(true)
        });
        ran.map_err(|err| format!("running next: {}", err.message))?;
        Ok(out)
    }

    /// Where input `i` of `reach` takes the model from `cur`.
    fn take(
        &mut self,
        reach: &crate::walk::Reach<'_>,
        i: usize,
        cur: &[Word],
    ) -> Result<Took, String> {
        let mut to: Option<Vec<Word>> = None;
        for (action, args, slots) in self.successors(cur)? {
            if !(reach.matches)(i, action, &args) {
                continue;
            }
            match &to {
                Some(other) if *other != slots => return Ok(Took::Many),
                _ => to = Some(slots),
            }
        }
        Ok(to.map_or(Took::None, Took::One))
    }

    /// Whether the inputs of `reach` from place `i` on all replay from `cur`, each to one
    /// state, memoized in `rest` by the state and the place.
    fn rest_replays(
        &mut self,
        reach: &crate::walk::Reach<'_>,
        rest: &mut std::collections::HashMap<(Vec<Word>, usize), bool>,
        i: usize,
        cur: &[Word],
    ) -> Result<bool, String> {
        let (mut i, mut cur) = (i, cur.to_vec());
        let mut path = Vec::new();
        let answer = loop {
            if i == reach.inputs {
                break true;
            }
            let key = (cur.clone(), i);
            if let Some(&known) = rest.get(&key) {
                break known;
            }
            path.push(key);
            match self.take(reach, i, &cur)? {
                Took::One(next) => {
                    cur = next;
                    i += 1;
                }
                Took::None | Took::Many => break false,
            }
        };
        for key in path {
            rest.insert(key, answer);
        }
        Ok(answer)
    }

    /// Looks for the targets among the states of level `level`, `ids`. Whether all are found.
    fn look(&mut self, level: usize, ids: &[StateId]) -> Result<bool, String> {
        let mut t = self.targets.take().expect("targets to look for");
        let shared = self.shared;
        let vars = shared.compiled.vars;
        let reach = t.reach;
        let mut result = Ok(());
        'ids: for &id in ids {
            if t.left == 0 {
                break;
            }
            // SAFETY: every id here came from this set. A packed set unpacks it.
            let got = unsafe { shared.seen.state(id) };
            let words = as_words(&got)[..vars].to_vec();
            for place in 0..t.found.len() {
                if t.found[place].is_some() {
                    continue;
                }
                match self.rest_replays(reach, &mut t.rest, place, &words) {
                    Ok(true) => {
                        t.found[place] = Some((level, id));
                        t.left -= 1;
                    }
                    Ok(false) => {}
                    Err(e) => {
                        result = Err(e);
                        break 'ids;
                    }
                }
            }
        }
        let done = t.left == 0;
        self.targets = Some(t);
        result.map(|()| done)
    }

    /// [`Mode::Replay`]: replays the case from every initial state at once, keeping each
    /// state a behavior that agrees with the case so far can be in. A refused input leaves a
    /// state as it was; an input the case takes either way steps where the model takes it.
    fn replayed(&mut self, replay: &'a crate::walk::Replay<'a>) -> Result<(), String> {
        use crate::walk::{Disagreement, Expect};
        let shared = self.shared;
        let vars = shared.compiled.vars;
        // Every state the model can be in after the inputs so far, as a trace check keeps
        // them: a case agrees with the model if some behavior does what it expects.
        let mut cur: Vec<Vec<Word>> = Vec::new();
        for &init in self.frontiers[0].clone().iter() {
            // SAFETY: every id here came from this set. A packed set unpacks it.
            let got = unsafe { shared.seen.state(init) };
            cur.push(as_words(&got)[..vars].to_vec());
        }
        let mut found = None;
        for (i, expect) in replay.expect.iter().enumerate() {
            let (mut took, mut refused) = (Vec::new(), Vec::new());
            for state in &cur {
                let mut to: Vec<Vec<Word>> = Vec::new();
                for (names, slots) in self.named_successors(state)? {
                    let named =
                        names.iter().any(|(action, args)| (replay.matches)(i, *action, args));
                    if named && !to.contains(&slots) {
                        to.push(slots);
                    }
                }
                if to.is_empty() {
                    refused.push(state.clone());
                }
                for slots in to {
                    if !took.contains(&slots) {
                        took.push(slots);
                    }
                }
            }
            let next = match expect {
                Expect::Taken => took,
                Expect::Refused => refused,
                Expect::Either => took.into_iter().chain(refused).collect(),
            };
            if next.is_empty() {
                found = Some(Disagreement { input: i, taken: *expect == Expect::Refused });
                break;
            }
            cur = next;
        }
        *replay.found.lock().expect("the replay") = found;
        Ok(())
    }

    /// [`Mode::Reach`]: replays `reach`'s inputs from the initial state that takes the most,
    /// then searches the levels until each place of the replay is found (a state the rest of
    /// the inputs replay from), and leaves a shortest behavior to each in `reach.found`. The
    /// outcome is the levels', `Ok` when all were found.
    fn reached(&mut self, reach: &'a crate::walk::Reach<'a>) -> Result<(Outcome, u32), String> {
        use crate::walk::{Reached, Refused};
        let shared = self.shared;
        let compiled = shared.compiled;
        let refuse = |why: Refused| {
            *reach.found.lock().expect("the reach") =
                Reached { refused: Some(why), ..Reached::default() };
            Err(why.message("reach"))
        };
        if compiled.symmetry.is_some() {
            return refuse(Refused::Symmetry);
        }
        if !compiled.constraints.is_empty() || !compiled.step_constraints.is_empty() {
            return refuse(Refused::Constraints);
        }
        let vars = compiled.vars;
        let mut best: Vec<Vec<Word>> = Vec::new();
        let mut stuck = Refused::NoInitialState;
        for &init in self.frontiers[0].clone().iter() {
            // SAFETY: every id here came from this set. A packed set unpacks it.
            let got = unsafe { shared.seen.state(init) };
            let mut cur = as_words(&got)[..vars].to_vec();
            let mut states = vec![cur.clone()];
            let mut why = None;
            for i in 0..reach.inputs {
                match self.take(reach, i, &cur)? {
                    Took::One(next) => {
                        cur = next;
                        states.push(cur.clone());
                    }
                    Took::None => {
                        why = Some(Refused::NotTaken { at: i });
                        break;
                    }
                    Took::Many => {
                        why = Some(Refused::Ambiguous { at: i });
                        break;
                    }
                }
            }
            if states.len() > best.len() {
                best = states;
                stuck = why.unwrap_or(stuck);
            }
            if best.len() == reach.inputs + 1 {
                break;
            }
        }
        if best.len() < reach.inputs + 1 {
            // The rest of the inputs must replay from somewhere: from the initial state.
            return refuse(stuck);
        }
        let places = best.len();
        self.targets = Some(Targets {
            reach,
            found: vec![None; places],
            left: places,
            rest: Default::default(),
        });
        let inits = self.frontiers[0].clone();
        let (outcome, depth) = match self.look(0, &inits) {
            Ok(true) => (Outcome::Ok, 1),
            Ok(false) => self.levels(),
            Err(message) => (
                Outcome::Error {
                    message,
                    span: None,
                    trace: Vec::new(),
                    kind: ErrorKind::Internal,
                },
                0,
            ),
        };
        let targets = self.targets.take().expect("the targets");
        let paths: Vec<Option<Vec<State>>> = targets
            .found
            .iter()
            .map(|place| place.map(|(level, id)| self.trace(level, id)))
            .collect();
        let complete = paths.iter().all(Option::is_some);
        *reach.found.lock().expect("the reach") = Reached {
            replayed: best.len().saturating_sub(1),
            paths,
            complete,
            budget_spent: self.budget_spent,
            refused: None,
        };
        Ok((outcome, depth))
    }

    /// [`Mode::Walk`]: the walk, left in `walk.found`. Each state it takes is checked as the
    /// search checks a new state (types, invariants, then the step properties of the step
    /// to it): the first that fails stops the walk, which ends at that state, and is the
    /// walk's outcome.
    fn walked(
        &mut self,
        walk: &crate::walk::Walk,
        probe: Option<&properties::ProbePlan>,
    ) -> Result<Option<Outcome>, String> {
        use crate::walk::{Refused, Stopped, Walked};
        let shared = self.shared;
        let compiled = shared.compiled;
        let refuse = |why: Refused| {
            *walk.found.lock().expect("the walk") =
                Walked { refused: Some(why), ..Walked::default() };
            Err(why.message("walk"))
        };
        if compiled.symmetry.is_some() {
            return refuse(Refused::Symmetry);
        }
        if !compiled.constraints.is_empty() || !compiled.step_constraints.is_empty() {
            return refuse(Refused::Constraints);
        }
        let vars = compiled.vars;
        let mut rng = crate::walk::Rng::new(walk.seed);
        let inits = self.frontiers[0].clone();
        if inits.is_empty() {
            return refuse(Refused::NoInitialState);
        }
        let init = inits[rng.below(inits.len())];
        let mut trace = vec![self.values(init)];
        let mut ambiguous = Vec::new();
        let mut stopped = Stopped::Limit;
        let mut violation = None;
        // SAFETY: every id here came from this set. A packed set unpacks it.
        let got = unsafe { shared.seen.state(init) };
        let mut cur = as_words(&got)[..vars].to_vec();
        // A probing walk keeps each state's words, to evaluate there once it has ended.
        let mut visited: Vec<Vec<Word>> = probe.map(|_| vec![cur.clone()]).unwrap_or_default();
        let mut goals: Vec<(ActionId, usize, State)> = Vec::new();
        let mut offered: Vec<Vec<(ActionId, u32)>> = Vec::new();
        let pickable = |a: &ActionId| walk.pick_below.is_none_or(|n| a.index() < n);
        // A goal already noted needs no more of its successors decoded.
        let noted = std::cell::RefCell::new(vec![false; shared.program.actions.len()]);
        let keep = |a: ActionId| pickable(&a) || !noted.borrow()[a.index()];
        // The unpicked actions with a successor here, each noted at its first state.
        // A goal's gate closes once every step its bind can make is noted: later states skip
        // it (`Inst::Gate`). Every gate opens again for this walk.
        let code = &shared.compiled.code;
        code.closed.iter().for_each(|c| c.store(false, Ordering::Relaxed));
        let close_gates = || {
            let noted = noted.borrow();
            for (gate, actions) in code.gates.iter().enumerate() {
                let closed = &code.closed[gate];
                if !actions.is_empty()
                    && !closed.load(Ordering::Relaxed)
                    && actions.iter().all(|&a| noted[a as usize])
                {
                    closed.store(true, Ordering::Relaxed);
                }
            }
        };
        let mut note = |this: &mut Self, at: usize, succs: &[Successor]| {
            let before = goals.len();
            for (action, args, slots) in succs {
                if !pickable(action) && !goals.iter().any(|(a, _, _)| a == action) {
                    noted.borrow_mut()[action.index()] = true;
                    let fields = this.fields(slots);
                    goals.push((
                        *action,
                        at,
                        State { action: Some(*action), args: args.clone(), fields },
                    ));
                }
            }
            if goals.len() > before {
                close_gates();
            }
        };
        for _ in 0..walk.steps {
            let succs = self.successors_of(&cur, &keep)?;
            if walk.pick_below.is_some() {
                note(self, trace.len() - 1, &succs);
            }
            // Stutters don't move the walk; it ends where nothing else is left. The actions
            // with a move, in the order `next` first emits them.
            let mut actions: Vec<ActionId> = Vec::new();
            for (action, _, slots) in &succs {
                if *slots != cur && !actions.contains(action) && pickable(action) {
                    actions.push(*action);
                }
            }
            if actions.is_empty() {
                stopped = Stopped::NoMoves;
                break;
            }
            offered.push(
                actions
                    .iter()
                    .map(|a| {
                        let moves = succs.iter().filter(|(b, _, s)| b == a && *s != cur).count();
                        (*a, moves as u32)
                    })
                    .collect(),
            );
            let action = if walk.weights.is_empty() {
                actions[rng.below(actions.len())]
            } else {
                let w = |a: &ActionId| {
                    walk.weights.iter().find(|(id, _)| id == a).map_or(1, |(_, n)| *n as usize)
                };
                let total: usize = actions.iter().map(w).sum();
                if total == 0 {
                    actions[rng.below(actions.len())]
                } else {
                    let mut pick = rng.below(total);
                    let mut chosen = actions[0];
                    for a in &actions {
                        if pick < w(a) {
                            chosen = *a;
                            break;
                        }
                        pick -= w(a);
                    }
                    chosen
                }
            };
            let moves: Vec<usize> =
                (0..succs.len()).filter(|&k| succs[k].0 == action && succs[k].2 != cur).collect();
            let k = moves[rng.below(moves.len())];
            let (_, args, next) = &succs[k];
            if succs.iter().any(|(a, b, s)| *a == action && b == args && s != next) {
                ambiguous.push(trace.len());
            }
            let fields = self.fields(next);
            trace.push(State { action: Some(action), args: args.clone(), fields });
            let next = next.clone();
            // The initial state was checked with the others; each state the walk takes is
            // checked here, so a walk never passes over a state the model rules out.
            let changed = changes(compiled, &next, Some(&cur));
            let broken =
                violated(&mut self.walk, &mut self.heap, compiled, &next, Some(&cur), changed)
                    .map_err(|err| err.message)?;
            if let Some(v) = broken {
                violation = Some(v.outcome(trace.clone()));
            } else if let Some(name) = failing(
                &mut self.walk,
                &mut self.heap,
                &compiled.step_properties,
                &cur,
                Some(&next),
                Fields::ALL,
            )
            .map_err(|err| err.message)?
            {
                violation = Some(Outcome::PropertyViolated { name, trace: trace.clone() });
            }
            cur = next;
            if probe.is_some() {
                visited.push(cur.clone());
            }
            if violation.is_some() {
                stopped = Stopped::Violated;
                break;
            }
        }
        // The last state's goals, when the step limit ended the walk before looking there.
        if walk.pick_below.is_some() && stopped == Stopped::Limit {
            let succs = self.successors_of(&cur, &keep)?;
            note(self, trace.len() - 1, &succs);
        }
        let probe = probe.map(|plan| self.probe(plan, &visited));
        *walk.found.lock().expect("the walk") =
            Walked { trace, stopped, ambiguous, refused: None, goals, offered, probe };
        Ok(violation)
    }

    /// What a probing walk evaluates at the states `words` ([`crate::walk::Probe`]).
    fn probe(&mut self, plan: &properties::ProbePlan, words: &[Vec<Word>]) -> crate::walk::Probe {
        use crate::walk::{Probe, Probed};
        let model = &self.shared.program.model;
        let mut spec = Vec::new();
        for ((_, fairs), r) in plan.refinements.iter().zip(&model.refinements) {
            spec.push(self.probe_instances(fairs, &r.fairness, &words[0]));
        }
        let helpers = self.probe_instances(&plan.helpers, &model.fairness, &words[0]);
        let mut at = Vec::with_capacity(words.len());
        for w in words {
            let found = self.successors_of(w, &|_| true);
            let nexts: Vec<&[Word]> = match &found {
                Ok(succs) => succs.iter().map(|(_, _, slots)| &slots[..]).collect(),
                Err(_) => Vec::new(),
            };
            let mut refinements = Vec::new();
            for (k, (map, fairs)) in plan.refinements.iter().enumerate() {
                let image = self.probe_value(*map, &[], w, model.refinements[k].state);
                let insts = spec[k].as_ref().map_or(&[][..], |all| &all[..]);
                refinements.push((image, self.probe_at(fairs, insts, w, &nexts)));
            }
            let insts = helpers.as_ref().map_or(&[][..], |all| &all[..]);
            let helpers = self.probe_at(&plan.helpers, insts, w, &nexts);
            let successors = match &found {
                Ok(succs) => Ok((succs.iter())
                    .map(|(action, _, slots)| (*action, self.fields(slots)))
                    .collect()),
                Err(message) => Err(message.clone()),
            };
            at.push(Probed { successors, refinements, helpers });
        }
        let list = |all: Result<Vec<(crate::walk::Instance, Vec<Word>)>, String>| {
            all.map(|all| all.into_iter().map(|(inst, _)| inst).collect())
        };
        Probe { spec: spec.into_iter().map(list).collect(), helpers: list(helpers), at }
    }

    /// The value of the compiled function `f` of the state `cur`, with `args` after it.
    fn probe_value(
        &mut self,
        f: spock_ir::FnId,
        args: &[Word],
        cur: &[Word],
        ty: spock_ir::Ty,
    ) -> Result<Value, String> {
        let shared = self.shared;
        let param = shared.compiled.params.get(&f).expect("a probe's function is compiled");
        let word =
            self.walk.value_with(&mut self.heap, param, args, cur, None).map_err(|e| e.message)?;
        Ok(decode(shared.program, shared.store, word, ty))
    }

    /// The instances of the conditions `fairs` (of `fairness`), each with its binders' words.
    fn probe_instances(
        &mut self,
        fairs: &[properties::FairProbe],
        fairness: &[spock_ir::Fairness],
        any: &[Word],
    ) -> Result<Vec<(crate::walk::Instance, Vec<Word>)>, String> {
        let shared = self.shared;
        let mut out = Vec::new();
        for (index, (f, source)) in fairs.iter().zip(fairness).enumerate() {
            let mut all = Vec::new();
            {
                let mut env = live::Env {
                    params: &shared.compiled.params,
                    store: shared.store,
                    heap: &mut self.heap,
                    vm: &mut self.walk,
                    any,
                };
                let mut args = vec![Word::FALSE; f.fair.locals];
                live::combinations(&f.fair.binders, &mut args, &mut env, &mut all)
                    .map_err(|e| e.message)?;
            }
            for words in all {
                let binders = (f.fair.binders.iter())
                    .map(|(x, _)| {
                        let ty = source.locals[x.index()].ty;
                        decode(shared.program, shared.store, words[x.index()], ty)
                    })
                    .collect();
                let args = (f.args.iter().zip(&source.args))
                    .map(|(arg, expr)| self.probe_value(*arg, &words, any, expr.ty))
                    .collect();
                let inst =
                    crate::walk::Instance { fairness: index, strong: f.fair.strong, binders, args };
                out.push((inst, words));
            }
        }
        Ok(out)
    }

    /// Each instance of `insts` (of the conditions `fairs`, with its binders' words) at the
    /// state `cur`, whose successors are `nexts`.
    fn probe_at(
        &mut self,
        fairs: &[properties::FairProbe],
        insts: &[(crate::walk::Instance, Vec<Word>)],
        cur: &[Word],
        nexts: &[&[Word]],
    ) -> Vec<crate::walk::InstanceAt> {
        let shared = self.shared;
        let params = &shared.compiled.params;
        let mut out = Vec::with_capacity(insts.len());
        for (inst, args) in insts {
            let f = &fairs[inst.fairness];
            let enabled = params.get(&f.fair.enabled).expect("fairness is compiled");
            let taken = params.get(&f.fair.taken).expect("fairness is compiled");
            let holds = |this: &mut Self, param, next| {
                let v = this.walk.value_with(&mut this.heap, param, args, cur, next);
                v.map(|v| this.heap.as_bool(v)).map_err(|e| e.message)
            };
            let en = holds(self, enabled, None);
            let tk = nexts.iter().map(|next| holds(self, taken, Some(next))).collect();
            let view = f.view.map(|v| {
                let ty = shared.program.fns[v.index()].ret;
                self.probe_value(v, &[], cur, ty)
            });
            out.push(crate::walk::InstanceAt { enabled: en, taken: tk, view });
        }
        out
    }

    /// The slots of `parent`'s `k`th successor.
    fn successor(&mut self, parent: StateId, k: u64) -> Result<Vec<Word>, String> {
        let shared = self.shared;
        let compiled = shared.compiled;
        // SAFETY: every id here came from this set.
        let cur = as_words(&unsafe { shared.seen.state(parent) })[..compiled.vars].to_vec();
        let (mut i, mut found) = (0u64, None);
        let ran = self.walk.run(&mut self.heap, &compiled.next, &cur, &mut |_, succ, _| {
            if i == k {
                found = Some(succ.to_vec());
                return Ok(false);
            }
            i += 1;
            Ok(true)
        });
        if let Err(err) = ran {
            return Err(format!("running next again for coverage: {}", err.message));
        }
        found.ok_or_else(|| "running next again for coverage: a step went missing".into())
    }

    fn values(&self, id: StateId) -> State {
        let shared = self.shared;
        // SAFETY: every id here came from this set.
        let got = unsafe { shared.seen.state(id) };
        let words = &as_words(&got)[..shared.compiled.vars];
        decode_state(shared.program, &shared.compiled.code.layout, shared.store, words)
    }

    /// The fields of the state whose slots are `words`.
    fn fields(&self, words: &[Word]) -> Vec<Value> {
        let shared = self.shared;
        decode_fields(shared.program, &shared.compiled.code.layout, shared.store, words)
    }

    /// The `k`th successor of `parent`, whose fields are `fields`, as a trace step: the action
    /// that made it, with its arguments, found by running `next` on `parent` again up to that
    /// successor.
    fn step_of(&mut self, parent: StateId, k: u64, fields: Vec<Value>) -> State {
        self.step_where(parent, |i, _| i == k, fields)
    }

    /// The step from `parent` to `child`, as a trace step: the first successor of `parent`
    /// that is `child`.
    fn step_into(&mut self, parent: StateId, child: StateId) -> State {
        let shared = self.shared;
        // SAFETY: every id here came from this set.
        let child = as_words(&unsafe { shared.seen.state(child) })[..shared.compiled.vars].to_vec();
        let fields = self.fields(&child);
        self.step_where(parent, |_, succ| succ == child, fields)
    }

    /// The first successor of `parent` that `is_it` accepts, given its place and slots, whose
    /// fields are `fields`, as a trace step.
    fn step_where(
        &mut self,
        parent: StateId,
        mut is_it: impl FnMut(u64, &[Word]) -> bool,
        fields: Vec<Value>,
    ) -> State {
        let shared = self.shared;
        let (program, store) = (shared.program, shared.store);
        // SAFETY: every id here came from this set.
        let cur = as_words(&unsafe { shared.seen.state(parent) })[..shared.compiled.vars].to_vec();
        let (mut i, mut site) = (0, None);
        let _ =
            self.walk.run(&mut self.heap, &shared.compiled.next, &cur, &mut |_, succ, emitted| {
                if is_it(i, succ) {
                    site = Some(emitted.site);
                    return Ok(false);
                }
                i += 1;
                Ok(true)
            });
        let Some(site) = site else {
            return State { action: None, args: Vec::new(), fields };
        };
        // The emit stopped the run, so the registers still hold the action's arguments.
        let site = &shared.compiled.code.sites[site as usize];
        let action = &program.actions[site.action as usize];
        let skip = usize::from(action.locals.first().is_some_and(|l| l.name == "self"));
        let params = &action.locals[skip..action.params as usize];
        let layout = &shared.compiled.code.layout;
        let parent = Value::Struct(program.state, decode_fields(program, layout, store, &cur));
        let args = site.args.iter().zip(params).map(|(arg, param)| match arg {
            Arg::Reg(reg) => decode(program, store, self.walk.regs[*reg as usize], param.ty),
            Arg::Cur => parent.clone(),
            Arg::Next => Value::Struct(program.state, fields.clone()),
        });
        State { action: Some(ActionId(site.action)), args: args.collect(), fields }
    }

    /// The state found at `pos` in the frontier `level`, whose fields are `fields`, as a
    /// trace step.
    fn step_at(&mut self, frontier: &[StateId], pos: u64, fields: Vec<Value>) -> State {
        let parent = frontier[(pos >> SUCC_BITS) as usize];
        self.step_of(parent, pos & SUCC_MASK, fields)
    }

    /// The states from an initial state to `id`, a state of level `level`, each with the
    /// action that reached it.
    fn trace(&mut self, mut level: usize, mut id: StateId) -> Vec<State> {
        let mut trace = Vec::new();
        while level > 0 {
            let mark = self.shared.seen.mark(id);
            let frontier = self.frontiers[level - 1].clone();
            // SAFETY: every id here came from this set.
            let got = unsafe { self.shared.seen.state(id) };
            let words = &as_words(&got)[..self.shared.compiled.vars];
            let fields = self.fields(words);
            trace.push(self.step_at(&frontier, mark, fields));
            id = frontier[(mark >> SUCC_BITS) as usize];
            level -= 1;
        }
        trace.push(self.values(id));
        trace.reverse();
        trace
    }

    /// The level's first problem in TLC's order, with the counts truncated to it, and whether
    /// the level counted a state by then. As TLC's, the depth is that of the deepest state
    /// counted: a new state that breaks an invariant counts, while a state the constraints
    /// exclude, or a step into a state already seen, doesn't.
    fn problem(&mut self, level: &Level, found: &[Found]) -> Option<(Outcome, bool)> {
        let seen = self.shared.seen;
        let violation = found
            .iter()
            .flat_map(|f| f.violations.iter())
            .map(|(id, result)| (seen.mark(*id), *id, result))
            .min_by_key(|(mark, ..)| *mark);
        let event = found.iter().filter_map(|f| f.event.as_ref()).min_by_key(|(pos, _)| *pos);
        if violation.is_none() && event.is_none() {
            return None;
        }
        let mut marks: Vec<u64> =
            found.iter().flat_map(|f| f.new.iter().map(|id| seen.mark(*id))).collect();
        marks.sort_unstable();
        let before = |pos: u64| -> u64 {
            let parent = (pos >> SUCC_BITS) as usize;
            level.counts[..parent].iter().map(|c| c.load(Ordering::Relaxed)).sum()
        };
        let depth = self.frontiers.len() - 1;
        let parent_of = |pos: u64| level.frontier[(pos >> SUCC_BITS) as usize];
        // An invariant of a new state comes first if it was found before the event, or by the
        // same successor: TLC checks invariants before implied actions.
        if let Some((mark, id, result)) = violation
            && event.is_none_or(|(pos, _)| mark <= *pos)
        {
            self.distinct += marks.partition_point(|m| *m <= mark);
            self.generated += before(mark) + (mark & SUCC_MASK) + 1;
            let mut trace = self.trace(depth, parent_of(mark));
            // SAFETY: the id came from this set.
            let got = unsafe { seen.state(id) };
            let words = &as_words(&got)[..self.shared.compiled.vars];
            let fields = self.fields(words);
            trace.push(self.step_at(&level.frontier, mark, fields));
            let outcome = match result {
                Ok(violation) => violation.outcome(trace),
                Err(err) => Outcome::Error {
                    message: err.message.clone(),
                    span: err.span,
                    trace,
                    kind: err.kind,
                },
            };
            return Some((outcome, true));
        }
        let (pos, problem) = event.expect("an event");
        let index = pos & SUCC_MASK;
        let found_before = match problem {
            Problem::StepProperty(..) => marks.partition_point(|m| *m <= *pos),
            // A state outside its types counts as found, as a new state that breaks an
            // invariant does.
            Problem::Overflow(..) => marks.partition_point(|m| *m < *pos) + 1,
            _ => marks.partition_point(|m| *m < *pos),
        };
        self.distinct += found_before;
        self.generated += before(*pos)
            + index
            + match problem {
                Problem::Deadlock | Problem::Error(_) => 0,
                _ => 1,
            };
        let mut trace = self.trace(depth, parent_of(*pos));
        let outcome = match problem {
            Problem::Invariant(violation, fields) => {
                trace.push(self.step_at(&level.frontier, *pos, fields.clone()));
                violation.outcome(trace)
            }
            Problem::Overflow(name, fields) => {
                trace.push(self.step_at(&level.frontier, *pos, fields.clone()));
                Outcome::InvariantViolated { name: name.clone(), trace }
            }
            Problem::StepProperty(name, state) => {
                let fields = self.fields(state);
                trace.push(self.step_at(&level.frontier, *pos, fields));
                Outcome::PropertyViolated { name: name.clone(), trace }
            }
            Problem::Deadlock => Outcome::Deadlock { trace },
            Problem::Error(err) => Outcome::Error {
                message: err.message.clone(),
                span: err.span,
                trace,
                kind: err.kind,
            },
        };
        Some((outcome, found_before > 0))
    }
}

/// A worker's own writers and VMs.
struct Worker<'c, 's> {
    heap: Heap<'s>,
    writer: crate::seen::Writer<'s>,
    walk: Vm<'c, 's>,
    checks: Vm<'c, 's>,
    keys: Keys,
}

impl<'c, 's> Worker<'c, 's> {
    fn new(shared: &'c Shared<'s>, w: usize) -> Self {
        Worker {
            heap: Heap::new(shared.store.writer(w + 1)),
            writer: shared.seen.writer(w),
            walk: Vm::new(&shared.compiled.code, shared.compiled.vars),
            checks: Vm::new(&shared.compiled.code, shared.compiled.vars),
            keys: Keys::default(),
        }
    }

    /// Does this worker's part of `task`. A worker that panics still finishes the task with
    /// the others, and its panic is the task's first problem.
    fn perform(&mut self, shared: &'c Shared<'s>, task: &Task) -> Found {
        let mut found = Found::default();
        let Worker { heap, writer, walk, checks, keys } = self;
        let done = std::panic::catch_unwind(AssertUnwindSafe(|| match task {
            Task::Init => find_initial(shared, heap, writer, walk, checks, keys, &mut found),
            Task::Level(level) => {
                expand_level(shared, level, heap, writer, walk, checks, keys, &mut found)
            }
            Task::Live(task) => evaluate_live(shared, task, heap, checks),
        }));
        if let Err(panic) = done {
            let Outcome::Error { message, .. } = failed(&*panic) else { unreachable!() };
            found.event = Some((0, Problem::Error(Error::new(message))));
            match task {
                Task::Init => shared.init.cut.store(0, Ordering::Relaxed),
                Task::Level(level) => level.cut.store(0, Ordering::Relaxed),
                Task::Live(task) => task.job.stop(),
            }
        }
        found
    }
}

/// The workers of a search: a thread each, or the one worker the coordinator runs itself,
/// which it returns. `Err` if a worker's thread couldn't be made, as when memory runs out:
/// then the threads made end at once.
fn crew<'c, 's, 'scope>(
    s: &'scope Scope<'scope, '_>,
    shared: &'c Shared<'s>,
) -> Result<Option<Worker<'c, 's>>, String>
where
    'c: 'scope,
{
    if threads::inline(shared.workers) {
        return Ok(Some(Worker::new(shared, 0)));
    }
    for w in 0..shared.workers {
        let made = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, move || worker(shared, w));
        if let Err(err) = made {
            shared.launch.open(false);
            return Err(format!(
                "{ENGINE_FAILED}: can't start worker {} of {}: {err}",
                w + 1,
                shared.workers
            ));
        }
    }
    shared.launch.open(true);
    Ok(None)
}

fn worker(shared: &Shared, w: usize) {
    if !shared.launch.wait() {
        return;
    }
    let mut me = Worker::new(shared, w);
    loop {
        shared.start.wait();
        if shared.done.load(Ordering::Acquire) {
            return;
        }
        let task = shared.task.lock().expect("the task").clone();
        let found = me.perform(shared, &task);
        shared.found.lock().expect("found").push(found);
        shared.leave();
        shared.end.wait();
    }
}

/// This worker's part in finding the initial states: the units of `init` it claims.
#[allow(clippy::too_many_arguments)]
fn find_initial<'c, 's>(
    shared: &'c Shared<'s>,
    heap: &mut Heap<'s>,
    writer: &mut crate::seen::Writer,
    walk: &mut Vm<'c, 's>,
    checks: &mut Vm<'_, 's>,
    keys: &mut Keys,
    found: &mut Found,
) {
    let (compiled, seen, cut) = (shared.compiled, shared.seen, &shared.init.cut);
    walk.split = Some(Splitter::new(&shared.init.next, cut, shared.workers));
    let mut emitted = 0u64;
    let result = walk.run(heap, &compiled.init, &[], &mut |heap, state, emit| {
        emitted += 1;
        if emitted.is_multiple_of(64) && shared.needs_growth() {
            shared.grow.requested.store(true, Ordering::Release);
        }
        if shared.grow.requested.load(Ordering::Acquire) {
            shared.park();
        }
        if let Some(overflow) = emit.overflow {
            let in_model = checks
                .with_overflow(Src::Cur, overflow, |vm| {
                    failing(vm, heap, &compiled.constraints, state, None, Fields::ALL)
                })?
                .is_none();
            found.event = Some((emit.pos, overflowing(shared, heap, state, overflow, in_model)));
            cut.fetch_min(emit.pos >> 32, Ordering::Relaxed);
            return Ok(false);
        }
        let in_model =
            failing(checks, heap, &compiled.constraints, state, None, Fields::ALL)?.is_none();
        if !in_model {
            // RFD0001, as TLC: a state the constraints exclude is still checked.
            if let Some(violation) = violated(checks, heap, compiled, state, None, Fields::ALL)? {
                let fields = shared.fields(heap.store, state);
                found.event = Some((emit.pos, Problem::Invariant(violation, fields)));
                cut.fetch_min(emit.pos >> 32, Ordering::Relaxed);
                return Ok(false);
            }
            return Ok(true);
        }
        let words = as_u32(keys.entry(compiled, heap, state));
        match writer.put(words, emit.pos) {
            Inserted::New(id) => {
                found.new.push(id);
                let checked = violated(checks, heap, compiled, state, None, Fields::ALL);
                if !matches!(checked, Ok(None)) {
                    found.violations.push((id, checked.map(|v| v.expect("a violation"))));
                    // Under a symmetry, a state found later may replace this one.
                    if compiled.symmetry.is_none() {
                        cut.fetch_min(emit.pos >> 32, Ordering::Relaxed);
                        return Ok(false);
                    }
                }
            }
            Inserted::Seen(id) => {
                if seen.lower_mark(id, emit.pos) && compiled.symmetry.is_some() {
                    found.kept.push((id, emit.pos, state.to_vec()));
                }
            }
        }
        Ok(true)
    });
    let split = walk.split.take().expect("the splitter");
    if let Err(err) = result {
        let pos = split.stop_position();
        found.event = Some((pos, Problem::Error(err)));
        cut.fetch_min(pos >> 32, Ordering::Relaxed);
    }
    found.units = split.units;
}

#[allow(clippy::too_many_arguments)]
/// Has the workers run `job`, and returns the first error.
fn run_live<'c, 's>(
    shared: &'c Shared<'s>,
    crew: Option<&mut Worker<'c, 's>>,
    eval: &Arc<live::Eval>,
    ids: &Arc<[StateId]>,
    job: live::Job,
) -> Option<Error> {
    let task = Arc::new(LiveTask { eval: eval.clone(), job, ids: ids.clone() });
    shared.run_task(Task::Live(task.clone()), crew);
    if shared.needs_growth() {
        // SAFETY: the workers wait at the start barrier.
        unsafe { shared.grow_tables() };
    }
    shared.grow.requested.store(false, Ordering::Release);
    let found = std::mem::take(&mut *shared.found.lock().expect("found"));
    // A worker that panicked.
    if let Some((_, Problem::Error(err))) = found.into_iter().find_map(|f| f.event) {
        return Some(err);
    }
    task.job.error()
}

/// Evaluates the liveness check's predicates on the units this worker claims.
fn evaluate_live<'s>(
    shared: &Shared<'s>,
    task: &LiveTask,
    heap: &mut Heap<'s>,
    vm: &mut Vm<'_, 's>,
) {
    let (seen, vars) = (shared.seen, shared.compiled.vars);
    let ids = &task.ids;
    let mut bits = live::LocalBits::new(&task.eval);
    let mut scratch = [Vec::new(), Vec::new()];
    while let Some(units) = task.job.claim(&task.eval) {
        for i in units {
            if shared.grow.requested.load(Ordering::Acquire) {
                shared.park();
            }
            // SAFETY: every id here came from this set, and no one grows it until this worker
            // parks, after the unit.
            let words = |n: u32, out: &mut Vec<Word>| {
                let id = ids[n as usize];
                out.clear();
                out.resize(seen.width() / 2, Word::FALSE);
                // SAFETY: a Word is a u64, two u32s; the id came from this set.
                unsafe {
                    let words = std::slice::from_raw_parts_mut(
                        out.as_mut_ptr().cast::<u32>(),
                        seen.width(),
                    );
                    seen.state_into(id, words);
                }
                out.truncate(vars);
            };
            let params = &shared.compiled.params;
            task.job.run(i, &task.eval, params, vm, heap, &words, &mut scratch, &mut bits);
            if i % 16 == 0 && shared.needs_growth() {
                shared.grow.requested.store(true, Ordering::Release);
            }
        }
        bits.flush(&task.eval);
    }
}

/// The most successors a worker finds before it looks them up in the seen set.
const BATCH: usize = 16;

/// Successors of one state found but not yet looked at, in the order they were found: each
/// one's seen-set entry, its position among them, and its key's hash. Looking up several
/// together lets their slots load from memory while the others are found: the seen set is
/// large, and a state's slot is anywhere in it.
struct Batch {
    /// Words of an entry: the state, and under a symmetry then its key.
    width: usize,
    entries: Vec<Word>,
    /// When the seen set packs its states, each one's packed entry, of `key_words` words.
    keys: Vec<u64>,
    key_words: usize,
    found: Vec<(u32, EntryHash)>,
}

impl Batch {
    fn new(width: usize, key_words: usize) -> Self {
        let entries = Vec::with_capacity(BATCH * width);
        let keys = Vec::with_capacity(BATCH * key_words);
        Batch { width, entries, keys, key_words, found: Vec::with_capacity(BATCH) }
    }

    /// Adds the successor `entry`, the `at`th of the stored state `parent`, whose words are
    /// `cur`, and returns its hash in `seen`.
    ///
    /// # Safety
    ///
    /// `parent` came from `seen`.
    unsafe fn push(
        &mut self,
        seen: &SeenSet,
        at: u32,
        entry: &[Word],
        parent: StateId,
        cur: &[Word],
    ) -> EntryHash {
        debug_assert_eq!(entry.len(), self.width);
        let state = as_u32(entry);
        // A packed set's entry is its state alone (there is no symmetry), of `cur`'s width.
        // SAFETY: the caller's guarantee.
        let key = unsafe { seen.key_near(state, parent, as_u32(cur), &mut self.keys) };
        let hash = seen.hash(key, state);
        self.entries.extend_from_slice(entry);
        self.found.push((at, hash));
        hash
    }

    /// The `i`th successor's seen-set entry.
    fn key(&self, i: usize) -> &[u32] {
        if self.key_words == 0 {
            return as_u32(&self.entries[i * self.width..(i + 1) * self.width]);
        }
        let key = &self.keys[i * self.key_words..(i + 1) * self.key_words];
        // SAFETY: a u64 is two u32s.
        unsafe { std::slice::from_raw_parts(key.as_ptr().cast::<u32>(), 2 * key.len()) }
    }

    fn is_full(&self) -> bool {
        self.found.len() == BATCH
    }

    fn clear(&mut self) {
        self.entries.clear();
        self.keys.clear();
        self.found.clear();
    }
}

/// Why the search of a state's successors stopped: a problem at a position among them, or
/// none when a new state violates a check, which is recorded with the state.
struct Stop {
    event: Option<(u32, Problem)>,
}

/// What a successor's look says.
enum Flow {
    Go,
    Stop,
    Problem(Problem),
}

/// The problem of an error while finding or checking a state's successors.
fn successor_error(err: Error) -> Problem {
    let message = format!("computing the successors of a state: {}", err.message);
    Problem::Error(Error { message, ..err })
}

/// What a worker looks at the successors of frontier state `p`, `cur`, with.
struct Look<'a, 'w, 'c, 's> {
    shared: &'a Shared<'s>,
    level: &'a Level,
    p: usize,
    cur: &'a [Word],
    writer: &'a mut crate::seen::Writer<'w>,
    checks: &'a mut Vm<'c, 's>,
    keys: &'a mut Keys,
    found: &'a mut Found,
}

impl<'s> Look<'_, '_, '_, 's> {
    /// Looks at the batch's successors in order, until one stops the search, and empties it.
    fn flush(&mut self, heap: &mut Heap<'s>, batch: &mut Batch) -> Option<Stop> {
        let mut stop = None;
        // Their slots were prefetched as they were found; now the entries those name, so
        // that comparing them, for the many seen before, overlaps too.
        for &(_, hash) in &batch.found {
            self.shared.seen.prefetch_entry(hash);
        }
        for (i, &(at, hash)) in batch.found.iter().enumerate() {
            let entry = &batch.entries[i * batch.width..(i + 1) * batch.width];
            let event = match self.look(heap, at, entry, batch.key(i), hash) {
                Ok(Flow::Go) => continue,
                Ok(Flow::Stop) => None,
                Ok(Flow::Problem(problem)) => Some((at, problem)),
                // As an error finding the successors after this one.
                Err(err) => Some((at + 1, successor_error(err))),
            };
            stop = Some(Stop { event });
            break;
        }
        batch.clear();
        stop
    }

    /// Checks the successor of seen-set entry `entry`, the `at`th of the state, and adds it
    /// to the seen set if the constraints let it in. `key` is what the seen set stores of it,
    /// and `hash` its hash there.
    fn look(
        &mut self,
        heap: &mut Heap<'s>,
        at: u32,
        entry: &[Word],
        key: &[u32],
        hash: EntryHash,
    ) -> Result<Flow, Error> {
        let (shared, level, p, cur) = (self.shared, self.level, self.p, self.cur);
        let (compiled, seen) = (shared.compiled, shared.seen);
        let succ = &entry[..compiled.vars];
        let checks = &mut *self.checks;
        // Worked out only for the checks that need it: most successors are seen.
        let changed = std::cell::OnceCell::new();
        let changed = || *changed.get_or_init(|| changes(compiled, succ, Some(cur)));
        // A state already seen held the constraints, without an error, when it was stored,
        // and they read only the state: most successors are seen, so this saves running them.
        // Under a symmetry the state stored is a renaming of this one, which may not hold
        // them.
        let known = (compiled.symmetry.is_none() && !compiled.constraints.is_empty())
            .then(|| seen.find_key(key, as_u32(entry), hash))
            .flatten();
        let in_model = (known.is_some()
            || failing(checks, heap, &compiled.constraints, succ, None, changed())?.is_none())
            && failing(checks, heap, &compiled.step_constraints, cur, Some(succ), Fields::ALL)?
                .is_none();
        // RFD0001, as TLC: a successor the constraints exclude is checked, and so is the step
        // to it, below, but it isn't counted or explored.
        if !in_model
            && let Some(violation) = violated(checks, heap, compiled, succ, Some(cur), changed())?
        {
            let fields = shared.fields(heap.store, succ);
            return Ok(Flow::Problem(Problem::Invariant(violation, fields)));
        }
        if in_model {
            let pos = ((p as u64) << SUCC_BITS) | u64::from(at);
            let found = &mut *self.found;
            let inserted = match known {
                Some(id) => Inserted::Seen(id),
                None => self.writer.insert_key(key, as_u32(entry), hash, pos),
            };
            match inserted {
                Inserted::New(id) => {
                    found.new.push(id);
                    if shared.record {
                        found.steps.push((level.frontier[p], id));
                    }
                    let checked = violated(checks, heap, compiled, succ, Some(cur), changed());
                    if !matches!(checked, Ok(None)) {
                        found.violations.push((id, checked.map(|v| v.expect("a violation"))));
                        // Under a symmetry, a state found later in the level may replace this
                        // one, so the level goes on.
                        if compiled.symmetry.is_none() {
                            level.cut.fetch_min(p, Ordering::Relaxed);
                            // Nothing after it in this state's successors comes first.
                            return Ok(Flow::Stop);
                        }
                    }
                }
                Inserted::Seen(id) => {
                    if id.index() >= level.watermarks[id.worker()]
                        && seen.lower_mark(id, pos)
                        && compiled.symmetry.is_some()
                    {
                        found.kept.push((id, pos, succ.to_vec()));
                    }
                    if shared.record {
                        found.steps.push((level.frontier[p], id));
                    }
                }
            }
        }
        // A state that violates a step property still counts as found, and a step that
        // doesn't change the state satisfies every step property (RFD0001).
        if !compiled.step_properties.is_empty()
            && succ != cur
            && let Some(name) =
                failing(checks, heap, &compiled.step_properties, cur, Some(succ), Fields::ALL)?
        {
            return Ok(Flow::Problem(Problem::StepProperty(name, succ.to_vec())));
        }
        Ok(Flow::Go)
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_level<'s>(
    shared: &Shared<'s>,
    level: &Level,
    heap: &mut Heap<'s>,
    writer: &mut crate::seen::Writer,
    walk: &mut Vm<'_, 's>,
    checks: &mut Vm<'_, 's>,
    keys: &mut Keys,
    found: &mut Found,
) {
    let (compiled, seen) = (shared.compiled, shared.seen);
    let vars = compiled.vars;
    let n = level.frontier.len();
    // Under a symmetry, an entry is the state and then its key, of the same width.
    let width = if compiled.symmetry.is_some() { 2 * vars } else { vars };
    let batch = &mut Batch::new(width, seen.key_words());
    // The state being expanded, unpacked, when the seen set packs its states.
    let mut unpacked = vec![Word::FALSE; seen.width() / 2];
    let mut por_succs: Vec<Vec<Word>> = Vec::new();
    loop {
        let start = level.claim.fetch_add(CLAIM, Ordering::Relaxed);
        if start >= n || start > level.cut.load(Ordering::Relaxed) {
            return;
        }
        for p in start..(start + CLAIM).min(n) {
            if p > level.cut.load(Ordering::Relaxed) {
                return;
            }
            if shared.grow.requested.load(Ordering::Acquire) {
                shared.park();
            }
            // SAFETY: frontier ids came from this set.
            let id = level.frontier[p];
            // SAFETY: a Word is a u64, two u32s; frontier ids came from this set.
            let cur: &[Word] = unsafe {
                let buf = std::slice::from_raw_parts_mut(
                    unpacked.as_mut_ptr().cast::<u32>(),
                    2 * unpacked.len(),
                );
                &as_words(seen.state_in(id, buf))[..vars]
            };
            let mut look = Look { shared, level, p, cur, writer, checks, keys, found };
            let mut k = 0u64;
            let mut stop = None;
            let result = if !compiled.por_candidates.is_empty()
                && try_por_ample(shared, cur, heap, walk, &mut look, &mut por_succs)
            {
                for succ in &por_succs {
                    let at = k as u32;
                    k += 1;
                    let entry = look.keys.entry(compiled, heap, succ);
                    // SAFETY: frontier ids came from this set.
                    let hash = unsafe { batch.push(seen, at, entry, id, cur) };
                    seen.prefetch(hash);
                    if batch.is_full() {
                        stop = look.flush(heap, batch);
                        if stop.is_some() {
                            break;
                        }
                    }
                }
                Ok(true)
            } else {
                walk.run(heap, &compiled.next, cur, &mut |heap, succ, emitted| {
                    let Ok(at) = u32::try_from(k) else {
                        return Err(Error::new(format!(
                            "a state produced more than {} successors",
                            u32::MAX
                        )));
                    };
                    k += 1;
                    if let Some(firsts) = &shared.firsts
                        && (succ == cur
                            || emitted.overflow.is_some()
                            || constrained_in(look.checks, heap, compiled, cur, succ)?)
                    {
                        // A step the constraints exclude is no witness: coverage is of the
                        // behaviors the search explores. A stutter is its parent, already in.
                        let action = compiled.code.sites[emitted.site as usize].action as usize;
                        firsts.saw(action, level.index, ((p as u64) << SUCC_BITS) | u64::from(at));
                    }
                    if let Some(overflow) = emitted.overflow {
                        // The successors before it come first.
                        stop = look.flush(heap, batch);
                        if stop.is_some() {
                            return Ok(false);
                        }
                        let checks = &mut *look.checks;
                        // RFD0001's order still holds: the constraints, then the state's types.
                        let in_model = checks
                            .with_overflow(Src::Cur, overflow, |vm| {
                                failing(vm, heap, &compiled.constraints, succ, None, Fields::ALL)
                            })?
                            .is_none()
                            && checks
                                .with_overflow(Src::Next, overflow, |vm| {
                                    let checks = &compiled.step_constraints;
                                    failing(vm, heap, checks, cur, Some(succ), Fields::ALL)
                                })?
                                .is_none();
                        let problem = overflowing(shared, heap, succ, overflow, in_model);
                        stop = Some(Stop { event: Some((at, problem)) });
                        return Ok(false);
                    }
                    // A stutter is its parent, which is seen, held the constraints and the
                    // invariants when it was stored, and satisfies every step property, so only
                    // its count is kept. A step constraint that excludes it only re-checks the
                    // parent (RFD0001). Without this, `--cover guards`' goal steps, which are all
                    // stutters, would each hash and probe the seen set.
                    if !shared.record && succ == cur {
                        return Ok(true);
                    }
                    // Its slot starts loading now, and the batch looks it up after more
                    // successors are found.
                    let entry = look.keys.entry(compiled, heap, succ);
                    // SAFETY: frontier ids came from this set.
                    let hash = unsafe { batch.push(seen, at, entry, id, cur) };
                    seen.prefetch(hash);
                    if batch.is_full() {
                        stop = look.flush(heap, batch);
                        if stop.is_none() {
                            // P1-T: a single state can emit > 2^20 successors; check & park between
                            // flushed batches (all inserted entries are published and arenas never
                            // move across table growth).
                            if shared.needs_growth() {
                                shared.grow.requested.store(true, Ordering::Release);
                            }
                            if shared.grow.requested.load(Ordering::Acquire) {
                                shared.park();
                            }
                        }
                    }
                    Ok(stop.is_none())
                })
            };
            let stop = match (stop, result) {
                (Some(stop), _) => Some(stop),
                // The successors found before the error come first.
                (None, Err(err)) => look.flush(heap, batch).or(Some(Stop {
                    event: Some((k.min(u64::from(u32::MAX)) as u32, successor_error(err))),
                })),
                (None, Ok(_)) => look.flush(heap, batch).or_else(|| {
                    if k != 0 || !compiled.deadlock {
                        return None;
                    }
                    let Some(terminal) = &compiled.terminal else {
                        return Some(Stop { event: Some((0, Problem::Deadlock)) });
                    };
                    match look
                        .checks
                        .holds(heap, &terminal.entry, cur, None)
                        .map_err(|e| e.context(&terminal.name))
                    {
                        Ok(true) => None,
                        Ok(false) => Some(Stop { event: Some((0, Problem::Deadlock)) }),
                        Err(err) => Some(Stop { event: Some((0, Problem::Error(err))) }),
                    }
                }),
            };
            // The successors found, some maybe after a stop: a report counts those of the
            // state it stops at by the stop's position, and only sums the states' before.
            level.counts[p].store(k, Ordering::Relaxed);
            let event = stop.and_then(|stop| stop.event);
            if let Some((at, problem)) = event {
                let pos = ((p as u64) << SUCC_BITS) | u64::from(at);
                if found.event.as_ref().is_none_or(|(old, _)| pos < *old) {
                    found.event = Some((pos, problem));
                }
                level.cut.fetch_min(p, Ordering::Relaxed);
            }
            if shared.needs_growth() {
                shared.grow.requested.store(true, Ordering::Relaxed);
            }
        }
    }
}

#[cfg(test)]
mod hint_tests {
    use super::{FIRST_LOG2, MAX_HINTED_LOG2, first_seen_log2};

    #[test]
    fn a_hint_starts_the_seen_set_at_most_half_full() {
        assert_eq!(first_seen_log2(None), FIRST_LOG2);
        assert_eq!(first_seen_log2(Some(10)), FIRST_LOG2, "never below the default");
        // 7,866,982 states (Boulanger) need 2^24 slots to stay at most half full.
        assert_eq!(first_seen_log2(Some(7_866_982)), 24);
        assert_eq!(first_seen_log2(Some(1 << 23)), 24, "exactly half full is room enough");
        assert_eq!(first_seen_log2(Some(u64::MAX)), MAX_HINTED_LOG2);
    }
}

#[cfg(test)]
mod grow_failure_tests {
    use std::{sync::mpsc, time::Duration};

    use crate::{Options, Outcome, threads::tests::FAIL_GROW};

    /// Level 2 has 200 × 4,000 states, more than half the seen set a search starts with, so
    /// the workers grow it in the middle of the level.
    const WIDE: &str = "
        struct State { a: Int, b: Int }
        impl State {
            action init() -> State { State { a: 0, b: 0 } }
            action next(self) -> State {
                if self.a == 0 {
                    any v in 1..201 { Self { ..self, a: v } }
                } else if self.b == 0 {
                    any u in 1..4001 { Self { ..self, b: u } }
                } else {
                    self
                }
            }
        }
        model m { init = State::init; next = State::next; }
    ";

    /// The outcome of checking `WIDE` with `workers` workers when every grow fails, or `None`
    /// if the check doesn't end within a minute.
    fn check_failing_grows(workers: usize) -> Option<Outcome> {
        let program = spock_types::load("wide.spock", WIDE, Some("m")).expect("the spec loads");
        let (send, receive) = mpsc::channel();
        std::thread::spawn(move || {
            FAIL_GROW.set(true);
            let options =
                Options { workers, progress: false, max_distinct: None, ..Options::default() };
            let _ = send.send(crate::check(&program, &options).outcome);
        });
        receive.recv_timeout(Duration::from_secs(60)).ok()
    }

    #[test]
    fn a_grow_that_fails_ends_the_check_with_why() {
        for workers in [1, 2, 4] {
            for _ in 0..3 {
                let outcome = check_failing_grows(workers)
                    .unwrap_or_else(|| panic!("the check hangs with {workers} workers"));
                let Outcome::Error { message, .. } = &outcome else {
                    panic!("{workers} workers: expected an error, got {outcome:?}");
                };
                assert!(
                    message.contains("out of memory"),
                    "{workers} workers: the error names the cause: {message}"
                );
            }
        }
    }

    #[test]
    fn growing_still_works() {
        let program = spock_types::load("wide.spock", WIDE, Some("m")).expect("the spec loads");
        let options =
            Options { workers: 4, progress: false, max_distinct: None, ..Options::default() };
        let report = crate::check(&program, &options);
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!(report.distinct, 1 + 200 + 200 * 4000);
    }
}

/// Tries each compiled static ample-set candidate at `cur`. Returns `true` (with `out` populated)
/// iff a candidate satisfies C0 (non-empty in-model successors), C1 (`guard_disabled` has no
/// successors or errors), C2 (verified statically), and C3-BFS (every successor is strictly new
/// and not already in `seen`). Otherwise returns `false`, triggering full expansion of `next`.
fn try_por_ample<'s>(
    shared: &Shared<'s>,
    cur: &[Word],
    heap: &mut Heap<'s>,
    walk: &mut Vm<'_, 's>,
    look: &mut Look<'_, '_, '_, 's>,
    out: &mut Vec<Vec<Word>>,
) -> bool {
    const MAX_AMPLE_SUCCS: usize = 64;
    let compiled = shared.compiled;
    let seen = shared.seen;
    for cand in &compiled.por_candidates {
        // C1 dynamic guard: every dependent / enabling arm in B must be disabled at `cur`.
        if let Some(guard) = cand.guard_disabled {
            let mut any_enabled = false;
            let res = walk.run(heap, &guard, cur, &mut |_heap, _succ, _emitted| {
                any_enabled = true;
                Ok(false)
            });
            if res.is_err() || any_enabled {
                continue;
            }
        }

        // Collect ample successors while verifying C0 + C3-BFS + no errors/overflows/constraints.
        out.clear();
        let mut ok = true;
        let res = walk.run(heap, &cand.ample, cur, &mut |heap, succ, emitted| {
            if emitted.overflow.is_some() || out.len() >= MAX_AMPLE_SUCCS || succ == cur {
                ok = false;
                return Ok(false);
            }
            if !compiled.constraints.is_empty() {
                match failing(look.checks, heap, &compiled.constraints, succ, None, Fields::ALL) {
                    Ok(None) => {}
                    _ => {
                        ok = false;
                        return Ok(false);
                    }
                }
            }
            let entry = look.keys.entry(compiled, heap, succ);
            if seen.find(as_u32(entry)).is_some() {
                // C3-BFS proviso: hits an existing state (potential cycle) -> fall back.
                ok = false;
                return Ok(false);
            }
            out.push(succ.to_vec());
            Ok(true)
        });
        if res.is_ok() && ok && !out.is_empty() {
            return true;
        }
    }
    false
}
