//! Automatic inductive invariant proofs via SMT (RFD0009, Slice 2–3).
//!
//! Splits initiation (`Init => Ind`), consecution (`Ind /\ Next => Ind'`, per `(action, conjunct)`),
//! safety (`Ind => Invariants`), and step properties (`Ind /\ Next => StepProperties`) into
//! independent small SMT-LIB2 queries executed in parallel with `rayon`, decoding any `sat`
//! response into a concrete two-state counterexample to induction (CTI).
//!
//! A model with `constraints` or `step_constraints` is proved as the constrained system (F0017
//! §5): `C` is assumed of every pre-state and of the initial states `Ind` is established on, and
//! consecution is over the steps into the model, `Next /\ C(s')`. What `spock check` also checks
//! of a state the constraints exclude is a separate obligation: its declared invariants, the
//! properties of the step into it, and that the constraints evaluate on it. Integers are
//! checked 64-bit, so each `+`, `-`, `*`, unary `-` and partial sum owes a bounds VC, reported
//! as an `integer overflow` well-definedness obligation at the state it is evaluated in.

use crate::source::Source;
use std::{
    iter,
    path::PathBuf,
    time::{Duration, Instant},
};

use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use spock_ir::{ActionId, Program, Span};

use crate::{
    cache::VcCache,
    decode::{DecodedState, decode_state_with_card},
    encode::{Branch, Encoded, EvalCheck, NamedPred, Skolem, encode_for},
    evidence::ObligationKind,
    progress::{
        ObligationId, ObligationOutcome, ObligationPlan, ObligationScope, ProofSource,
        ProveObserver, ProvePhase, ProveProgress, Silent,
    },
    sexp::{Sexp, parse_one},
    solver::{CheckSat, Session, Solver},
};

mod liveness;
mod nonvacuity;

pub use liveness::{Agree, LivenessReport, SubAction};

/// Options for [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveOptions {
    pub solver: Solver,
    /// Per-obligation solver timeout.
    pub timeout: Duration,
    /// Maximum parallel solver workers (0 = rayon default).
    pub workers: usize,
    /// Check assumptions and initial-state existence for every admitted valuation.
    pub check_vacuity: bool,
    /// Record SMT-LIB2 transcripts for debugging (`--dump-smt`).
    pub dump_smt: bool,
    /// Disable the on-disk per-VC proof cache (`--no-cache`).
    pub no_cache: bool,
    /// Override the base cache directory (`--cache-dir`; VCs live under `<dir>/smt`).
    pub cache_dir: Option<PathBuf>,
}

impl Default for ProveOptions {
    fn default() -> Self {
        ProveOptions {
            solver: Solver::Z3,
            timeout: Duration::from_secs(10),
            workers: 0,
            check_vacuity: true,
            dump_smt: false,
            no_cache: false,
            cache_dir: None,
        }
    }
}

/// A concrete counterexample to induction (or to initiation / safety implication).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cti {
    /// Pre-state (satisfying `Ind`), None for initiation obligations.
    pub pre: Option<DecodedState>,
    /// Post-state (or initial state for initiation), with action + args when a step ran.
    pub post: Option<DecodedState>,
}

/// A failed proof obligation with its decoded counterexample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Failure {
    pub kind: ObligationKind,
    /// Human-readable obligation label, e.g. `State::rm_prepare preserves State::inv#2`.
    pub label: String,
    pub action: Option<ActionId>,
    pub target: String,
    pub cti: Cti,
    pub smt: Option<String>,
}

/// An obligation the solver could not decide (`unknown` or timeout).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnknownObligation {
    pub kind: ObligationKind,
    pub label: String,
    pub reason: String,
    pub smt: Option<String>,
}

/// Summary outcome of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProveOutcome {
    /// Every obligation was proved (`unsat`), and assumptions (if checked) are satisfiable.
    Proved,
    /// One or more obligations failed (`sat`) with concrete counterexamples.
    Failed { failures: Vec<Failure> },
    /// No obligation failed, but one or more returned `unknown` or timed out.
    Unknown { unknowns: Vec<UnknownObligation> },
    /// Encoding or solver error.
    Error { message: String, span: Option<Span> },
}

impl ProveOutcome {
    /// Exit code matching RFD0009 (0 proved, 10 contradictory assumptions or empty init, 12 invariant or
    /// inductive step failed, 13 step property failed, 15 unknown, 150 error).
    pub fn exit_code(&self) -> i32 {
        match self {
            ProveOutcome::Proved => 0,
            ProveOutcome::Failed { failures } => {
                if failures.iter().any(|f| {
                    matches!(f.kind, ObligationKind::Vacuity | ObligationKind::InitNonEmpty)
                }) {
                    10
                } else if failures.iter().all(|f| {
                    matches!(f.kind, ObligationKind::StepProperty | ObligationKind::InitProperty)
                }) {
                    13
                } else {
                    12
                }
            }
            ProveOutcome::Unknown { .. } => 15,
            ProveOutcome::Error { .. } => 150,
        }
    }
}

/// Full report of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReport {
    pub obligations: usize,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    /// All unknown obligations (preserved even when `outcome` is `Failed`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unknowns: Vec<UnknownObligation>,
    /// Map fields automatically proved total on their key types and added to `TypeOK`.
    pub proved_total_maps: Vec<String>,
    /// For a model with `rankings` (F0017 §7): what they certify, and machine closure.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub liveness: Option<Box<LivenessReport>>,
    pub elapsed: Duration,
    pub outcome: ProveOutcome,
}

/// What ends the label of an obligation about a state the constraints exclude.
const EXCLUDED_INITIAL: &str = " at an initial state the constraints exclude";
const EXCLUDED_SUCCESSOR: &str = " at a successor the constraints exclude";

enum VcResult {
    Proved(ProofSource),
    Failed(Failure),
    Unknown(UnknownObligation),
    Error(String),
}

impl VcResult {
    /// The verdict this result reports as an obligation's live progress.
    fn progress_outcome(&self) -> ObligationOutcome {
        match self {
            VcResult::Proved(source) => ObligationOutcome::Proved(*source),
            VcResult::Failed(_) => ObligationOutcome::Failed,
            VcResult::Unknown(u) => ObligationOutcome::Unknown { reason: u.reason.clone() },
            VcResult::Error(message) => ObligationOutcome::Error { message: message.clone() },
        }
    }
}

struct VcTask {
    kind: ObligationKind,
    label: String,
    action: Option<ActionId>,
    target: String,
    /// Optional stronger queries (short-circuit-free and/or without `wd(Ind)(s_cur)` hypotheses)
    /// tried in order first; if any is `Unsat`, `body` is guaranteed `Unsat`.
    fast_bodies: Vec<String>,
    /// `body` without its hypothesis that the constraints hold of the successor: a stronger
    /// query, run first for one restart slice. `Unsat` proves the obligation; any other answer
    /// says nothing, since a successor the constraints exclude owes less.
    relaxed: Option<String>,
    /// Assertions and declarations specific to this obligation (after `preamble` + assumptions).
    body: String,
    /// Whether `s_cur` is declared (pre-state) and `s_next` is declared (post-state).
    has_pre: bool,
    has_post: bool,
    step_args: Vec<(String, spock_ir::Ty, String)>,
    /// True when this obligation is an evaluation check inside an unordered short-circuiting
    /// quantifier/choose. A `Sat` counterexample degrades to `Unknown` ("evaluation order").
    uncertain_order: bool,
}

/// Proves the safety invariants, step properties, and initial properties of `program`'s model
/// by induction using an external SMT solver.
pub fn prove(program: &Program, options: &ProveOptions) -> ProveReport {
    prove_with_progress(program, options, &Silent)
}

/// [`prove`], reporting live progress to `observer`: phases, the obligation plan once it is
/// built, and each obligation's start and outcome (see [`crate::ProveEvent`]). The report is the
/// one [`prove`] returns, and every event is delivered before this returns.
pub fn prove_with_progress(
    program: &Program,
    options: &ProveOptions,
    observer: &dyn ProveObserver,
) -> ProveReport {
    crate::stack::on_big_stack(|| {
        let program = &*crate::commit::erase_committed_ops(program);
        let try_epr = !options.dump_smt
            && !program.has_ops()
            && (!options.check_vacuity || crate::epr::init_trivially_nonempty(program));
        let flat = spock_ir::sroa::flatten_opaque_fields(program);
        let active = flat.as_ref().map_or(program, |f| &f.program);
        let mut report = prove_here(active, try_epr, options, &ProveProgress::new(observer));
        if let Some(f) = &flat
            && let ProveOutcome::Failed { failures } = &mut report.outcome
        {
            for failure in failures {
                if let Some(pre) = &mut failure.cti.pre {
                    pre.fields = f.unflatten.unflatten_fields(&pre.fields);
                }
                if let Some(post) = &mut failure.cti.post {
                    post.fields = f.unflatten.unflatten_fields(&post.fields);
                }
            }
        }
        report
    })
}

/// [`prove_with_progress`], on this thread's stack.
fn prove_here(
    program: &Program,
    try_epr: bool,
    options: &ProveOptions,
    progress: &ProveProgress,
) -> ProveReport {
    let started = Instant::now();

    // 0. Fast path: pure-Rust in-process EPR + CDCL + RUP prover (microseconds, zero external
    //    solver). Falls back seamlessly to SMT-LIB2 for out-of-fragment specs or CTI decoding.
    if !options.dump_smt {
        progress.phase(ProvePhase::Epr);
    }
    let coi_for_epr = if try_epr { spock_ir::coi::project_dead_fields(program) } else { None };
    let epr_program = coi_for_epr.as_ref().map_or(program, |c| &c.program);
    // A program that still has operations has commit obligations, which the encoder checks.
    if try_epr
        && let crate::epr::EprStatus::Proved { obligations, proved_total_maps } =
            crate::epr::try_prove(epr_program, options.check_vacuity)
    {
        progress.epr_proved(obligations);
        return ProveReport {
            obligations,
            proved: obligations,
            failed: 0,
            unknown: 0,
            unknowns: Vec::new(),
            proved_total_maps,
            liveness: None,
            elapsed: started.elapsed(),
            outcome: ProveOutcome::Proved,
        };
    }

    // 0.25. When COI projected dead fields (such as unused `#field` ghost fields), try proving
    //       the projected program directly so Z3/cvc5 never encodes dead ghost state. If the
    //       proof succeeds, COI bisimulation guarantees validity on the full program; on CTI or
    //       Unknown, fall through to the unprojected program so decoded traces show all fields.
    if let Some(coi) = &coi_for_epr {
        let silent = ProveProgress::new(&Silent);
        let projected_report = prove_smt_body(
            &coi.program,
            options,
            &silent,
            started,
            rayon::ThreadPoolBuilder::build,
        );
        if projected_report.outcome == ProveOutcome::Proved {
            return projected_report;
        }
    }

    prove_smt_body(program, options, progress, started, rayon::ThreadPoolBuilder::build)
}

type BuildPool =
    fn(rayon::ThreadPoolBuilder) -> Result<rayon::ThreadPool, rayon::ThreadPoolBuildError>;

fn prove_smt_body(
    program: &Program,
    options: &ProveOptions,
    progress: &ProveProgress,
    started: Instant,
    build_pool: BuildPool,
) -> ProveReport {
    progress.phase(ProvePhase::Encoding);
    let enc = match encode_for(program, options.solver) {
        Ok(enc) => enc,
        Err(err) => {
            return ProveReport {
                obligations: 0,
                proved: 0,
                failed: 0,
                unknown: 0,
                unknowns: Vec::new(),
                proved_total_maps: Vec::new(),
                liveness: None,
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message: err.message, span: err.span },
            };
        }
    };

    // 0.5. Verify every bound constant evaluates cleanly and stays inside its declared type
    //      (exit 150 on failure, matching `spock_engine`).
    if !enc.const_checks.is_empty() {
        progress.phase(ProvePhase::ConstantChecks);
        match Session::start(options.solver, options.timeout, options.dump_smt) {
            Ok(mut session) => match check_const_checks(&enc, options.solver, &mut session) {
                Ok(ConstCheckResult::AllOk) => {}
                Ok(ConstCheckResult::Failed { message, span }) => {
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: Some(span) },
                    };
                }
                Ok(ConstCheckResult::Unknown { name, reason }) => {
                    let u = UnknownObligation {
                        kind: ObligationKind::WellDefined,
                        label: format!("constant `{name}` check"),
                        reason,
                        smt: None,
                    };
                    return ProveReport {
                        obligations: 1,
                        proved: 0,
                        failed: 0,
                        unknown: 1,
                        unknowns: vec![u.clone()],
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Unknown { unknowns: vec![u] },
                    };
                }
                Err(message) => {
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: None },
                    };
                }
            },
            Err(message) => {
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    liveness: None,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    // 1. Nonvacuity is a prerequisite, like the constant checks above.
    let assumptions = assumptions_smt(&enc);
    let mut failures = Vec::new();
    if options.check_vacuity {
        progress.phase(ProvePhase::Vacuity);
        if let Some(mut report) = nonvacuity::check(&enc, &assumptions, options, started) {
            // NV0 asks whether a witness exists. It cannot show that computing the
            // candidates and testing their constraints was well-defined. Keep the
            // failed NV0 and check initiation before reporting an empty initial set.
            if let ProveOutcome::Failed { failures: found } = &mut report.outcome
                && let [failure] = found.as_slice()
                && failure.kind == ObligationKind::InitNonEmpty
            {
                failures.append(found);
            } else {
                return report;
            }
        }
    }
    let scope = if failures.is_empty() { Scope::Full } else { Scope::Initiation };

    let vc_cache = (!options.dump_smt && !options.no_cache)
        .then(|| {
            progress.phase(ProvePhase::CacheLoad);
            VcCache::open_with(
                options.no_cache,
                options.cache_dir.as_deref(),
                options.solver,
                !enc.abstract_sorts.is_empty(),
                &enc.preamble,
                &assumptions,
            )
        })
        .flatten();

    // 2. Automatically prove total-map domain invariants for `State` map fields (soundness:
    //    only kept if Z3 proves both `Init => dom_f` and `TypeOK /\ dom_f /\ Next => dom_f'`).
    let (proved_dom_fns, proved_total_maps) = if scope == Scope::Initiation {
        // No inductive domain facts are available when NV0 fails.
        (Vec::new(), Vec::new())
    } else {
        if !enc.total_map_candidates.is_empty() {
            progress.phase(ProvePhase::TotalMaps);
        }
        match prove_total_maps(&enc, &assumptions, vc_cache.as_ref(), options) {
            Ok(res) => res,
            Err(message) => {
                commit_cache(vc_cache.as_ref(), progress);
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    liveness: None,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    };

    // 3. Build proof obligations (with static frame/identity pruning).
    progress.phase(ProvePhase::Planning);
    let Plan { tasks, statically_proved, required } = build_tasks(&enc, &proved_dom_fns, scope);
    let retained = failures.len();
    let total = retained + required + statically_proved;
    progress.planned(ObligationPlan { statically_proved, queued: retained + tasks.len() });

    // 4. Execute remaining obligations in parallel.
    let results = match solve_tasks(
        &enc,
        &assumptions,
        vc_cache.as_ref(),
        QueuedObligations { retained: &failures, tasks: &tasks },
        options,
        progress,
        build_pool,
    ) {
        Ok(results) => results,
        Err(message) => {
            return ProveReport {
                obligations: total,
                proved: statically_proved,
                failed: failures.len(),
                unknown: 0,
                unknowns: Vec::new(),
                proved_total_maps,
                liveness: None,
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message, span: None },
            };
        }
    };

    commit_cache(vc_cache.as_ref(), progress);

    let mut proved = statically_proved;
    let mut unknowns = Vec::new();
    let mut results = results;
    // The tasks after the required ones are asked and reported; no verdict counts them.
    let agree: Vec<Option<bool>> = results
        .drain(required..)
        .map(|res| match res {
            VcResult::Proved(_) => Some(true),
            VcResult::Failed(_) => Some(false),
            VcResult::Unknown(_) | VcResult::Error(_) => None,
        })
        .collect();
    for res in results {
        match res {
            VcResult::Proved(_) => proved += 1,
            VcResult::Failed(f) => failures.push(f),
            VcResult::Unknown(u) => unknowns.push(u),
            VcResult::Error(message) => {
                return ProveReport {
                    obligations: total,
                    proved,
                    failed: failures.len(),
                    unknown: unknowns.len(),
                    unknowns,
                    proved_total_maps,
                    liveness: None,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    let failed = failures.len();
    let unknown = unknowns.len();
    let outcome = if !failures.is_empty() {
        ProveOutcome::Failed { failures }
    } else if !unknowns.is_empty() {
        ProveOutcome::Unknown { unknowns: unknowns.clone() }
    } else {
        ProveOutcome::Proved
    };
    let liveness = match scope {
        Scope::Full => {
            LivenessReport::of(&enc, outcome == ProveOutcome::Proved, &agree).map(Box::new)
        }
        Scope::Initiation => None,
    };

    ProveReport {
        obligations: total,
        proved,
        failed,
        unknown,
        unknowns,
        proved_total_maps,
        liveness,
        elapsed: started.elapsed(),
        outcome,
    }
}

/// The plan's queued entries, in ID order.
struct QueuedObligations<'a> {
    retained: &'a [Failure],
    tasks: &'a [VcTask],
}

/// Reports retained failures, then runs the remaining obligations in parallel. Each worker
/// reuses a warm solver session (non-incremental `(reset)` per VC) and can answer unchanged
/// proved VCs from the BLAKE3 cache. Results cover just the new queries in task order.
/// `Err` means the worker pool could not start.
fn solve_tasks(
    enc: &Encoded<'_>,
    assumptions: &str,
    vc_cache: Option<&VcCache>,
    QueuedObligations { retained, tasks }: QueuedObligations<'_>,
    options: &ProveOptions,
    progress: &ProveProgress,
    build_pool: BuildPool,
) -> Result<Vec<VcResult>, String> {
    progress.phase(ProvePhase::Solving);
    // NV0 was decided during vacuity. Report it before pool creation can fail,
    // without another solver call or CTI.
    for (index, failure) in retained.iter().enumerate() {
        progress
            .start(ObligationId::new(index), failure.kind, &failure.label)
            .finish(ObligationOutcome::Failed);
    }
    let run_all = || -> Vec<VcResult> {
        let query_id = |index| ObligationId::new(retained.len() + index);
        if options.dump_smt {
            tasks
                .par_iter()
                .enumerate()
                .map(|(index, task)| {
                    let scope = progress.start(query_id(index), task.kind, &task.label);
                    let res = run_task_fresh(enc, assumptions, task, options, &scope);
                    scope.finish(res.progress_outcome());
                    res
                })
                .collect()
        } else {
            tasks
                .par_iter()
                .enumerate()
                .map_init(
                    || Option::<Session>::None,
                    |slot, (index, task)| {
                        let scope = progress.start(query_id(index), task.kind, &task.label);
                        let res = run_task_pooled(
                            enc,
                            assumptions,
                            vc_cache,
                            slot,
                            task,
                            options,
                            &scope,
                        );
                        scope.finish(res.progress_outcome());
                        res
                    },
                )
                .collect()
        }
    };
    if cfg!(target_family = "wasm") {
        return Ok(run_all());
    }
    // Every obligation is encoded and decoded on a worker, so the workers get the big stack
    // too (P1-AA); `num_threads(0)` is rayon's default count.
    let builder = rayon::ThreadPoolBuilder::new()
        .num_threads(options.workers)
        .stack_size(crate::stack::STACK_BYTES);
    let pool = build_pool(builder).map_err(|e| e.to_string())?;
    Ok(pool.install(run_all))
}

/// Persists this run's cache hits and newly proved VCs, if the cache is open.
fn commit_cache(vc_cache: Option<&VcCache>, progress: &ProveProgress) {
    if let Some(cache) = vc_cache {
        progress.phase(ProvePhase::CacheCommit);
        cache.commit();
    }
}

fn assumptions_smt(enc: &Encoded<'_>) -> String {
    let mut out = Source::default();
    for (_, a) in &enc.assumptions {
        writeln!(out, "(assert {a})");
    }
    out.into_string()
}

/// Proves which `State` map fields are inductively total on their key type.
fn prove_total_maps(
    enc: &Encoded<'_>,
    assumptions: &str,
    cache: Option<&VcCache>,
    options: &ProveOptions,
) -> Result<(Vec<String>, Vec<String>), String> {
    if enc.total_map_candidates.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut active: Vec<(usize, String, String)> = enc
        .total_map_candidates
        .iter()
        .map(|(fi, name, fn_name)| (*fi, fn_name.clone(), name.clone()))
        .collect();
    let state_def_id = enc.program.state.0 as usize;
    let num_fields = state_field_count(enc.program);
    let branch_writes: Vec<Option<u64>> = enc
        .next_branches
        .iter()
        .map(|b| written_fields(&b.next, state_def_id, num_fields))
        .collect();
    let state_ty = enc.state_ty.index();
    let typeok = |s: &str| {
        if enc.state_typeok { format!("(typeok_{state_ty} {s})") } else { "true".to_owned() }
    };

    // Quick fixpoint: keep only candidates preserved by both `init` and all `next` branches.
    // Lazily spawns one warm solver process with `(reset)` only on the first cache miss.
    let tot_timeout = if options.timeout.is_zero() {
        Duration::from_secs(2)
    } else {
        options.timeout.min(Duration::from_secs(2))
    };
    let mut session: Option<Session> = None;

    let mut check_unsat = |q: &str| -> Result<bool, String> {
        let key = cache.map(|c| c.key(q));
        if let (Some(c), Some(k)) = (cache, key)
            && c.is_proved(k)
        {
            return Ok(true);
        }
        if session.is_none() {
            session = Some(Session::start(options.solver, tot_timeout, options.dump_smt)?);
        }
        let s = session.as_mut().expect("session initialized");
        s.reset()?;
        let sat = s
            .send(&enc.preamble)
            .and_then(|()| s.send(assumptions))
            .and_then(|()| s.send(q))
            .and_then(|()| s.check_sat());
        let (sat, _) = attach_transcript_on_err(
            crosscheck_abstract_unsat(enc, s, assumptions, q, sat, false),
            s,
        )?;
        if sat == CheckSat::Unsat {
            if let (Some(c), Some(k)) = (cache, key) {
                c.record_proved(k);
            }
            Ok(true)
        } else {
            Ok(false)
        }
    };

    loop {
        let mut keep = Vec::with_capacity(active.len());
        let mut dropped = false;
        for (field_idx, fn_name, field_name) in &active {
            // 1. Check `Init => fn_name(s_next)` for every init branch.
            let mut ok = true;
            for b in &enc.init_branches {
                let mut q = Source::default();
                for sk in &b.skolems {
                    sk.declare(&mut q);
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})");
                }
                writeln!(q, "(assert {})", b.guard);
                writeln!(q, "(declare-const s_next {})", enc.state_sort);
                writeln!(
                    q,
                    "(assert {})",
                    enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref())
                );
                writeln!(q, "(assert (not ({fn_name} s_next)))");
                if !check_unsat(&q)? {
                    ok = false;
                    break;
                }
            }
            if !ok {
                dropped = true;
                continue;
            }
            // 2. Check `TypeOK(s_cur) /\ all active(s_cur) /\ Next => fn_name(s_next)`,
            //    skipping branches that leave `field_idx` syntactically unchanged.
            for (b, writes) in enc.next_branches.iter().zip(&branch_writes) {
                if let Some(w) = writes
                    && *field_idx < 64
                    && (w & (1u64 << *field_idx)) == 0
                {
                    continue;
                }
                let mut q = Source::default();
                writeln!(q, "(declare-const s_cur {})", enc.state_sort);
                if enc.state_typeok {
                    writeln!(q, "(assert {})", typeok("s_cur"));
                }
                for (_, afn, _) in &active {
                    writeln!(q, "(assert ({afn} s_cur))");
                }
                for sk in &b.skolems {
                    sk.declare(&mut q);
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})");
                }
                writeln!(q, "(assert {})", b.guard);
                writeln!(q, "(declare-const s_next {})", enc.state_sort);
                writeln!(
                    q,
                    "(assert {})",
                    enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref())
                );
                writeln!(q, "(assert (not ({fn_name} s_next)))");
                if !check_unsat(&q)? {
                    ok = false;
                    break;
                }
            }
            if ok {
                keep.push((*field_idx, fn_name.clone(), field_name.clone()));
            } else {
                dropped = true;
            }
        }
        active = keep;
        if !dropped || active.is_empty() {
            break;
        }
    }

    let fns = active.iter().map(|(_, f, _)| f.clone()).collect();
    let mut names = Vec::new();
    for (_, _, n) in active {
        if !names.contains(&n) {
            names.push(n);
        }
    }
    Ok((fns, names))
}

fn wd_fast_bodies(
    no_wd_prefix: Option<&str>,
    full_prefix: &str,
    goal: &str,
    simple_goal: Option<&str>,
) -> Vec<String> {
    let mut out = Vec::new();
    match (no_wd_prefix, simple_goal) {
        (Some(p), Some(s)) => {
            out.push(format!("{p}(assert (not {s}))\n"));
            out.push(format!("{p}(assert (not {goal}))\n"));
        }
        (Some(p), None) => {
            out.push(format!("{p}(assert (not {goal}))\n"));
        }
        (None, Some(s)) => {
            out.push(format!("{full_prefix}(assert (not {s}))\n"));
        }
        (None, None) => {}
    }
    out
}

/// Where a predicate is checked at a post-state: what its obligations' labels begin with and how
/// a counterexample decodes.
struct Site<'a> {
    /// The `init` branch or the action taken.
    subject: &'a str,
    action: ActionId,
    step_args: &'a [(String, spock_ir::Ty, String)],
    /// Whether `s_cur` is declared: a step, not an initial state.
    has_pre: bool,
}

/// A predicate's evaluation obligations: its `choose` witnesses and its partial operations.
struct Evaluation<'a> {
    choose: &'a [String],
    checks: &'a [EvalCheck],
}

impl Site<'_> {
    fn task(
        &self,
        kind: ObligationKind,
        label: String,
        target: &str,
        (fast_bodies, body): (Vec<String>, String),
    ) -> VcTask {
        VcTask {
            kind,
            label,
            action: Some(self.action),
            target: target.to_owned(),
            fast_bodies,
            relaxed: None,
            body,
            has_pre: self.has_pre,
            has_post: true,
            step_args: self.step_args.to_vec(),
            uncertain_order: false,
        }
    }

    /// Queues that the predicate `name` evaluates at this site. `prefix` is the hypotheses;
    /// `no_wd` is the same without `wd(Ind)(s_cur)`, tried first where it differs. Returns the
    /// number of checks `discharged` proves statically.
    fn well_defined(
        &self,
        name: &str,
        (no_wd, prefix): (Option<&str>, &str),
        evaluation: &Evaluation<'_>,
        discharged: &dyn Fn(&EvalCheck) -> bool,
        tasks: &mut Vec<VcTask>,
    ) -> usize {
        let subject = self.subject;
        if !evaluation.choose.is_empty() {
            let goal = crate::encode::smt_and(evaluation.choose);
            let fast_bodies = wd_fast_bodies(no_wd, prefix, &goal, None);
            let body = format!("{prefix}(assert (not {goal}))\n");
            let label = format!("{subject} / {name} satisfies choose witness");
            tasks.push(self.task(ObligationKind::WellDefined, label, name, (fast_bodies, body)));
        }
        let mut statically_proved = 0;
        for ev in evaluation.checks {
            if discharged(ev) {
                statically_proved += 1;
                continue;
            }
            let fast_bodies = wd_fast_bodies(no_wd, prefix, &ev.smt, ev.simple_smt.as_deref());
            let body = format!("{prefix}(assert (not {}))\n", ev.smt);
            let label = format!("{subject} / {name} evaluation well-defined: {}", ev.reason);
            let mut task = self.task(ObligationKind::WellDefined, label, name, (fast_bodies, body));
            task.uncertain_order = ev.uncertain_order;
            tasks.push(task);
        }
        statically_proved
    }
}

/// Declares `skolems` and asserts `axioms`, the definitions a predicate's formula rests on.
fn declare(out: &mut Source, skolems: &[Skolem], axioms: &[String]) {
    for sk in skolems {
        sk.declare(out);
    }
    for ax in axioms {
        writeln!(out, "(assert {ax})");
    }
}

/// The obligations of a model, in the order they are solved.
struct Plan {
    tasks: Vec<VcTask>,
    statically_proved: usize,
    /// The first `required` tasks are the proof's; the rest are reported alone.
    required: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Initiation,
    Full,
}

fn build_tasks(enc: &Encoded<'_>, proved_dom_fns: &[String], scope: Scope) -> Plan {
    let mut tasks = Vec::new();
    let mut statically_proved = 0usize;
    let state_def_id = enc.program.state.0 as usize;
    let num_fields = state_field_count(enc.program);
    let state_ty = enc.state_ty.index();
    let typeok_call = |var: &str| format!("(typeok_{state_ty} {var})");
    let ind_reads: Vec<Option<u64>> =
        enc.inductive.iter().map(|ind| read_fields(ind, state_def_id, num_fields)).collect();
    let reads_of = |preds: &[NamedPred]| -> Vec<Option<u64>> {
        preds.iter().map(|pred| read_fields(pred, state_def_id, num_fields)).collect()
    };
    let constraint_reads = reads_of(&enc.constraints);
    let invariant_reads = reads_of(&enc.invariants);
    let proved_dom_set: rustc_hash::FxHashSet<&str> =
        proved_dom_fns.iter().map(String::as_str).collect();
    let ev_proved_total = |ev: &crate::encode::EvalCheck| {
        ev.map_dom_fn.as_deref().is_some_and(|d| proved_dom_set.contains(d))
    };

    // Pre-state assumptions for consecution and implication:
    // `TypeOK(s_cur) /\ doms(s_cur) /\ C(s_cur) /\ Ind(s_cur)`, `C` the state constraints: a
    // pre-state is a state of the model.
    // `pre_block_with_wd` additionally assumes `wd(C)(s_cur)` and `wd(Ind)(s_cur)` and is used only for the
    // inductive `wd(Ind)(s_next)` and separate `wd(Inv)(s_cur)` tasks so heavy short-circuit
    // quantifiers do not pollute unrelated `TypeOK`/invariant/refinement queries.
    let mut pre_block = Source::default();
    writeln!(pre_block, "(declare-const s_cur {})", enc.state_sort);
    if enc.state_typeok {
        writeln!(pre_block, "(assert {})", typeok_call("s_cur"));
    }
    for d in proved_dom_fns {
        writeln!(pre_block, "(assert ({d} s_cur))");
    }
    // A pre-state is a state of the engine, whose integers are 64-bit.
    for fact in enc.scalar_i64_facts("s_cur") {
        writeln!(pre_block, "(assert {fact})");
    }
    // `pre_block` without the constraints, for the `relaxed` queries.
    let mut pre_block_relaxed = pre_block.clone();
    let mut pre_wd_asserts = Source::default();
    for (i, ind) in enc.constraints.iter().chain(&enc.inductive).enumerate() {
        for sk in &ind.skolems {
            sk.declare(&mut pre_block);
        }
        for ax in &ind.axioms {
            writeln!(pre_block, "(assert {ax})");
        }
        if i >= enc.constraints.len() {
            for sk in &ind.skolems {
                sk.declare(&mut pre_block_relaxed);
            }
            for ax in &ind.axioms {
                writeln!(pre_block_relaxed, "(assert {ax})");
            }
            writeln!(pre_block_relaxed, "(assert {})", ind.smt);
        }
        for ev in &ind.eval_checks {
            if !ev.uncertain_order && !ev_proved_total(ev) {
                writeln!(pre_wd_asserts, "(assert {})", ev.smt);
            }
        }
        for ch in &ind.choose_defined {
            writeln!(pre_wd_asserts, "(assert {ch})");
        }
        writeln!(pre_block, "(assert {})", ind.smt);
    }
    let pre_block_with_wd = format!("{pre_block}{pre_wd_asserts}");

    // Rename `s_cur` -> `s_next` in state predicates when asserting the negated post-state goal.
    let at_next = |pred: &NamedPred| -> (
        Vec<Skolem>,
        Vec<String>,
        String,
        Vec<String>,
        Vec<crate::encode::EvalCheck>,
    ) {
        let rename = |s: &str| replace_ident(s, "s_cur", "s_next");
        let skolems = pred
            .skolems
            .iter()
            .map(|sk| Skolem {
                name: format!("{}_post", sk.name),
                args: sk.args.clone(),
                ret: sk.ret.clone(),
            })
            .collect::<Vec<_>>();
        let mut smt = rename(&pred.smt);
        let mut axioms: Vec<String> = pred.axioms.iter().map(|a| rename(a)).collect();
        let mut choose_defined: Vec<String> =
            pred.choose_defined.iter().map(|c| rename(c)).collect();
        let mut eval_checks: Vec<crate::encode::EvalCheck> = pred
            .eval_checks
            .iter()
            .map(|ev| crate::encode::EvalCheck {
                reason: ev.reason.clone(),
                smt: rename(&ev.smt),
                simple_smt: ev.simple_smt.as_deref().map(rename),
                span: ev.span,
                uncertain_order: ev.uncertain_order,
                map_dom_fn: ev.map_dom_fn.clone(),
            })
            .collect();
        for sk in &pred.skolems {
            let new = format!("{}_post", sk.name);
            smt = replace_ident(&smt, &sk.name, &new);
            for ax in &mut axioms {
                *ax = replace_ident(ax, &sk.name, &new);
            }
            for ch in &mut choose_defined {
                *ch = replace_ident(ch, &sk.name, &new);
            }
            for ev in &mut eval_checks {
                ev.smt = replace_ident(&ev.smt, &sk.name, &new);
                if let Some(s) = &mut ev.simple_smt {
                    *s = replace_ident(s, &sk.name, &new);
                }
            }
        }
        (skolems, axioms, smt, choose_defined, eval_checks)
    };

    // The constrained system (F0017 §5). An initial state is in the model when it satisfies the
    // state constraints `C`; a step is, when its post-state satisfies `C` and the step satisfies
    // the step constraints. `*_in` assumes that of `s_next`, and `*_out` its negation: a state
    // the constraints exclude, which `spock check` still checks and then drops.
    let constraints_post: Vec<_> = enc.constraints.iter().map(&at_next).collect();
    let mut post_decls = Source::default();
    for (skolems, axioms, ..) in &constraints_post {
        declare(&mut post_decls, skolems, axioms);
    }
    let mut step_decls = post_decls.clone();
    for sc in &enc.step_constraints {
        declare(&mut step_decls, &sc.skolems, &sc.axioms);
    }
    let init_in_model = crate::encode::smt_and(
        &constraints_post.iter().map(|(_, _, smt, ..)| smt.clone()).collect::<Vec<_>>(),
    );
    let step_in_model = crate::encode::smt_and(
        &std::iter::once(init_in_model.clone())
            .chain(enc.step_constraints.iter().map(|sc| sc.smt.clone()))
            .collect::<Vec<_>>(),
    );
    let assume = |decls: &Source, holds: bool, in_model: &str| {
        let fact = if holds { in_model.to_owned() } else { format!("(not {in_model})") };
        format!("{decls}(assert {fact})\n")
    };
    let has_constraints = !enc.constraints.is_empty();
    let has_step_bounds = has_constraints || !enc.step_constraints.is_empty();
    // The constraints are evaluated in order, and the first that is false ends the evaluation
    // (`Pipeline.Model.allOf`): each is owed to evaluate where those before it hold, and a step
    // constraint where the state constraints do. `before_constraint[k]` assumes the first `k`
    // state constraints of `s_next`, `before_step_constraint[j]` all of them and the first `j`
    // step constraints.
    let mut holding = Source::default();
    let mut before_constraint = Vec::with_capacity(constraints_post.len());
    for (skolems, axioms, smt, ..) in &constraints_post {
        before_constraint.push(holding.to_string());
        declare(&mut holding, skolems, axioms);
        writeln!(holding, "(assert {smt})");
    }
    let mut before_step_constraint = Vec::with_capacity(enc.step_constraints.len());
    for sc in &enc.step_constraints {
        before_step_constraint.push(holding.to_string());
        declare(&mut holding, &sc.skolems, &sc.axioms);
        writeln!(holding, "(assert {})", sc.smt);
    }
    let init_in = has_constraints.then(|| assume(&post_decls, true, &init_in_model));
    let init_out = has_constraints.then(|| assume(&post_decls, false, &init_in_model));
    let step_in = has_step_bounds.then(|| assume(&step_decls, true, &step_in_model));
    let step_out = has_step_bounds.then(|| assume(&step_decls, false, &step_in_model));
    let init_in = init_in.as_deref().unwrap_or_default();
    let step_in = step_in.as_deref().unwrap_or_default();

    // 1. Initiation: for each `init` branch, check choose witnesses, TypeOK, each inductive
    //    conjunct, and initial_props.
    for (bi, b) in enc.init_branches.iter().enumerate() {
        let branch_name = format!("{}#{}", enc.program.actions[b.action.index()].name, bi + 1);
        let init_prefix = branch_smt(enc, b, false);

        if !b.choose_defined.is_empty() || !b.eval_checks.is_empty() {
            let mut eval_prefix = Source::default();
            for sk in &b.skolems {
                sk.declare(&mut eval_prefix);
            }
            for ax in &b.axioms {
                writeln!(eval_prefix, "(assert {ax})");
            }
            if !b.choose_defined.is_empty() {
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&b.choose_defined));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} satisfies choose witness"),
                    action: Some(b.action),
                    target: "choose witness".to_owned(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &b.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies =
                    wd_fast_bodies(None, &eval_prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} evaluation well-defined: {}", ev.reason),
                    action: Some(b.action),
                    target: ev.reason.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }

        if enc.state_typeok {
            let mut body = Source::from(init_prefix.clone());
            writeln!(body, "(assert (not {}))", typeok_call("s_next"));
            tasks.push(VcTask {
                kind: ObligationKind::InitType,
                label: format!("{branch_name} satisfies State types"),
                action: Some(b.action),
                target: "State types".to_owned(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        let site =
            Site { subject: &branch_name, action: b.action, step_args: &b.args, has_pre: false };
        // The constraints evaluate on every initial state, in the model or not.
        for ((c, (sk, ax, _, post_choose, post_evals)), before) in
            enc.constraints.iter().zip(&constraints_post).zip(&before_constraint)
        {
            let mut prefix = Source::from(format!("{init_prefix}{before}"));
            declare(&mut prefix, sk, ax);
            let evaluation = Evaluation { choose: post_choose, checks: post_evals };
            statically_proved += site.well_defined(
                &c.name,
                (None, prefix.as_str()),
                &evaluation,
                &ev_proved_total,
                &mut tasks,
            );
        }
        // An initial state the constraints exclude satisfies the declared invariants.
        if let Some(init_out) = &init_out {
            for inv in &enc.invariants {
                let (sk, ax, post_smt, post_choose, post_evals) = at_next(inv);
                let mut prefix = Source::from(format!("{init_prefix}{init_out}"));
                declare(&mut prefix, &sk, &ax);
                let evaluation = Evaluation { choose: &post_choose, checks: &post_evals };
                statically_proved += site.well_defined(
                    &inv.name,
                    (None, prefix.as_str()),
                    &evaluation,
                    &ev_proved_total,
                    &mut tasks,
                );
                let label = format!("{branch_name} establishes {}{EXCLUDED_INITIAL}", inv.name);
                let body = format!("{prefix}(assert (not {post_smt}))\n");
                tasks.push(site.task(
                    ObligationKind::InitInductive,
                    label,
                    &inv.name,
                    (Vec::new(), body),
                ));
            }
        }
        for ind in &enc.inductive {
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(ind);
            let mut prefix = Source::from(format!("{init_prefix}{init_in}"));
            for s in &sk {
                s.declare(&mut prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", ind.name),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        ind.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitInductive,
                label: format!("{branch_name} establishes {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for prop in &enc.initial_props {
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(prop);
            let mut prefix = Source::from(init_prefix.clone());
            for s in &sk {
                s.declare(&mut prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", prop.name),
                    action: Some(b.action),
                    target: prop.name.clone(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        prop.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: prop.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            if let Some(init_out) = &init_out {
                let label = format!("{branch_name} satisfies {}{EXCLUDED_INITIAL}", prop.name);
                let body = format!("{prefix}{init_out}(assert (not {post_smt}))\n");
                tasks.push(site.task(
                    ObligationKind::InitProperty,
                    label,
                    &prop.name,
                    (Vec::new(), body),
                ));
            }
            let mut body = prefix;
            body.push_str(init_in);
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitProperty,
                label: format!("{branch_name} satisfies {}", prop.name),
                action: Some(b.action),
                target: prop.name.clone(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    if scope == Scope::Initiation {
        return Plan { required: tasks.len(), tasks, statically_proved };
    }

    // 2. Consecution: for each `next` branch, check choose witnesses, per-field TypeOK, each
    //    inductive conjunct, and step_properties, statically pruning obligations untouched by the
    //    branch's write set.
    let has_pre_wd = !pre_wd_asserts.is_empty();
    for b in &enc.next_branches {
        let act_name = &enc.program.actions[b.action.index()].name;
        let writes = written_fields(&b.next, state_def_id, num_fields);
        let is_stutter = writes == Some(0);
        let branch_str = branch_smt(enc, b, true);
        let step_prefix = format!("{pre_block}{branch_str}");
        let relaxed_prefix = has_step_bounds.then(|| format!("{pre_block_relaxed}{branch_str}"));
        let step_prefix_with_wd = if has_pre_wd {
            format!("{pre_block_with_wd}{branch_str}")
        } else {
            step_prefix.clone()
        };

        if !b.choose_defined.is_empty() || !b.eval_checks.is_empty() {
            let mut eval_prefix_no_wd = pre_block.clone();
            let mut eval_prefix = Source::from(pre_block_with_wd.clone());
            for sk in &b.skolems {
                sk.declare(&mut eval_prefix_no_wd);
                sk.declare(&mut eval_prefix);
            }
            for ax in &b.axioms {
                writeln!(eval_prefix_no_wd, "(assert {ax})");
                writeln!(eval_prefix, "(assert {ax})");
            }
            if !b.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&b.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(eval_prefix_no_wd.as_str()),
                    &eval_prefix,
                    &goal,
                    None,
                );
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} satisfies choose witness"),
                    action: Some(b.action),
                    target: "choose witness".to_owned(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &b.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(eval_prefix_no_wd.as_str()),
                    &eval_prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} evaluation well-defined: {}", ev.reason),
                    action: Some(b.action),
                    target: ev.reason.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }

        if enc.state_typeok {
            if !enc.state_field_typeoks.is_empty() {
                for &(fi, ref _fname, ref typeok_fn) in &enc.state_field_typeoks {
                    if is_stutter || writes.is_some_and(|w| (w & (1u64 << fi)) == 0) {
                        statically_proved += 1;
                        continue;
                    }
                    let mut body = Source::from(step_prefix.clone());
                    writeln!(body, "(assert (not ({typeok_fn} (T_{state_def_id}_f{fi} s_next))))");
                    tasks.push(VcTask {
                        kind: ObligationKind::StepType,
                        label: format!("{act_name} preserves State types"),
                        action: Some(b.action),
                        target: "State types".to_owned(),
                        fast_bodies: Vec::new(),
                        relaxed: None,
                        body: body.into_string(),
                        has_pre: true,
                        has_post: true,
                        step_args: b.args.clone(),
                        uncertain_order: false,
                    });
                }
            } else if is_stutter {
                statically_proved += 1;
            } else {
                let mut body = Source::from(step_prefix.clone());
                writeln!(body, "(assert (not {}))", typeok_call("s_next"));
                tasks.push(VcTask {
                    kind: ObligationKind::StepType,
                    label: format!("{act_name} preserves State types"),
                    action: Some(b.action),
                    target: "State types".to_owned(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
        }
        // Whether the branch leaves every field a predicate reads as it was, so that what holds
        // of the predicate at `s_cur` holds of it at `s_next`.
        let untouched = |reads: &Option<u64>| {
            is_stutter || matches!((writes, *reads), (Some(w), Some(r)) if (w & r) == 0)
        };
        let site = Site { subject: act_name, action: b.action, step_args: &b.args, has_pre: true };
        // The constraints evaluate on every successor, in the model or not.
        for (((c, reads), (sk, ax, _, post_choose, post_evals)), before) in enc
            .constraints
            .iter()
            .zip(&constraint_reads)
            .zip(&constraints_post)
            .zip(&before_constraint)
        {
            if untouched(reads) {
                statically_proved += post_evals.len() + usize::from(!post_choose.is_empty());
                continue;
            }
            let mut prefix = Source::from(format!("{step_prefix}{before}"));
            let mut wd_prefix = Source::from(format!("{step_prefix_with_wd}{before}"));
            declare(&mut prefix, sk, ax);
            declare(&mut wd_prefix, sk, ax);
            let evaluation = Evaluation { choose: post_choose, checks: post_evals };
            statically_proved += site.well_defined(
                &c.name,
                (has_pre_wd.then_some(prefix.as_str()), wd_prefix.as_str()),
                &evaluation,
                &ev_proved_total,
                &mut tasks,
            );
        }
        // A successor the constraints exclude satisfies the declared invariants (obligation 4).
        if let Some(step_out) = &step_out {
            for (inv, reads) in enc.invariants.iter().zip(&invariant_reads) {
                if untouched(reads) {
                    statically_proved += 1;
                    continue;
                }
                let (sk, ax, post_smt, post_choose, post_evals) = at_next(inv);
                let mut prefix = Source::from(format!("{step_prefix}{step_out}"));
                let mut wd_prefix = Source::from(format!("{step_prefix_with_wd}{step_out}"));
                declare(&mut prefix, &sk, &ax);
                declare(&mut wd_prefix, &sk, &ax);
                let evaluation = Evaluation { choose: &post_choose, checks: &post_evals };
                statically_proved += site.well_defined(
                    &inv.name,
                    (has_pre_wd.then_some(prefix.as_str()), wd_prefix.as_str()),
                    &evaluation,
                    &ev_proved_total,
                    &mut tasks,
                );
                let label = format!("{act_name} establishes {}{EXCLUDED_SUCCESSOR}", inv.name);
                let body = format!("{prefix}(assert (not {post_smt}))\n");
                tasks.push(site.task(
                    ObligationKind::StepInductive,
                    label,
                    &inv.name,
                    (Vec::new(), body),
                ));
            }
        }
        for (ind, reads) in enc.inductive.iter().zip(&ind_reads) {
            if untouched(reads) {
                statically_proved += 1;
                continue;
            }
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(ind);
            let mut prefix = Source::from(format!("{step_prefix}{step_in}"));
            let mut wd_prefix = Source::from(format!("{step_prefix_with_wd}{step_in}"));
            let mut relaxed = relaxed_prefix.clone().map(Source::from);
            for s in &sk {
                s.declare(&mut prefix);
                s.declare(&mut wd_prefix);
                if let Some(relaxed) = &mut relaxed {
                    s.declare(relaxed);
                }
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
                writeln!(wd_prefix, "(assert {a})");
                if let Some(relaxed) = &mut relaxed {
                    writeln!(relaxed, "(assert {a})");
                }
            }
            let relaxed = relaxed.map(|r| format!("{r}(assert (not {post_smt}))\n"));
            if !post_choose.is_empty() {
                let goal = crate::encode::smt_and(&post_choose);
                let fast_bodies =
                    wd_fast_bodies(has_pre_wd.then_some(prefix.as_str()), &wd_prefix, &goal, None);
                let mut body = wd_prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", ind.name),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix.as_str()),
                    &wd_prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = wd_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        ind.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::StepInductive,
                label: format!("{act_name} preserves {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                fast_bodies: Vec::new(),
                relaxed,
                body: body.into_string(),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for sp in &enc.step_properties {
            if is_stutter {
                statically_proved += 1;
                continue;
            }
            let mut body = Source::from(step_prefix.clone());
            let mut relaxed = relaxed_prefix.clone().map(Source::from);
            for prefix in iter::once(&mut body).chain(&mut relaxed) {
                for sk in &sp.skolems {
                    sk.declare(prefix);
                }
                for a in &sp.axioms {
                    writeln!(prefix, "(assert {a})");
                }
                // Stuttering steps (`s_cur == s_next`) satisfy every step property `[][P]_vars`.
                writeln!(prefix, "(assert (not (= s_cur s_next)))");
            }
            // The property also holds of a step the constraints exclude (`SimOut`, for a
            // refinement's step simulation).
            if let Some(step_out) = &step_out {
                let label = format!("{act_name} satisfies {}{EXCLUDED_SUCCESSOR}", sp.name);
                let body = format!("{body}{step_out}(assert (not {}))\n", sp.smt);
                tasks.push(site.task(
                    ObligationKind::StepProperty,
                    label,
                    &sp.name,
                    (Vec::new(), body),
                ));
            }
            let relaxed = relaxed.map(|r| format!("{r}(assert (not {}))\n", sp.smt));
            body.push_str(step_in);
            writeln!(body, "(assert (not {}))", sp.smt);
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} satisfies {}", sp.name),
                action: Some(b.action),
                target: sp.name.clone(),
                fast_bodies: Vec::new(),
                relaxed,
                body: body.into_string(),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    // 3. Implication: `Ind(s_cur) => Inv(s_cur)` for every invariant not already identical to Ind.
    let ind_from_invariants = enc.program.model.inductive.is_empty();
    for inv in &enc.invariants {
        if (ind_from_invariants
            && enc
                .program
                .model
                .invariants
                .iter()
                .any(|&fid| enc.program.fns[fid.index()].name == inv.name))
            || (inv.skolems.is_empty()
                && inv.axioms.is_empty()
                && enc.inductive.iter().any(|ind| {
                    ind.skolems.is_empty() && ind.axioms.is_empty() && ind.smt == inv.smt
                }))
        {
            statically_proved += 1;
            continue;
        }
        let mut body = pre_block.clone();
        for sk in &inv.skolems {
            sk.declare(&mut body);
        }
        for a in &inv.axioms {
            writeln!(body, "(assert {a})");
        }
        writeln!(body, "(assert (not {}))", inv.smt);
        tasks.push(VcTask {
            kind: ObligationKind::SafetyInvariant,
            label: format!("inductive implies {}", inv.name),
            action: None,
            target: inv.name.clone(),
            fast_bodies: Vec::new(),
            relaxed: None,
            body: body.into_string(),
            has_pre: true,
            has_post: false,
            step_args: Vec::new(),
            uncertain_order: false,
        });
    }

    // 4. Non-inductive predicate evaluation well-definedness:
    //    - `enc.inductive` well-definedness is proved inductively at initiation & consecution
    //      above (and assumed in `pre_block`, matching `spock check` where a state that errors
    //      evaluating an invariant cannot satisfy it).
    //    - Separate `invariants` are checked under `Ind(s_cur) /\ wd(Ind)(s_cur)` here.
    //    - `step_properties` are checked under each `next` branch.
    //    - `constraints` are checked at initiation and on every successor above, and assumed in
    //      `pre_block` like `enc.inductive`; `step_constraints` are checked under each branch,
    //      where the state constraints and the step constraints before them hold.
    for inv in &enc.invariants {
        if (inv.eval_checks.is_empty() && inv.choose_defined.is_empty())
            || (ind_from_invariants
                && enc
                    .program
                    .model
                    .invariants
                    .iter()
                    .any(|&fid| enc.program.fns[fid.index()].name == inv.name))
            || (inv.skolems.is_empty()
                && inv.axioms.is_empty()
                && enc.inductive.iter().any(|ind| {
                    ind.skolems.is_empty() && ind.axioms.is_empty() && ind.smt == inv.smt
                }))
        {
            continue;
        }
        let mut prefix_no_wd = pre_block.clone();
        let mut prefix = Source::from(pre_block_with_wd.clone());
        for sk in &inv.skolems {
            sk.declare(&mut prefix_no_wd);
            sk.declare(&mut prefix);
        }
        for a in &inv.axioms {
            writeln!(prefix_no_wd, "(assert {a})");
            writeln!(prefix, "(assert {a})");
        }
        if !inv.choose_defined.is_empty() {
            let goal = crate::encode::smt_and(&inv.choose_defined);
            let fast_bodies =
                wd_fast_bodies(has_pre_wd.then_some(prefix_no_wd.as_str()), &prefix, &goal, None);
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {goal}))");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} satisfies choose witness", inv.name),
                action: None,
                target: inv.name.clone(),
                fast_bodies,
                relaxed: None,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            });
        }
        for ev in &inv.eval_checks {
            if ev_proved_total(ev) {
                statically_proved += 1;
                continue;
            }
            let fast_bodies = wd_fast_bodies(
                has_pre_wd.then_some(prefix_no_wd.as_str()),
                &prefix,
                &ev.smt,
                ev.simple_smt.as_deref(),
            );
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", ev.smt);
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} evaluation well-defined: {}", inv.name, ev.reason),
                action: None,
                target: inv.name.clone(),
                fast_bodies,
                relaxed: None,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: ev.uncertain_order,
            });
        }
    }
    for sp in &enc.step_properties {
        if sp.eval_checks.is_empty() && sp.choose_defined.is_empty() {
            continue;
        }
        for b in &enc.next_branches {
            let act_name = &enc.program.actions[b.action.index()].name;
            let branch_str = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{pre_block}{branch_str}"));
            let mut prefix = Source::from(format!("{pre_block_with_wd}{branch_str}"));
            for sk in &sp.skolems {
                sk.declare(&mut prefix_no_wd);
                sk.declare(&mut prefix);
            }
            for a in &sp.axioms {
                writeln!(prefix_no_wd, "(assert {a})");
                writeln!(prefix, "(assert {a})");
            }
            writeln!(prefix_no_wd, "(assert (not (= s_cur s_next)))");
            writeln!(prefix, "(assert (not (= s_cur s_next)))");
            if !sp.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&sp.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &goal,
                    None,
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", sp.name),
                    action: Some(b.action),
                    target: sp.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sp.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        sp.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: sp.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }
    }
    for (sc, before) in enc.step_constraints.iter().zip(&before_step_constraint) {
        if sc.eval_checks.is_empty() && sc.choose_defined.is_empty() {
            continue;
        }
        for b in &enc.next_branches {
            let act_name = &enc.program.actions[b.action.index()].name;
            let branch_str = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{pre_block}{branch_str}{before}"));
            let mut prefix = Source::from(format!("{pre_block_with_wd}{branch_str}{before}"));
            for sk in &sc.skolems {
                sk.declare(&mut prefix_no_wd);
                sk.declare(&mut prefix);
            }
            for a in &sc.axioms {
                writeln!(prefix_no_wd, "(assert {a})");
                writeln!(prefix, "(assert {a})");
            }
            if !sc.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&sc.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &goal,
                    None,
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", sc.name),
                    action: Some(b.action),
                    target: sc.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sc.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        sc.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: sc.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }
    }

    // 5. The obligations of `rankings` (F0017 §7).
    let live = liveness::Hypotheses {
        enc,
        pre: pre_block.as_str(),
        pre_wd: &pre_block_with_wd,
        has_pre_wd,
        step_in,
        discharged: &ev_proved_total,
    };
    statically_proved += live.required(&mut tasks);
    let required = tasks.len();
    live.agree(&mut tasks);

    Plan { tasks, statically_proved, required }
}

fn state_field_count(program: &Program) -> usize {
    match &program.types[program.state.index()].kind {
        spock_ir::TypeDefKind::Struct(fields) => fields.len(),
        _ => 0,
    }
}

/// Returns the exact bitmask of `State` fields modified by `next_expr` (relative to `s_cur`),
/// or `None` if the write set cannot be determined statically (conservative: all fields).
fn written_fields(next_expr: &str, state_def_id: usize, num_fields: usize) -> Option<u64> {
    if num_fields > 64 {
        return None;
    }
    let (sexp, rest) = parse_one(next_expr).ok()?;
    if !rest.trim().is_empty() {
        return None;
    }
    if sexp.as_atom() == Some("s_cur") {
        return Some(0);
    }
    let items = sexp.as_list()?;
    let ctor = format!("mk_T_{state_def_id}");
    if items.first().and_then(Sexp::as_atom) != Some(ctor.as_str()) || items.len() != num_fields + 1
    {
        return None;
    }
    let mut mask = 0u64;
    for (i, arg) in items[1..].iter().enumerate() {
        let accessor = format!("T_{state_def_id}_f{i}");
        let unchanged = matches!(
            arg.as_list(),
            Some([Sexp::Atom(f), Sexp::Atom(s)]) if f == &accessor && s == "s_cur"
        );
        if !unchanged {
            mask |= 1u64 << i;
        }
    }
    Some(mask)
}

/// Returns the exact bitmask of `State` fields read by `pred` (over `s_cur`), or `None` if
/// `pred` uses `s_cur` directly (e.g. passed to a helper function) or introduces skolems.
fn read_fields(pred: &NamedPred, state_def_id: usize, num_fields: usize) -> Option<u64> {
    if num_fields > 64 || !pred.skolems.is_empty() {
        return None;
    }
    let prefix = format!("T_{state_def_id}_f");
    let mut mask = 0u64;
    for expr in std::iter::once(&pred.smt)
        .chain(pred.axioms.iter())
        .chain(pred.choose_defined.iter())
        .chain(pred.eval_checks.iter().map(|ev| &ev.smt))
    {
        let (sexp, rest) = parse_one(expr).ok()?;
        if !rest.trim().is_empty() {
            return None;
        }
        if !collect_reads(&sexp, &prefix, num_fields, &mut mask) {
            return None;
        }
    }
    Some(mask)
}

fn collect_reads(sexp: &Sexp, prefix: &str, num_fields: usize, mask: &mut u64) -> bool {
    match sexp {
        Sexp::Atom(s) => s != "s_cur",
        Sexp::List(items) => {
            if let [Sexp::Atom(f), Sexp::Atom(arg)] = items.as_slice()
                && arg == "s_cur"
                && let Some(idx_str) = f.strip_prefix(prefix)
                && let Ok(idx) = idx_str.parse::<usize>()
                && idx < num_fields
            {
                *mask |= 1u64 << idx;
                return true;
            }
            items.iter().all(|child| collect_reads(child, prefix, num_fields, mask))
        }
    }
}

fn branch_smt(enc: &Encoded<'_>, b: &Branch, _has_pre: bool) -> String {
    let mut out = Source::default();
    for sk in &b.skolems {
        sk.declare(&mut out);
    }
    for ax in &b.axioms {
        writeln!(out, "(assert {ax})");
    }
    if b.guard != "true" {
        writeln!(out, "(assert {})", b.guard);
    }
    writeln!(out, "(declare-const s_next {})", enc.state_sort);
    writeln!(out, "(assert {})", enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref()));
    out.into_string()
}

fn run_task_fresh(
    enc: &Encoded<'_>,
    assumptions: &str,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
) -> VcResult {
    let mut session = match Session::start(options.solver, options.timeout, options.dump_smt) {
        Ok(s) => s,
        Err(e) => return VcResult::Error(e),
    };
    for fast_body in &task.fast_bodies {
        let sat = session
            .send(&enc.preamble)
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(fast_body))
            .and_then(|()| session.check_sat());
        if let Ok((CheckSat::Unsat, _)) =
            crosscheck_abstract_unsat(enc, &mut session, assumptions, fast_body, sat, false)
        {
            return VcResult::Proved(ProofSource::Solver);
        }
        if session.reset().is_err() {
            session = match Session::start(options.solver, options.timeout, options.dump_smt) {
                Ok(s) => s,
                Err(e) => return VcResult::Error(e),
            };
        }
    }
    let (sat, body) = check_restarting(enc, &mut session, assumptions, task, options);
    let sat = crosscheck_abstract_unsat(
        enc,
        &mut session,
        assumptions,
        body,
        sat,
        task.has_pre || task.has_post,
    );
    finish_task(enc, &mut session, task, sat, scope)
}

fn run_task_pooled(
    enc: &Encoded<'_>,
    assumptions: &str,
    cache: Option<&VcCache>,
    slot: &mut Option<Session>,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
) -> VcResult {
    let fast_keys: Vec<_> =
        cache.map(|c| task.fast_bodies.iter().map(|fb| c.key(fb)).collect()).unwrap_or_default();
    let body_key = cache.map(|c| c.key(&task.body));
    if let Some(c) = cache
        && (fast_keys.iter().any(|&k| c.is_proved(k)) || body_key.is_some_and(|k| c.is_proved(k)))
    {
        return VcResult::Proved(ProofSource::Cache);
    }
    // Reuse one warm solver process per worker thread, resetting via `(reset)` before each VC
    // rather than `(push 1)`/`(pop 1)` so Z3 runs full non-incremental tactics and avoids its
    // incremental `(push 1)` soundness bug.
    if slot.is_none() {
        match Session::start(options.solver, options.timeout, false) {
            Ok(s) => *slot = Some(s),
            Err(e) => return VcResult::Error(e),
        }
    }
    let session = slot.as_mut().expect("session initialized");
    for (i, fast_body) in task.fast_bodies.iter().enumerate() {
        let fast_query = session
            .reset()
            .and_then(|()| session.send(&enc.preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(fast_body))
            .and_then(|()| session.check_sat());
        if let Ok((CheckSat::Unsat, _)) =
            crosscheck_abstract_unsat(enc, session, assumptions, fast_body, fast_query, false)
        {
            if let (Some(c), Some(&k)) = (cache, fast_keys.get(i)) {
                c.record_proved(k);
            }
            return VcResult::Proved(ProofSource::Solver);
        }
    }
    let (query, body) = check_restarting(enc, session, assumptions, task, options);
    let query = crosscheck_abstract_unsat(
        enc,
        session,
        assumptions,
        body,
        query,
        task.has_pre || task.has_post,
    );
    let res = finish_task(enc, session, task, query, scope);
    if matches!(res, VcResult::Proved(_))
        && let (Some(c), Some(k)) = (cache, body_key)
    {
        c.record_proved(k);
    }
    // Drop the worker on solver error so the next task on this thread gets a fresh process.
    if matches!(res, VcResult::Error(_)) {
        *slot = None;
    }
    res
}

/// The slices an obligation's query first runs for, each under its own solver seed, the first
/// under the solver's default. z3's time on one query is heavy-tailed in the seed: a refinement
/// VC of ewd998 at N = 6 took from 0.2 s to over 15 s across ten seeds (F0017 M1c), so a short
/// run under another seed usually answers before a long run under the first.
const RESTART_SLICES: [Duration; 3] =
    [Duration::from_secs(1), Duration::from_secs(1), Duration::from_secs(2)];

/// Answers an obligation's query, and names the body the answer is of. The runs, in order: the
/// task's `relaxed` body for the first slice, where `unsat` is the answer; `body` under other
/// seeds ([`RESTART_SLICES`]), where `sat` or `unsat` is; `body` for the whole timeout under the
/// default seed, the query as it was always put. So the earlier runs change an answer only from
/// `unknown` to one they decide. Slices over a quarter of the timeout are not run, nor any
/// under a solver other than z3.
fn check_restarting<'t>(
    enc: &Encoded<'_>,
    session: &mut Session,
    assumptions: &str,
    task: &'t VcTask,
    options: &ProveOptions,
) -> (Result<CheckSat, String>, &'t str) {
    let put = |session: &mut Session, setup: &str, body: &str| {
        session
            .reset()
            .and_then(|()| session.send(setup))
            .and_then(|()| session.send(&enc.preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat())
    };
    let slice = |seed: usize, slice: Duration| {
        format!(
            "(set-option :timeout {})\n(set-option :smt.random_seed {seed})\n\
             (set-option :sat.random_seed {seed})\n",
            slice.as_millis()
        )
    };
    let slices = RESTART_SLICES
        .iter()
        .filter(|s| options.solver == Solver::Z3 && s.saturating_mul(4) <= options.timeout);
    if let (Some(relaxed), Some(&first)) = (&task.relaxed, slices.clone().next())
        && let Ok(CheckSat::Unsat) = put(session, &slice(0, first), relaxed)
    {
        return (Ok(CheckSat::Unsat), relaxed);
    }
    for (seed, &s) in slices.enumerate() {
        match put(session, &slice(seed, s), &task.body) {
            Ok(CheckSat::Unknown(_)) => {}
            answer => return (answer, &task.body),
        }
    }
    (put(session, "", &task.body), &task.body)
}

const MAX_ABSTRACT_CROSSCHECK_CARD: usize = 8;
const UNBOUNDED_SMALL_CHECK_CARD: usize = 4;

/// Handles abstract-sort queries in two ways:
/// - On `Sat` (when `minimize_sat` is true): finds the smallest finite cardinality `1..=8`
///   satisfying the query so CTI decoding has an exact, explicit universe (P2-H).
/// - On `Unsat`: defense-in-depth against solver wrong-`unsat` bugs on `declare-sort` +
///   arrays, re-checking finite cardinalities up to the sound Herbrand bound `B` (capped at 8).
///   Degrades to `Unknown` whenever any cardinality is `Unknown`, `B > 8`, or `B` is unbounded.
fn crosscheck_abstract_unsat(
    enc: &Encoded<'_>,
    session: &mut Session,
    assumptions: &str,
    body: &str,
    sat: Result<CheckSat, String>,
    minimize_sat: bool,
) -> Result<(CheckSat, Option<usize>), String> {
    if enc.abstract_sorts.is_empty() {
        return sat.map(|s| (s, None));
    }
    if matches!(sat, Ok(CheckSat::Sat)) && minimize_sat {
        for card in 1..=MAX_ABSTRACT_CROSSCHECK_CARD {
            let inst_preamble = enc.instantiate_abstract(&enc.preamble, card);
            let check = session
                .reset()
                .and_then(|()| session.send(&inst_preamble))
                .and_then(|()| session.send(assumptions))
                .and_then(|()| session.send(body))
                .and_then(|()| session.check_sat());
            if matches!(check, Ok(CheckSat::Sat)) {
                return Ok((CheckSat::Sat, Some(card)));
            }
        }
        // Restore the original un-instantiated `Sat` model if no small model exists.
        let _ = session
            .reset()
            .and_then(|()| session.send(&enc.preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat());
        return Ok((CheckSat::Sat, None));
    }
    if !matches!(sat, Ok(CheckSat::Unsat)) {
        return sat.map(|s| (s, None));
    }
    let bound = enc.abstract_crosscheck_bound(&format!("{}\n{assumptions}\n{body}", enc.preamble));
    let limit = match bound {
        Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
        None => UNBOUNDED_SMALL_CHECK_CARD,
    };
    let mut saw_unknown: Option<String> = None;
    for card in 1..=limit {
        let inst_preamble = enc.instantiate_abstract(&enc.preamble, card);
        let check = session
            .reset()
            .and_then(|()| session.send(&inst_preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat());
        match check {
            Ok(CheckSat::Sat) => return Ok((CheckSat::Sat, Some(card))),
            Ok(CheckSat::Unsat) => {}
            Ok(CheckSat::Unknown(r)) => {
                if saw_unknown.is_none() {
                    saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                }
            }
            Err(e) => return Err(e),
        }
    }
    if let Some(reason) = saw_unknown {
        return Ok((CheckSat::Unknown(reason), None));
    }
    match bound {
        Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => Ok((
            CheckSat::Unknown(format!(
                "solver unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
            )),
            None,
        )),
        None => Ok((
            CheckSat::Unknown(
                "solver unsat on abstract sort has no finite cross-check bound".to_owned(),
            ),
            None,
        )),
        Some(_) => sat.map(|s| (s, None)),
    }
}

pub(crate) enum ConstCheckResult {
    AllOk,
    Failed { message: String, span: Span },
    Unknown { name: String, reason: String },
}

/// Checks every well-definedness and type-range obligation in `enc.const_checks`.
/// Each constant is checked in declaration order against the preamble prefix ending right after
/// its own definition so no later constant can mask an earlier failure.
pub(crate) fn check_const_checks(
    enc: &Encoded<'_>,
    _solver: Solver,
    session: &mut Session,
) -> Result<ConstCheckResult, String> {
    let run = |session: &mut Session, preamble: &str, body: &str| -> Result<CheckSat, String> {
        session.reset()?;
        session.send(preamble)?;
        session.send(body)?;
        let sat = session.check_sat()?;
        if !matches!(sat, CheckSat::Unsat) || enc.abstract_sorts.is_empty() {
            return Ok(sat);
        }
        let bound = enc.abstract_crosscheck_bound(&format!("{preamble}\n{body}"));
        let limit = match bound {
            Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
            None => UNBOUNDED_SMALL_CHECK_CARD,
        };
        let mut saw_unknown: Option<String> = None;
        for card in 1..=limit {
            let inst = enc.instantiate_abstract(preamble, card);
            session.reset()?;
            session.send(&inst)?;
            session.send(body)?;
            match session.check_sat()? {
                CheckSat::Sat => return Ok(CheckSat::Sat),
                CheckSat::Unsat => {}
                CheckSat::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                    }
                }
            }
        }
        if let Some(reason) = saw_unknown {
            return Ok(CheckSat::Unknown(reason));
        }
        match bound {
            Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => Ok(CheckSat::Unknown(format!(
                "Z3 unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
            ))),
            None => Ok(CheckSat::Unknown(
                "Z3 unsat on abstract sort has no finite cross-check bound".to_owned(),
            )),
            Some(_) => Ok(CheckSat::Unsat),
        }
    };

    for ct in &enc.const_checks {
        let prefix = &enc.preamble[..ct.preamble_end];
        let body = format!("(assert (not {}))\n", ct.smt);
        match run(session, prefix, &body)? {
            CheckSat::Unsat => {}
            CheckSat::Sat => {
                if enc.has_abstract_model() && !enc.assumptions.is_empty() {
                    let mut with_assumptions = Source::from(enc.preamble.clone());
                    for (_, a) in &enc.assumptions {
                        writeln!(with_assumptions, "(assert {a})");
                    }
                    match run(session, &with_assumptions, &body)? {
                        CheckSat::Unsat => continue,
                        CheckSat::Sat => {
                            if ct.uncertain_order {
                                return Ok(ConstCheckResult::Unknown {
                                    name: ct.name.clone(),
                                    reason: format!("evaluation order: {}", ct.message),
                                });
                            }
                            return Ok(ConstCheckResult::Failed {
                                message: ct.message.clone(),
                                span: ct.span,
                            });
                        }
                        CheckSat::Unknown(reason) => {
                            return Ok(ConstCheckResult::Unknown { name: ct.name.clone(), reason });
                        }
                    }
                }
                if ct.uncertain_order {
                    return Ok(ConstCheckResult::Unknown {
                        name: ct.name.clone(),
                        reason: format!("evaluation order: {}", ct.message),
                    });
                }
                return Ok(ConstCheckResult::Failed { message: ct.message.clone(), span: ct.span });
            }
            CheckSat::Unknown(reason) => {
                return Ok(ConstCheckResult::Unknown { name: ct.name.clone(), reason });
            }
        }
    }
    Ok(ConstCheckResult::AllOk)
}

fn finish_task(
    enc: &Encoded<'_>,
    session: &mut Session,
    task: &VcTask,
    sat: Result<(CheckSat, Option<usize>), String>,
    scope: &ObligationScope,
) -> VcResult {
    match sat {
        Ok((CheckSat::Unsat, _)) => VcResult::Proved(ProofSource::Solver),
        Ok((CheckSat::Sat, abstract_card)) => {
            if task.uncertain_order {
                return VcResult::Unknown(UnknownObligation {
                    kind: task.kind,
                    label: task.label.clone(),
                    reason: format!("evaluation order: {}", task.target),
                    smt: session.transcript().map(str::to_owned),
                });
            }
            if task.has_pre || task.has_post {
                scope.decoding_cti();
            }
            let pre = if task.has_pre {
                decode_state_with_card(enc, session, "s_cur", None, &[], abstract_card).ok()
            } else {
                None
            };
            let post = if task.has_post {
                decode_state_with_card(
                    enc,
                    session,
                    "s_next",
                    task.action,
                    &task.step_args,
                    abstract_card,
                )
                .ok()
            } else {
                None
            };
            VcResult::Failed(Failure {
                kind: task.kind,
                label: task.label.clone(),
                action: task.action,
                target: task.target.clone(),
                cti: Cti { pre, post },
                smt: session.transcript().map(str::to_owned),
            })
        }
        Ok((CheckSat::Unknown(reason), _)) => VcResult::Unknown(UnknownObligation {
            kind: task.kind,
            label: task.label.clone(),
            reason,
            smt: session.transcript().map(str::to_owned),
        }),
        Err(e) => {
            let msg = match session.transcript() {
                Some(t) => format!("{e}\n--- smt-lib2 ---\n{t}"),
                None => e,
            };
            VcResult::Error(msg)
        }
    }
}

fn attach_transcript_on_err<T>(res: Result<T, String>, session: &Session) -> Result<T, String> {
    res.map_err(|e| match session.transcript() {
        Some(t) => format!("{e}\n--- smt-lib2 ---\n{t}"),
        None => e,
    })
}

/// Replaces whole-identifier occurrences of `from` with `to` in an SMT-LIB2 string,
/// skipping string literals (`"..."` with `""` escapes), quoted symbols (`|...|`), and
/// line comments (`;...\n`).
pub(crate) fn replace_ident(input: &str, from: &str, to: &str) -> String {
    let bytes = input.as_bytes();
    let fbytes = from.as_bytes();
    let mut out = Source::from(String::with_capacity(input.len()));
    let mut i = 0;
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    while i < bytes.len() {
        if bytes[i] == b'"' {
            // SMT-LIB2 string literal: `""` is an escaped quote inside the literal.
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'"' {
                    i += 1;
                    if i < bytes.len() && bytes[i] == b'"' {
                        i += 1;
                        continue;
                    }
                    break;
                }
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i] == b'|' {
            // SMT-LIB2 quoted symbol: verbatim until matching `|`.
            let start = i;
            i += 1;
            while i < bytes.len() {
                let b = bytes[i];
                i += 1;
                if b == b'|' {
                    break;
                }
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i] == b';' {
            // SMT-LIB2 line comment.
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i..].starts_with(fbytes) {
            let before_ok = i == 0 || !is_id(bytes[i - 1]);
            let after_i = i + fbytes.len();
            let after_ok = after_i == bytes.len() || !is_id(bytes[after_i]);
            if before_ok && after_ok {
                out.push_str(to);
                i = after_i;
                continue;
            }
        }
        // Preserve multi-byte UTF-8 characters safely.
        let Some(ch) = input[i..].chars().next() else { break };
        out.push(ch);
        i += ch.len_utf8();
    }
    out.into_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ProveEvent;

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn empty_init_progress_survives_worker_pool_failure() {
        let source = include_str!("../../spock/tests/fixtures/init_nonempty/mixed.spock");
        let program =
            spock_types::load_all("test.spock", source, Some("short_circuit")).expect("valid spec");
        let options = ProveOptions { workers: 1, no_cache: true, ..ProveOptions::default() };
        let events = std::sync::Mutex::new(Vec::new());
        let observer = |event| events.lock().expect("recorder lock").push(event);
        let report = prove_smt_body(
            &program,
            &options,
            &ProveProgress::new(&observer),
            Instant::now(),
            |builder| {
                builder.spawn_handler(|_| Err(std::io::Error::other("worker refused"))).build()
            },
        );
        assert!(
            matches!(&report.outcome, ProveOutcome::Error { message, .. }
            if message.contains("worker refused")),
            "{report:#?}"
        );
        assert_eq!(report.failed, 1);
        let events = events.into_inner().expect("recorder lock");
        let planned =
            events.iter().skip_while(|e| matches!(e, ProveEvent::Phase(_))).collect::<Vec<_>>();
        let [
            ProveEvent::Planned(plan),
            ProveEvent::Phase(ProvePhase::Solving),
            ProveEvent::ObligationStarted { id, kind: ObligationKind::InitNonEmpty, label },
            ProveEvent::ObligationFinished {
                id: end,
                kind: ObligationKind::InitNonEmpty,
                label: end_label,
                outcome: ObligationOutcome::Failed,
                finished: 1,
            },
        ] = planned.as_slice()
        else {
            panic!("only NV0 should run before the pool fails: {events:#?}");
        };
        assert_eq!(plan.obligations(), report.obligations);
        assert!(plan.queued > 1);
        assert_eq!(id.index(), 0);
        assert_eq!(id, end);
        assert_eq!(label, end_label);
    }

    #[test]
    fn solver_errors_finish_their_obligation_and_later_obligations_still_run() {
        let source = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 5; Self { x: self.x + 1 } }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 5 }
}
model m { init = State::init; next = State::step; deadlock = false; invariants = [State::bounded]; }
"#;
        let program = spock_types::load_all("test.spock", source, Some("m")).expect("valid spec");
        let options = ProveOptions { workers: 1, no_cache: true, ..ProveOptions::default() };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let Plan { mut tasks, .. } = build_tasks(&enc, &[], Scope::Full);
        assert!(!tasks.is_empty());
        // A query naming an undeclared constant: z3 answers it with an error, not a verdict.
        tasks.insert(
            0,
            VcTask {
                kind: ObligationKind::SafetyInvariant,
                label: "broken query".to_owned(),
                action: None,
                target: "broken".to_owned(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: "(assert undeclared_constant)\n".to_owned(),
                has_pre: false,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            },
        );

        let events = std::sync::Mutex::new(Vec::new());
        let observer = |event| events.lock().expect("recorder lock").push(event);
        let progress = ProveProgress::new(&observer);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &progress,
            rayon::ThreadPoolBuilder::build,
        )
        .expect("a pool");
        let events = events.into_inner().expect("recorder lock");

        assert!(matches!(&results[0], VcResult::Error(m) if m.contains("undeclared_constant")));
        assert!(results[1..].iter().all(|r| matches!(r, VcResult::Proved(ProofSource::Solver))));
        assert_eq!(events.first(), Some(&ProveEvent::Phase(ProvePhase::Solving)));
        let finished = events
            .iter()
            .filter_map(|event| match event {
                ProveEvent::ObligationFinished { id, outcome, finished, .. } => {
                    Some((id.index(), outcome.clone(), *finished))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(finished.len(), tasks.len());
        for (position, (index, outcome, count)) in finished.iter().enumerate() {
            assert_eq!(*count, position + 1);
            assert_eq!(*outcome, results[*index].progress_outcome());
        }
        let broken = finished.iter().find(|(index, ..)| *index == 0).expect("broken finished");
        assert!(
            matches!(&broken.1, ObligationOutcome::Error { message } if message.contains("undeclared_constant")),
            "{events:#?}"
        );
    }

    #[test]
    fn written_fields_detects_stutter_partial_update_and_fallback() {
        assert_eq!(written_fields("s_cur", 2, 3), Some(0));
        assert_eq!(
            written_fields("(mk_T_2 (T_2_f0 s_cur) (+ (T_2_f1 s_cur) 1) (T_2_f2 s_cur))", 2, 3),
            Some(0b010)
        );
        assert_eq!(
            written_fields("(mk_T_2 (T_2_f0 s_cur) (T_2_f1 s_cur) (T_2_f2 s_cur))", 2, 3),
            Some(0)
        );
        // Arbitrary non-constructor expression falls back conservatively to None (all written).
        assert_eq!(written_fields("(helper s_cur)", 2, 3), None);
    }

    #[test]
    fn read_fields_tracks_field_accesses_and_falls_back_on_raw_state_or_skolems() {
        let pred = NamedPred {
            name: "p".into(),
            smt: "(and (= (T_2_f0 s_cur) 1) (> (T_2_f2 s_cur) 0))".into(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&pred, 2, 3), Some(0b101));

        // Passing `s_cur` directly to a helper function falls back conservatively.
        let raw = NamedPred {
            name: "p".into(),
            smt: "(fn_7 s_cur)".into(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&raw, 2, 3), None);

        // Skolemized predicates (`choose`, `.min()`) fall back conservatively.
        let sk = NamedPred {
            name: "p".into(),
            smt: "(= (T_2_f0 s_cur) choose_1)".into(),
            skolems: vec![Skolem::constant("choose_1".into(), "Int".into())],
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&sk, 2, 3), None);
    }
}
