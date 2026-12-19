//! The `spock` command. `check` (also bare `spock`) and `prove` run the same model suite
//! (RFD0021): recursive `./spec` discovery or explicit paths, selection, one worker budget,
//! and typed expectation assessment. `--ignore-expect` gives raw actual-outcome exits.
//! `--json` keeps each engine's actual report as JSON lines. `trace` never grades
//! conformance by model expectations.

mod arms;
mod cases;
mod certificate;
#[cfg(feature = "experimental-certified-run")]
mod certified_strict;
mod cloud_cmd;
mod config;
mod contracts;
mod cover_walks;
mod daemon_cmd;
mod dst_wasm;
mod fmt_cmd;
mod generate;
mod init_cmd;
mod inputs;
mod lint_cmd;
mod mcp_cmd;
mod migrate_cmd;
mod proof_progress;
mod prove;
mod reach_cmd;
mod source;
mod specs;
mod suite;
mod test_cmd;
mod trace;
mod types_cmd;
mod types_rust;
mod ui;
mod w60;
mod walk_cmd;
mod x_cmd;

use std::{path::PathBuf, process::ExitCode};

use clap::Parser as _;
use spock_engine::{Options, Outcome};
use spock_ir::Program;
use spock_report::{Sources, json};
use spock_syntax::Span;

/// The exit code for an error in the spec, as TLC's.
const SPEC_ERROR: u8 = 150;

/// spock's skill for coding agents, which `spock skill` prints.
const SKILL: &str = include_str!("../SKILL.md");

/// 🖖 Spock: a modern, statically typed, natively compiled model checking and proof language.
///
/// With no subcommand, runs `spock check` with the same arguments: every model under `./spec`,
/// or the paths and options passed directly, as `spock`, `spock specs/`, or `spock --filter foo`.
#[derive(clap::Parser)]
#[command(
    name = "spock",
    version = concat!(env!("CARGO_PKG_VERSION"), " (", env!("SPOCK_COMMIT"), ")"),
    args_conflicts_with_subcommands = true
)]
struct Cli {
    #[command(subcommand)]
    command: Option<Command>,
    #[command(flatten)]
    check: CheckArgs,
}

#[derive(clap::Subcommand)]
enum Command {
    /// Create a commented spock.toml without replacing an existing file.
    Init(init_cmd::Args),
    /// Check every selected model against its expectation; defaults to recursive ./spec.
    ///
    /// Explicit search is unreduced by default. Use --coi or --por to opt in, or --reduce
    /// for both. --exact overrides these flags.
    /// Use --gpu for Metal/CUDA acceleration or --symbolic for bounded SMT checking.
    /// Abstract models are proved automatically.
    Check(CheckArgs),
    /// Prove every selected model by induction via SMT; defaults to recursive ./spec.
    ///
    /// Reports obligations, counterexamples-to-induction (CTIs), and assesses each model's
    /// expectation.
    Prove(prove::ProveArgs),
    /// Experimental. Run `test name { .. }` blocks against real code (WASI DST or model-driven testing).
    ///
    /// Defaults to recursive `./spec`. Supports `mode = dst` (universal deterministic WASI P1/P2
    /// simulation built into `spock` for Rust, Go, Python, Ruby, TypeScript, BEAM, Zig, and C,
    /// plus native runtimes) and `mode = drive` (closed-loop model-driven testing over
    /// JSON stdio with automatic ddmin counterexample shrinking).
    Test(test_cmd::TestArgs),
    /// Validate or generate implementation traces against a `.spock` model.
    ///
    /// Pass `spock trace <spec> <trace>` (or `-` for stdin) to validate NDJSON traces emitted
    /// by your test suite, or `spock trace gen <spec>` to generate valid concrete traces.
    /// Use `spock trace drive` for streamed testing. Validation runs locally.
    Trace(trace::TraceCommand),
    /// Find modeling bugs and state-space bloat, with concrete fixes and verification hints.
    Lint(lint_cmd::LintArgs),
    /// Migrate a TLA+ (.tla + .cfg) or Quint (.qnt) spec into statically typed `.spock`.
    ///
    /// Infers static types (atoms, enums, Option<T>, tagged variants, ranges), normalizes
    /// relational actions into functional Spock actions, and applies semantics-preserving
    /// optimizations.
    Migrate(migrate_cmd::MigrateArgs),
    /// Format .spock files; without paths, recursively format ./spec.
    ///
    /// Use --check for CI, or - to format stdin to stdout. Invalid source is never written.
    Fmt(fmt_cmd::Args),
    /// Emit TypeScript types for the JSON trace of a model of a `.spock` file.
    Types(types_cmd::TypesArgs),
    /// Walk a model of a `.spock` file at random: from an initial state, at most `--steps`
    /// steps, each chosen by `--seed`: an action with a move, then one of its moves. Prints the walk
    /// as `spock check --json` prints a behavior, so its actions and arguments are a test's
    /// inputs. The same binary, spec, model and seed give the same walk.
    Walk(walk_cmd::WalkArgs),
    /// Replay a behavior's inputs in a model of a `.spock` file, then search, for each place of
    /// the replay, for a shortest behavior to a state the rest of the inputs replay from. A
    /// shrinker swaps a prefix of a long failing input for it (the model jump).
    Reach(reach_cmd::ReachArgs),
    /// Work with the case files `spock check --cover F --cases DIR` writes.
    Cases(cases::CasesArgs),
    /// Discover model-derived test opportunities; search explicitly or select one ID.
    Generate(generate::Args),
    /// Manage the local Spock daemon (warm JIT cache, file-watching pre-warmer, OOM watchdog).
    Daemon(daemon_cmd::DaemonArgs),
    /// Serve the Model Context Protocol (MCP) over stdio, backed by the local daemon.
    Mcp(mcp_cmd::McpArgs),
    /// Serve the language server (LSP) on stdin/stdout for editor integration.
    Lsp,
    /// Print Spock's SKILL.md guide for coding agents.
    ///
    /// Install: mkdir -p ~/.agents/skills/spock && spock skill > ~/.agents/skills/spock/SKILL.md
    Skill,
    /// Developer and diagnostic utilities (IR inspection, TS trace types, SMT dumps, host memory).
    #[command(hide = true)]
    X(x_cmd::XArgs),
    /// Connect to and manage a remote `spock cloud` deployment.
    #[command(hide = true)]
    Cloud(cloud_cmd::CloudArgs),
}

/// What `spock check --cover` covers.
#[derive(clap::ValueEnum, Clone, Copy, PartialEq, Eq)]
enum Cover {
    /// Experimental ordered ghost predicates. Requires --experimental-history-goals.
    #[cfg(feature = "experimental-history-goals")]
    History,
    /// Experimental whole-action refusals. Requires --experimental-negated-guards.
    NegatedGuards,
    /// Each guard of each action of `next` (`require`s, a conjunction's parts apart): a
    /// state where that guard alone disables an input (RFD0016). Unproven: the testbed eval
    /// (3c and its addendum) had too few targets to show its witnesses find bugs sooner than
    /// walks.
    Guards,
    /// Each plausible wrong version of what an action of `next` writes (a bound off by one,
    /// max for min, a condition or update left out): a state where the action takes an input
    /// and the wrong version would write something else (RFD0016). The testbed eval's
    /// addendum found its witnesses find bugs sooner than walks; which wrong versions matter,
    /// one operator at a time, is unproven.
    Writes,
}

#[cfg(feature = "experimental-history-goals")]
#[derive(clap::Args)]
struct HistoryArgs {
    /// Experimental. Enable --cover history for the model's ordered ghost predicates.
    #[arg(long, requires = "cover")]
    experimental_history_goals: bool,
    /// Experimental. Maximum distinct witnesses retained per history stage (default 8).
    #[arg(long, value_name = "K", requires = "experimental_history_goals")]
    history_seeds: Option<std::num::NonZeroUsize>,
    /// Experimental. Distinct-state budget per stage, checked between levels (defaults to --max-distinct).
    #[arg(long, value_name = "N", requires = "experimental_history_goals")]
    history_stage_max_distinct: Option<std::num::NonZeroU64>,
}

#[derive(clap::Args)]
#[cfg_attr(feature = "experimental-diagnostics", command(group(
    clap::ArgGroup::new("diagnostic_output")
        .args(["diagnostics", "diagnostics_json"])
        .multiple(true)
        .conflicts_with_all(["arms", "cover", "certificate", "ir", "ir_json", "symbolic"])
)))]
struct CheckArgs {
    #[command(flatten)]
    suite: suite::SuiteArgs,
    /// Experimental proof_only certification with the stock Lean kernel. No Rust search.
    #[cfg(feature = "experimental-certified-run")]
    #[arg(long, value_enum, num_args=0..=1, require_equals=true, default_missing_value="auto",
        conflicts_with="experimental_certified_run")]
    experimental_certify: Option<certified_strict::proof::Strategy>,
    /// Experimental. Replay a previously returned proof_only counterexample.
    #[cfg(feature = "experimental-certified-run")]
    #[arg(long, requires = "experimental_certify", value_name = "FILE")]
    witness: Option<PathBuf>,
    /// Experimental. Request safety for every positive size of this atom carrier.
    #[cfg(feature = "experimental-certified-run")]
    #[arg(long, requires = "experimental_certify", value_name = "CARRIER")]
    family: Option<String>,
    /// Experimental: check one local file and model, then certify the actual result with Lean.
    #[cfg(feature = "experimental-certified-run")]
    #[arg(long)]
    experimental_certified_run: bool,
    /// Experimental: with --experimental-certified-run, exit 0 only for a complete, accepted
    /// certificate (1 certified violation, 15 incomplete, 150 any evidence failure).
    #[cfg(feature = "experimental-certified-run")]
    #[arg(long, requires = "experimental_certified_run")]
    experimental_require_certification: bool,
    /// Enumerate admitted byte inputs for one model instead of searching states.
    #[arg(long, alias = "experimental-contract-feasibility",
        conflicts_with_all = ["symbolic", "gpu", "cover", "arms", "ir", "ir_json",
        "certificate", "json", "quiet", "filter", "max_distinct", "coi", "por", "reduce"])]
    contract_feasibility: bool,
    /// With --contract-feasibility, check the body and postcondition on each admitted input.
    #[arg(long, alias = "experimental-contract-provider", requires = "contract_feasibility")]
    contract_provider: bool,
    /// Check the first N byte inputs (0..=256). A partial pass is inconclusive.
    #[arg(long, requires = "contract_feasibility", value_parser = clap::value_parser!(u16).range(0..=256))]
    contract_limit: Option<u16>,
    /// After a check that passes, write a certificate that the model refines one of its
    /// `refines` specs to FILE (F0014): the reachable graph, each state's image, and a ranking
    /// per fairness condition of the spec, with the model's IR, as JSON. One model of one
    /// file, without constraints, symmetry or view.
    #[arg(long, value_name = "FILE", conflicts_with_all = ["symbolic", "gpu", "cover", "ir"])]
    certificate: Option<std::path::PathBuf>,
    /// Write the model's IR to FILE as JSON (`spock_ir::Program`'s serde form) and check
    /// nothing: the program a certificate embeds (F0014).
    #[arg(long, value_name = "FILE", conflicts_with_all = ["symbolic", "gpu", "cover", "ir", "certificate"])]
    ir_json: Option<std::path::PathBuf>,
    /// With `--certificate`, which of the model's `refines` to certify, from 0.
    #[arg(long, value_name = "N", default_value_t = 0, requires = "certificate")]
    refinement: usize,
    #[command(flatten)]
    config: config::Args,
    #[command(flatten)]
    cloud: cloud_cmd::CloudTargetArgs,
    /// Stop with an error once N distinct states are found.
    #[arg(long, value_name = "N")]
    max_distinct: Option<u64>,
    /// Print the selected models' IR instead of checking them.
    #[arg(long, conflicts_with_all = ["json", "quiet"])]
    ir: bool,
    /// Stop cleanly with "Out of available memory" if memory exceeds SIZE (e.g. `16G`, `4096M`,
    /// `75%`; host available-RAM safety reserve is always enforced).
    #[arg(long, value_name = "SIZE")]
    max_memory: Option<String>,
    /// Run GPU-accelerated bit-packed model checking when eligible, falling back to CPU.
    #[arg(long, conflicts_with_all = ["symbolic", "no_gpu"])]
    gpu: bool,
    /// Use CPU checking even when spock.toml requests GPU acceleration.
    #[arg(long)]
    no_gpu: bool,
    /// Run bounded symbolic model checking via SMT instead of explicit-state search.
    #[arg(long)]
    symbolic: bool,
    /// Maximum step depth for `--symbolic`.
    #[arg(long, value_name = "N", default_value_t = 10)]
    depth: usize,
    /// SMT solver for `--symbolic` (`z3` or `cvc5`).
    #[arg(long, value_enum, default_value_t = prove::SolverArg::Z3)]
    solver: prove::SolverArg,
    /// Per-query solver timeout in seconds for `--symbolic`.
    #[arg(long, value_name = "SECS", default_value_t = 30)]
    timeout: u64,
    /// Print the SMT-LIB2 transcript when running `--symbolic`.
    #[arg(long, hide = true)]
    dump_smt: bool,
    /// After a check that passes, find a shortest behavior to each goal of the families
    /// listed, inputs for implementation tests (RFD0016), and list the actions no reachable
    /// state takes. Runs on the CPU engine, without the cache. Under a symmetry each witness
    /// is a real behavior; under constraints, what isn't reached is unreachable within them,
    /// not unreachable. A comma-separated list (`--cover guards,writes`) finds every family's
    /// goals in one search. (Action goals, `--cover actions`, left the trunk on Dec 8: branch
    /// `exp/actions`.)
    #[arg(
        long,
        value_enum,
        value_name = "WHAT",
        value_delimiter = ',',
        conflicts_with_all = ["symbolic", "gpu"]
    )]
    cover: Vec<Cover>,
    #[cfg(feature = "experimental-history-goals")]
    #[command(flatten)]
    history: HistoryArgs,
    /// Experimental. Allow --cover negated-guards to search for concrete model refusals.
    #[arg(long, requires = "cover")]
    experimental_negated_guards: bool,
    /// With `--cover`, write each reached goal's case to DIR as `<goal id>.json`: its
    /// inputs, each expected taken or refused, for implementation tests; and the manifest
    /// `goals.json`, every goal with its status and case. A case already there is never
    /// replaced: a run that gives its goal different inputs keeps it and exits 21. A run the
    /// budget stopped writes what it reached; a larger budget adds the rest. `spock cases
    /// check DIR` re-checks the cases against the spec.
    #[arg(long, value_name = "DIR", requires = "cover")]
    cases: Option<std::path::PathBuf>,
    /// With `--cover`, search the goals by one random walk with this seed instead of the
    /// state space: a goal is reached when the walk passes a state where it holds. Nothing
    /// is complete, so a goal the walk misses is `budget_exhausted`. Goal ids are the
    /// search's. Measures how often walks reach what covers aim at (eval 3c's reach gate).
    /// The JSON report adds `walk`: what each step was offered and took.
    #[arg(long, value_name = "SEED", requires = "cover", group = "walks")]
    walk_seed: Option<u64>,
    /// `--walk-seed` for many seeds in one run, `A..B` (B left out) or `A..=B`: the goals
    /// are generated and compiled once, then each walk is taken. Prints one JSON line per
    /// seed, in order, each the report `--walk-seed` gives for that seed alone (`seconds`
    /// aside: a walk's own time, the first's with the goals' generation). Needs `--json`.
    #[arg(
        long,
        value_name = "A..B",
        value_parser = cover_walks::parse_seeds,
        requires_all = ["cover", "json"],
        group = "walks",
        conflicts_with = "cases"
    )]
    walk_seeds: Option<cover_walks::Seeds>,
    /// As `--walk-seeds`, with each walk read from FILE (`-` for stdin), one JSON object a
    /// line: `{"seed": S, "steps": N, "weights": {"ACTION": N}}`, where `steps` and `weights`
    /// default to `--walk-steps` and `--walk-weight`. For walks with weights of their own.
    #[arg(
        long,
        value_name = "FILE",
        requires_all = ["cover", "json"],
        group = "walks",
        conflicts_with = "cases"
    )]
    walk_plans: Option<PathBuf>,
    /// With `--walk-seeds` or `--walk-plans`, print each walk's line without witnesses:
    /// `{"seed", "outcome", "reached": [goal ids], "walk"}`, `reached` being the ids of the
    /// goals the full report gives as reached (an action's when the walk takes it), in its
    /// order. Its lines are about a hundredth the size of the full report's.
    #[arg(long, requires = "walks")]
    walk_brief: bool,
    /// The walk's most steps, with `--walk-seed`.
    #[arg(long, value_name = "N", default_value_t = 60, requires = "walks")]
    walk_steps: u32,
    /// The walk's action weights, `ACTION=N`, with `--walk-seed` (as `spock walk --weight`).
    #[arg(long = "walk-weight", value_name = "ACTION=N", requires = "walks")]
    walk_weights: Vec<String>,
    /// Also report each arm of the model's decisions (an `if` that isn't a `require`, a
    /// `match`, in actions and in the functions they call) and whether a reachable state's
    /// step takes it. Runs without the cache. A report of reach, not a test goal.
    #[arg(long, conflicts_with_all = ["cover", "symbolic", "gpu"])]
    arms: bool,
    /// Project provably dead State fields (including dead trait subfields) out of explicit-state
    /// BFS for safety + deadlock models, replaying genuine concrete traces on violation.
    #[arg(long, conflicts_with = "symbolic")]
    coi: bool,
    /// Enable safety + deadlock BFS Ample-Set Partial-Order Reduction (C0/C1/C2/C3-BFS proviso).
    #[arg(long, conflicts_with = "symbolic")]
    por: bool,
    /// Shorthand enabling both `--coi` and `--por` state-space reductions.
    #[arg(long, conflicts_with = "symbolic")]
    reduce: bool,
    /// Keep explicit search unreduced (the default), overriding --coi, --por and --reduce.
    #[arg(long, conflicts_with = "symbolic")]
    exact: bool,
    /// Disable Cone-of-Influence dead-field projection.
    #[arg(long, hide = true, conflicts_with = "symbolic")]
    no_coi: bool,
    /// Disable BFS Ample-Set Partial-Order Reduction.
    #[arg(long, hide = true, conflicts_with = "symbolic")]
    no_por: bool,
}

impl CheckArgs {
    /// Return (COI, POR). Each negative flag overrides only its own reduction.
    fn reductions(&self) -> (bool, bool) {
        let coi = (self.coi || self.reduce) && !self.no_coi && !self.exact;
        let por = (self.por || self.reduce) && !self.no_por && !self.exact;
        (coi, por)
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    #[cfg(feature = "experimental-compat-profile")]
    eprintln!(
        "warning: experimental upstream-compatible profile; struct patterns in `let` are admitted \
         and execution under it is unverified"
    );
    match cli.command {
        Some(Command::Init(args)) => init_cmd::run(args),
        Some(Command::Check(args)) => check(args),
        Some(Command::Prove(args)) => prove::run(args),
        Some(Command::Trace(args)) => trace::command(args),
        Some(Command::Types(args)) => types_cmd::run(args),
        Some(Command::Walk(args)) => walk_cmd::run(args),
        Some(Command::Reach(args)) => reach_cmd::run(args),
        Some(Command::Lint(args)) => lint_cmd::run(args),
        Some(Command::Cases(args)) => cases::run(args),
        Some(Command::Generate(args)) => generate::run(args),
        Some(Command::Test(args)) => test_cmd::run(args),
        Some(Command::Migrate(args)) => migrate_cmd::run(args),
        Some(Command::Fmt(args)) => fmt_cmd::run(args),
        Some(Command::Daemon(args)) => daemon_cmd::run(args),
        Some(Command::Mcp(args)) => mcp_cmd::run(args),
        Some(Command::Lsp) => spock_lsp::serve_stdio(),
        Some(Command::Skill) => {
            print!("{SKILL}");
            ExitCode::SUCCESS
        }
        Some(Command::X(args)) => x_cmd::run(args),
        Some(Command::Cloud(args)) => cloud_cmd::run(args),
        None => check(cli.check),
    }
}

/// A spec that didn't load: what to print for people, and the first error, for a report.
struct NotLoaded {
    /// Every error, rendered.
    text: String,
    message: String,
    location: Option<json::Location>,
}

/// The spec at `spec`, and its `model` (or its only model) as a program, with the root
/// inferred from `spec` (RFD0020).
fn load(spec: &str, model: Option<&str>) -> Result<(String, Program), NotLoaded> {
    load_with(spec, model, None, spock_types::Constants::Bound)
}

/// Single-model tools use the same fixed import-root policy as suites (RFD0020).
fn load_with_root(
    spec: &str,
    model: Option<&str>,
    root: Option<&std::path::Path>,
    color: bool,
) -> Result<(String, Program), NotLoaded> {
    let mode = LoadMode::Ordinary(spock_types::Constants::Bound);
    load_mode_with_color(spec, model, root, mode, color)
        .map(|(source, program, _)| (source, program))
}

/// Prints a loaded model's warnings (a `symmetry` the code may break) to stderr.
fn print_warnings(warnings: &[spock_types::Warning], spec: &str, source: &str) {
    print_warnings_with_color(warnings, spec, source, in_color(&std::io::stderr()));
}

fn print_warnings_with_color(
    warnings: &[spock_types::Warning],
    spec: &str,
    source: &str,
    color: bool,
) {
    for warning in warnings {
        let one = std::slice::from_ref(&warning.diagnostic);
        eprint!("{}", spock_report::diagnostics(one, spec, source, color));
    }
}

/// The `warnings` of a JSON report (F0008, `warnings` in the checker's JSON): what the model
/// may get wrong without failing to load, such as a `choose` that may break its symmetry.
/// The answer beside them may be wrong because of them; the exit code doesn't change.
fn warnings_json(spec: &str, source: &str, warnings: &[spock_types::Warning]) -> serde_json::Value {
    warnings
        .iter()
        .map(|w| {
            let d = &w.diagnostic;
            let at = match &d.file {
                Some(path) if path != spec => {
                    let imported = std::fs::read_to_string(path).unwrap_or_default();
                    // The import may have changed since loading. A stale byte offset
                    // inside a UTF-8 character cannot be used to compute a location.
                    let offset = (d.span.lo as usize).min(imported.len());
                    imported.is_char_boundary(offset).then(|| location(path, &imported, d.span))
                }
                _ => Some(location(spec, source, d.span)),
            };
            serde_json::json!({
                "code": w.code,
                "message": d.message,
                "location": at,
                "fix": w.fix,
                "verify": w.verify,
            })
        })
        .collect()
}

fn load_with(
    spec: &str,
    model: Option<&str>,
    root: Option<&std::path::Path>,
    constants: spock_types::Constants,
) -> Result<(String, Program), NotLoaded> {
    load_mode(spec, model, root, LoadMode::Ordinary(constants))
        .map(|(source, program, _)| (source, program))
}

enum LoadMode {
    Ordinary(spock_types::Constants),
    ContractFeasibility,
}

fn load_mode(
    spec: &str,
    model: Option<&str>,
    root: Option<&std::path::Path>,
    mode: LoadMode,
) -> Result<(String, Program, Vec<spock_types::Contract>), NotLoaded> {
    load_mode_with_color(spec, model, root, mode, in_color(&std::io::stderr()))
}

// RFD0020 infers imports from the invocation path, before resolving links.
fn source_root(
    spec: &str,
    root: Option<&std::path::Path>,
) -> Result<spock_types::SourceRoot, spock_types::SourceRootError> {
    match root {
        Some(dir) => Ok(spock_types::SourceRoot::new(dir)),
        None => spock_types::SourceRoot::infer_on_disk(spec),
    }
}

fn load_mode_with_color(
    spec: &str,
    model: Option<&str>,
    root: Option<&std::path::Path>,
    mode: LoadMode,
    color: bool,
) -> Result<(String, Program, Vec<spock_types::Contract>), NotLoaded> {
    let source = std::fs::read_to_string(spec).map_err(|err| NotLoaded {
        text: format!("{spec}: {err}\n"),
        message: err.to_string(),
        location: None,
    })?;
    let root = source_root(spec, root).map_err(|error| NotLoaded {
        text: format!("{spec}: {error}\n"),
        message: error.to_string(),
        location: None,
    })?;
    let entry =
        spock_types::Entry { path: spec, source: &source, root: &root, files: &spock_report::Disk };
    let loaded = match mode {
        LoadMode::Ordinary(mode) => {
            spock_types::load_entry(entry, model, mode).map(|loaded| (loaded, Vec::new()))
        }
        LoadMode::ContractFeasibility => spock_types::load_contracts(entry, model),
    };
    let diagnostics = match loaded {
        Ok((loaded, contracts)) => {
            print_warnings_with_color(&loaded.warnings, spec, &source, color);
            return Ok((source, loaded.program, contracts));
        }
        Err(diagnostics) => diagnostics,
    };
    let text = spock_report::diagnostics(&diagnostics, spec, &source, color);
    // A report has one outcome, the first error; the text has every one.
    let Some(first) = diagnostics.first() else {
        return Err(NotLoaded {
            text: format!("{spec}: model loading failed without a diagnostic\n"),
            message: "model loading failed without a diagnostic".to_owned(),
            location: None,
        });
    };
    let location = Some(match &first.file {
        Some(path) if path != spec => {
            location(path, &std::fs::read_to_string(path).unwrap_or_default(), first.span)
        }
        _ => location(spec, &source, first.span),
    });
    Err(NotLoaded { text, message: first.message.clone(), location })
}

#[cfg(feature = "experimental-certified-run")]
fn certified_run() -> ExitCode {
    let result = std::env::current_exe().and_then(|exe| {
        std::process::Command::new("python3")
            .args(["-I", "-B", "-c", include_str!("certified_run.py")])
            .arg(exe)
            .args(std::env::args_os().skip(1))
            .status()
    });
    if let Ok(status) = &result
        && let Some(code) = status.code().and_then(|n| u8::try_from(n).ok())
    {
        return ExitCode::from(code);
    }
    eprintln!("uncertified: collector failed {result:?}");
    ExitCode::FAILURE
}

fn check(args: CheckArgs) -> ExitCode {
    #[cfg(feature = "experimental-certified-run")]
    if let Some(strategy) = args.experimental_certify {
        return certified_strict::proof::run(&args, strategy);
    }
    #[cfg(feature = "experimental-certified-run")]
    if args.experimental_certified_run {
        if args.experimental_require_certification {
            return certified_strict::run(
                &args.suite.paths,
                args.suite.model.as_deref(),
                args.suite.root.as_deref(),
            );
        }
        return certified_run();
    }
    #[cfg(feature = "experimental-history-goals")]
    {
        if args.cover.contains(&Cover::History) {
            if !args.history.experimental_history_goals {
                eprintln!("error: --cover history requires --experimental-history-goals");
                return ExitCode::from(2);
            }
            if args.walk_seed.is_some() || args.walk_seeds.is_some() || args.walk_plans.is_some() {
                eprintln!("error: --cover history does not support walks");
                return ExitCode::from(2);
            }
        } else if args.history.experimental_history_goals {
            eprintln!("error: --experimental-history-goals requires --cover history");
            return ExitCode::from(2);
        }
    }
    if args.cover.contains(&Cover::NegatedGuards) {
        if !args.experimental_negated_guards {
            eprintln!("error: --cover negated-guards requires --experimental-negated-guards");
            return ExitCode::from(2);
        }
        if args.walk_seed.is_some() || args.walk_seeds.is_some() || args.walk_plans.is_some() {
            eprintln!("error: --cover negated-guards does not support walks");
            return ExitCode::from(2);
        }
    }
    let defaults = match config::load(&args.config) {
        Ok(defaults) => defaults,
        Err(error) => {
            if args.suite.json {
                eprintln!("{}", json_stderr_error(&error.to_string()));
            } else {
                eprintln!("error: {error}");
            }
            return ExitCode::from(SPEC_ERROR);
        }
    };
    // Fork-only checks have no cloud request representation. A saved default
    // must not turn them into an ordinary remote check.
    if args.cloud.cloud
        && (args.contract_feasibility
            || !args.cover.is_empty()
            || args.arms
            || args.certificate.is_some()
            || args.ir_json.is_some()
            || args.ir)
    {
        return check_target_error(args.suite.json);
    }
    if args.contract_feasibility {
        return contracts::check(
            args.suite,
            args.contract_limit.unwrap_or(256),
            args.contract_provider,
        );
    }
    if !args.cover.is_empty() || args.arms || args.certificate.is_some() || args.ir_json.is_some() {
        let max_distinct = args.max_distinct.or(defaults.max_distinct);
        return check_one(args, max_distinct);
    }
    if args.ir {
        return suite::inspect(args.suite, args.symbolic);
    }

    match cloud_cmd::resolve_target(args.cloud) {
        Ok(cloud_cmd::Target::Cloud(cfg)) => {
            if args.max_memory.is_some() {
                return check_target_error(args.suite.json);
            }
            let (coi, por) = args.reductions();
            return cloud_cmd::execute_check(
                &cfg,
                &args.suite,
                cloud_cmd::CloudCheckOptions {
                    max_distinct: args.max_distinct.or(defaults.max_distinct),
                    symbolic: args.symbolic,
                    depth: args.depth,
                    solver: args.solver.as_str(),
                    timeout: args.timeout,
                    dump_smt: args.dump_smt,
                    coi,
                    por,
                },
            );
        }
        Ok(cloud_cmd::Target::Local) => {}
        Err(error) => {
            if args.suite.json {
                eprintln!("{}", json_stderr_error(&error));
            } else {
                eprintln!("error: {error}");
            }
            return ExitCode::from(SPEC_ERROR);
        }
    }
    let max_memory_bytes = match check_memory_limit(args.max_memory.as_deref(), args.suite.json) {
        Ok(limit) => limit,
        Err(exit) => return exit,
    };
    let engine = if args.symbolic {
        suite::run::Engine::Symbolic(suite::run::SymbolicSettings {
            solver: args.solver.into(),
            depth: args.depth,
            timeout: std::time::Duration::from_secs(args.timeout),
            dump_smt: args.dump_smt,
        })
    } else {
        let (coi, por) = args.reductions();
        suite::run::Engine::Explicit {
            gpu: defaults.gpu(args.gpu, args.no_gpu, args.symbolic),
            max_distinct: args.max_distinct.or(defaults.max_distinct),
            max_memory_bytes,
            coi,
            por,
            proof: suite::run::ProofSettings::default(),
        }
    };
    suite::execute(args.suite, engine, suite::CommandKind::Check)
}

fn check_target_error(json: bool) -> ExitCode {
    let message = "this check requires local execution. Use --local instead of --cloud";
    if json {
        eprintln!("{}", json_stderr_error(message));
    } else {
        eprintln!("error: {message}");
    }
    ExitCode::from(SPEC_ERROR)
}

fn check_memory_limit(raw: Option<&str>, json: bool) -> Result<Option<u64>, ExitCode> {
    raw.map(spock_engine::memory::parse_size).transpose().map_err(|error| {
        if json {
            eprintln!("{}", json_stderr_error(&error));
        } else {
            eprintln!("error: invalid --max-memory: {error}");
        }
        ExitCode::from(SPEC_ERROR)
    })
}

/// `spock check --cover` and `--arms`: one model of one file, with raw exit codes. These
/// modes report coverage, not an answer to grade against `expect` (RFD0021 suites don't run
/// them).
fn check_one(args: CheckArgs, max_distinct: Option<u64>) -> ExitCode {
    let suite = args.suite;
    let [spec] = suite.paths.as_slice() else {
        eprintln!("spock check: --cover and --arms check one .spock file");
        return ExitCode::from(SPEC_ERROR);
    };
    let Some(spec) = spec.to_str() else {
        eprintln!("spock check: the path isn't UTF-8");
        return ExitCode::from(SPEC_ERROR);
    };
    let loaded = load_with(
        spec,
        suite.model.as_deref(),
        suite.root.as_deref(),
        spock_types::Constants::Bound,
    );
    let (source, program) = match loaded {
        Ok(loaded) => loaded,
        Err(not) => {
            if suite.json {
                let json =
                    json::spec_error(spec, suite.model.as_deref(), &not.message, not.location);
                println!("{json}");
            }
            eprint!("{}", not.text);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    if let Some(path) = &args.ir_json {
        return certificate::ir_json(&program, path);
    }
    let max_memory_bytes = match check_memory_limit(args.max_memory.as_deref(), suite.json) {
        Ok(limit) => limit,
        Err(exit) => return exit,
    };
    let defaults = Options::default();
    let options = Options {
        workers: suite.workers.map_or(defaults.workers, |n| n as usize),
        progress: true,
        max_distinct,
        expected_distinct: None,
        max_memory_bytes,
        // `--cover`, `--arms` and `--certificate` search the model whole.
        coi: false,
        por: false,
    };
    if !args.cover.is_empty() {
        if args.walk_brief && args.walk_seed.is_some() {
            eprintln!("spock check: --walk-brief is for --walk-seeds and --walk-plans");
            return ExitCode::from(SPEC_ERROR);
        }
        let plan = cover_walks::Plan {
            seed: args.walk_seed,
            seeds: args.walk_seeds,
            plans: args.walk_plans,
            steps: args.walk_steps,
            weights: args.walk_weights,
        };
        let walks = match plan.walks(&program) {
            Ok(walks) => walks,
            Err(message) => {
                eprintln!("spock check: {message}");
                return ExitCode::from(SPEC_ERROR);
            }
        };
        if let Some(walks) = walks {
            let cover = families(&args.cover);
            let out = match (suite.json, args.walk_brief) {
                (_, true) => cover_walks::Out::Brief,
                (true, false) => cover_walks::Out::Json,
                (false, false) => cover_walks::Out::Text,
            };
            return cover_walks::run(spec, &source, &program, &options, &cover, &walks, out);
        }
    }
    // Unlike IR export and sampled walks, each remaining mode prints a model verdict.
    if let Some(message) = suite::run::view_refusal(&program) {
        if suite.json {
            println!("{}", json::spec_error(spec, Some(&program.model.name), message, None));
        }
        eprintln!("{message}");
        return ExitCode::from(SPEC_ERROR);
    }
    if let Some(path) = &args.certificate {
        return certificate::run(spec, &source, &program, &options, args.refinement, path);
    }
    if !args.cover.is_empty() {
        let cases = args.cases.as_deref();
        return check_cover(
            spec,
            &source,
            &program,
            &options,
            &args.cover,
            cases,
            &suite,
            #[cfg(feature = "experimental-history-goals")]
            &args.history,
        );
    }
    check_arms(spec, &source, &program, &options, suite.json)
}

/// `spock check --arms`: the model's answer, and which arms of its decisions the search took.
fn check_arms(
    spec: &str,
    source: &str,
    program: &Program,
    options: &Options,
    json_out: bool,
) -> ExitCode {
    let (report, arms) = spock_engine::check_arms(program, options);
    let color = in_color(&std::io::stdout());
    let sources = Sources { spec, source, program, files: &spock_report::Disk, color };
    let constrained =
        !program.model.constraints.is_empty() || !program.model.step_constraints.is_empty();
    let untaken = match (&report.outcome, constrained) {
        (Outcome::Ok, false) => arms::Untaken::Unreachable,
        (Outcome::Ok, true) => arms::Untaken::UnreachableWithinConstraints,
        _ => arms::Untaken::NotReached,
    };
    let entries = arms::entries(&sources, &arms, untaken);
    if json_out {
        let location = match &report.outcome {
            Outcome::Error { span: Some(span), .. } => span_location(&sources, *span),
            _ => None,
        };
        let mut value: serde_json::Value =
            serde_json::from_str(&json::report(spec, program, &report, location))
                .expect("a report is JSON");
        value["arms"] = entries.into();
        println!("{value}");
    } else {
        print!("{}", spock_report::check(&sources, &report));
        print!("{}", arms::text(&entries));
    }
    ExitCode::from(u8::try_from(report.outcome.exit_code()).unwrap_or(SPEC_ERROR))
}

/// `spock check --cover`: the model's answer, then every family asked for, from one search
/// of their goals together (RFD0016).
fn check_cover(
    spec: &str,
    source: &str,
    program: &Program,
    options: &Options,
    cover: &[Cover],
    cases: Option<&std::path::Path>,
    suite: &suite::SuiteArgs,
    #[cfg(feature = "experimental-history-goals")] history: &HistoryArgs,
) -> ExitCode {
    let families = families(cover);
    let started = std::time::Instant::now();
    let negated = cover.contains(&Cover::NegatedGuards);
    #[cfg(feature = "experimental-history-goals")]
    let searched = spock_engine::cover::with_history_budget(
        program,
        options,
        &families,
        negated,
        history
            .history_seeds
            .unwrap_or(std::num::NonZeroUsize::new(8).unwrap_or(std::num::NonZeroUsize::MIN)),
        history.history_stage_max_distinct.map(|n| n.get()).or(options.max_distinct),
    );
    #[cfg(not(feature = "experimental-history-goals"))]
    let searched = if negated {
        spock_engine::cover::negated_guards::cover(program, options, &families)
    } else {
        spock_engine::cover::cover(program, options, &families)
    };
    let (report, covered) = match searched {
        // The goals' search failed: report it, as a failed check, with no coverage.
        (_, Some(spock_engine::cover::Covered { failure: Some(failed), .. })) => (failed, None),
        found => found,
    };
    // Every search the coverage took, the model's own included: `seconds` is that one's.
    let cover_seconds = started.elapsed().as_secs_f64();
    let color = in_color(&std::io::stdout());
    let sources = Sources { spec, source, program, files: &spock_report::Disk, color };
    let mut value = match cover_value(&sources, &report, covered.as_ref(), cover_seconds) {
        Ok(value) => value,
        Err(message) => {
            eprintln!("error: {message}");
            return ExitCode::from(SPEC_ERROR);
        }
    };
    #[cfg(feature = "experimental-history-goals")]
    let history_budget = covered.as_ref().and_then(|c| c.history.as_ref()).is_some_and(|stages| {
        stages.iter().any(|s| {
            s.distinct > 0 && matches!(s.status, spock_engine::Status::BudgetExhausted { .. })
        })
    });
    let mut written = None;
    if let (Some(dir), Some(c)) = (cases, &covered) {
        let mut names: Vec<&str> = families.iter().map(|f| f.case_name()).collect();
        if negated {
            names.push("negated_guard");
        }
        match cases::write(dir, spec, suite.root.as_deref(), program, &names, &value["coverage"]) {
            Ok(w) => {
                // A goal the budget didn't reach has no case yet; a larger budget adds it.
                let missed = count_status(&value["coverage"], "budget_exhausted");
                eprintln!("spock: {}", w.summary(dir, missed, c.actions.depth));
                written = Some(w);
            }
            Err(message) => {
                eprintln!("error: {message}");
                return ExitCode::from(SPEC_ERROR);
            }
        }
    }
    if suite.json {
        if let (Some(w), Some(dir), Some(cov)) =
            (&written, cases, value.get_mut("coverage").and_then(|c| c.as_object_mut()))
        {
            cov.insert("cases".into(), w.json(dir));
        }
        println!("{}", serde_json::to_string(&value).expect("a report is JSON"));
    } else {
        print!("{}", cover_text(&sources, &report, covered.as_ref()));
        if let Some(goals) = value["coverage"]["negated_guards"].as_array() {
            let reached = goals.iter().filter(|g| g["status"] == "reached").count();
            println!("experimental negated guards: {reached} of {} reached", goals.len());
            for goal in goals {
                let action = goal["action"].as_str().unwrap_or_default();
                let status = goal["status"].as_str().unwrap_or_default();
                print!("  {action}: {status}");
                if let Some(reason) = goal["reason"].as_str() {
                    print!(" ({reason})");
                } else if let Some(depth) = goal["searched_depth"].as_u64() {
                    print!(" (searched depth {depth})");
                } else if let Some(trace) = goal["trace"].as_array() {
                    print!(
                        " (refused {} after {} steps)",
                        goal["probe"]["args"],
                        trace.len().saturating_sub(1)
                    );
                }
                println!();
            }
        }
    }
    if let Some(w) = written.as_ref().filter(|w| !w.conflicts.is_empty()) {
        eprintln!(
            "error: kept {} existing case{} whose goal{} now give{} different inputs: {}",
            w.conflicts.len(),
            if w.conflicts.len() == 1 { "" } else { "s" },
            if w.conflicts.len() == 1 { "" } else { "s" },
            if w.conflicts.len() == 1 { "s" } else { "" },
            w.conflicts.join(", ")
        );
        return ExitCode::from(cases::CASE_CONFLICT);
    }
    #[cfg(feature = "experimental-history-goals")]
    if history_budget && report.outcome == Outcome::Ok {
        return ExitCode::from(20);
    }
    ExitCode::from(u8::try_from(report.outcome.exit_code()).unwrap_or(SPEC_ERROR))
}

/// Legacy families in engine order. Experimental refusals use a separate entry point.
fn families(cover: &[Cover]) -> Vec<spock_engine::cover::Family> {
    use spock_engine::cover::Family;
    let mut families: Vec<Family> = cover
        .iter()
        .filter_map(|c| match c {
            #[cfg(feature = "experimental-history-goals")]
            Cover::History => Some(Family::History),
            Cover::Guards => Some(Family::Guards),
            Cover::Writes => Some(Family::Writes),
            Cover::NegatedGuards => None,
        })
        .collect();
    families.sort();
    families.dedup();
    families
}

/// The JSON report of `spock check --cover`: the model's answer, then each family's goals,
/// with goal ids. `seconds`: every search the coverage took.
fn cover_value(
    sources: &Sources<'_>,
    report: &spock_engine::Report,
    covered: Option<&spock_engine::cover::Covered>,
    cover_seconds: f64,
) -> Result<serde_json::Value, String> {
    let (spec, program) = (sources.spec, sources.program);
    let location = || match &report.outcome {
        Outcome::Error { span: Some(span), .. } => span_location(sources, *span),
        _ => None,
    };
    let actions = covered.map(|c| &c.actions);
    let mut value: serde_json::Value =
        serde_json::from_str(&json::coverage_report(spec, program, report, actions, location()))
            .expect("a report is JSON");
    if let (Some(c), Some(cov)) =
        (covered, value.get_mut("coverage").and_then(|c| c.as_object_mut()))
    {
        // Each family's goals, as its own report gives them.
        let family = |text: String, key: &str| -> serde_json::Value {
            let v: serde_json::Value = serde_json::from_str(&text).expect("a report is JSON");
            v["coverage"][key].clone()
        };
        if let Some(guards) = &c.guards {
            let entries: Vec<json::RequireEntry<'_>> = guards
                .iter()
                .map(|goal| json::RequireEntry {
                    goal,
                    text: require_text(sources, goal.span),
                    location: span_location(sources, goal.span),
                })
                .collect();
            let text = json::requires_report(spec, program, report, actions, &entries, None);
            cov.insert("guards".into(), family(text, "guards"));
        }
        if let Some(writes) = &c.writes {
            let entries: Vec<json::WriteEntry<'_>> = writes
                .iter()
                .map(|goal| json::WriteEntry {
                    goal,
                    text: require_text(sources, goal.span),
                    location: span_location(sources, goal.span),
                })
                .collect();
            let text = json::writes_report(spec, program, report, actions, &entries, None);
            cov.insert("writes".into(), family(text, "writes"));
        }
        if let Some(goals) = &c.negated_guards {
            let mut entries = Vec::new();
            for goal in goals {
                let mut conditions = Vec::new();
                for &span in &goal.spans {
                    let condition = require_text(sources, span)
                        .ok_or("missing source text for negated guard identity")?;
                    conditions.push(serde_json::json!({
                        "condition": condition, "at": span_location(sources, span)
                    }));
                }
                entries.push(json::negated_guard(program, goal, conditions));
            }
            cov.insert("negated_guards".into(), entries.into());
        }
        #[cfg(feature = "experimental-history-goals")]
        if let Some(stages) = &c.history {
            cov.insert("history_searches".into(), c.history_searches.into());
            cov.insert("history".into(), json::history(sources, stages)?.into());
        }
        cov.insert("searches".into(), c.searches.into());
        cov.insert("seconds".into(), cover_seconds.into());
        cov.insert("truncated".into(), truncated_json(program, &c.truncated));
        let unsupported: Vec<serde_json::Value> = c
            .unsupported
            .iter()
            .map(|(f, why)| serde_json::json!({"family": f.report_key(), "reason": why.as_str()}))
            .collect();
        cov.insert("unsupported".into(), unsupported.into());
    }
    if let Some(cov) = value.get_mut("coverage").filter(|c| c.is_object())
        && let Err(message) = cases::add_ids(&program.model.name, cov)
    {
        return Err(message);
    }
    Ok(value)
}

/// `spock check --cover` for a terminal.
fn cover_text(
    sources: &Sources<'_>,
    report: &spock_engine::Report,
    covered: Option<&spock_engine::cover::Covered>,
) -> String {
    use std::fmt::Write as _;
    let program = sources.program;
    let mut text = spock_report::check(sources, report);
    // A search that refused the model has nothing to say about goals.
    if let Some(c) = covered {
        text.push_str(&coverage_text(program, &c.actions));
        if let Some(guards) = &c.guards {
            text.push_str(&requires_text(sources, program, guards));
        }
        if let Some(writes) = &c.writes {
            text.push_str(&writes_text(sources, program, writes));
        }
        for t in &c.truncated {
            let _ = writeln!(text, "{}", truncated_text(program, t));
        }
        #[cfg(feature = "experimental-history-goals")]
        if let Some(stages) = &c.history {
            let reached = stages.iter().filter(|s| !s.witnesses.is_empty()).count();
            let _ = writeln!(text, "experimental history: {reached} of {} reached", stages.len());
            for s in stages {
                let _ = writeln!(
                    text,
                    "  {}. {}: {} (depth {}, {} seeds, {} states, {} projected)",
                    s.stage,
                    s.goal.name,
                    s.status.as_str(),
                    s.depth,
                    s.seeds.len(),
                    s.distinct,
                    s.projected_distinct
                );
            }
        }
        for (f, reason) in &c.unsupported {
            if *reason != spock_engine::cover::Unsupported::StepConstraints {
                let _ = writeln!(
                    text,
                    "coverage: {} unsupported under {}",
                    f.report_key(),
                    reason.as_str()
                );
                continue;
            }
            let _ = writeln!(
                text,
                "coverage: {} unsupported under step constraints: a taken input's step \
                 isn't checked against them yet (F0005)",
                f.report_key()
            );
        }
    }
    text
}

/// How many goals of every family in a coverage report have `status`, with the actions
/// the budget left unreached.
fn count_status(coverage: &serde_json::Value, status: &str) -> usize {
    let goals = ["guards", "writes", "negated_guards", "history"]
        .iter()
        .flat_map(|k| coverage[*k].as_array().into_iter().flatten())
        .filter(|g| g["status"] == status)
        .count();
    let actions = if status == "budget_exhausted" {
        coverage["budget_exhausted"].as_array().map_or(0, |a| a.len())
    } else {
        0
    };
    goals + actions
}

/// `--cover writes` for a terminal: each mutant, with the length of the behavior to a state
/// that tells it from the model and the input taken there.
fn writes_text(
    sources: &Sources,
    program: &Program,
    writes: &[spock_engine::writes::WriteGoal],
) -> String {
    use std::fmt::Write as _;
    let reached = writes.iter().filter(|g| g.witness.is_some()).count();
    let mut text = String::new();
    let _ = writeln!(
        text,
        "coverage: {reached} of {} wrong writes have a state that tells them apart",
        writes.len()
    );
    for goal in writes {
        let name = &program.actions[goal.action.index()].name;
        let expr = require_text(sources, goal.span).unwrap_or_default();
        let expr: String = expr.split_whitespace().collect::<Vec<_>>().join(" ");
        let expr = if expr.chars().count() > 60 {
            format!("{}...", expr.chars().take(57).collect::<String>())
        } else {
            expr
        };
        let head =
            format!("  {name} write {} ({}: {expr} -> {})", goal.index, goal.op.name(), goal.with);
        match &goal.witness {
            Some((trace, input)) => {
                let steps = trace.len().saturating_sub(1);
                let args: Vec<String> =
                    input.args.iter().map(|v| spock_report::show::value(program, v)).collect();
                let _ = writeln!(
                    text,
                    "{head}: {steps} step{}, then {name}({})",
                    if steps == 1 { "" } else { "s" },
                    args.join(", ")
                );
            }
            None if goal.complete && goal.undefined => {
                let _ = writeln!(
                    text,
                    "{head}: same as the model at these bounds where it is defined (undefined in \
                     some state)"
                );
            }
            None if goal.complete => {
                let _ = writeln!(text, "{head}: same as the model at these bounds");
            }
            None => {
                let _ = writeln!(text, "{head}: not reached within the budget");
            }
        }
    }
    text
}

/// `--cover` for a terminal: how many actions a reachable state takes, and those no
/// reachable state takes.
fn coverage_text(program: &Program, coverage: &spock_engine::Coverage) -> String {
    use std::fmt::Write as _;
    let name = |id: spock_ir::ActionId| program.actions[id.index()].name.as_str();
    let mut text = String::new();
    let covered = coverage.witnesses.len();
    let total = covered + coverage.unreachable.len();
    let _ = writeln!(text, "coverage: {covered} of {total} actions have a step");
    let missed =
        spock_engine::Status::of(false, coverage.complete, coverage.constrained, coverage.depth)
            .missed("unreachable");
    for id in &coverage.unreachable {
        let _ = writeln!(text, "  {}: {missed}", name(*id));
    }
    text
}

/// `--cover guards` for a terminal: each guard, with the length of the behavior to its
/// goal and the input it refuses there.
fn requires_text(
    sources: &Sources,
    program: &Program,
    requires: &[spock_engine::requires::RequireGoal],
) -> String {
    use std::fmt::Write as _;
    let reached = requires.iter().filter(|g| g.witness.is_some()).count();
    let mut text = String::new();
    let _ = writeln!(text, "coverage: {reached} of {} guards have a goal", requires.len());
    let part = |p: Option<u32>| p.map(|p| format!(", part {p}")).unwrap_or_default();
    for goal in requires {
        let name = &program.actions[goal.action.index()].name;
        let cond = require_text(sources, goal.span).unwrap_or_default();
        match &goal.witness {
            Some((trace, probe)) => {
                let steps = trace.len().saturating_sub(1);
                let args: Vec<String> =
                    probe.args.iter().map(|v| spock_report::show::value(program, v)).collect();
                // A short-circuit witness: only the requires before this one hold there.
                let short = match goal.form {
                    spock_engine::requires::Form::ShortCircuit => " (short circuit)",
                    spock_engine::requires::Form::UniqueCause => "",
                };
                let _ = writeln!(
                    text,
                    "  {name} require {}{} ({cond}): {steps} step{}, then {name}({}){short}",
                    goal.index,
                    part(goal.part),
                    if steps == 1 { "" } else { "s" },
                    args.join(", ")
                );
            }
            None => {
                let _ = writeln!(
                    text,
                    "  {name} require {}{} ({cond}): {}{}",
                    goal.index,
                    part(goal.part),
                    spock_engine::Status::of(false, goal.complete, goal.constrained, goal.depth)
                        .missed("unreachable from next's calls"),
                    if goal.undefined { " (undefined in some state)" } else { "" }
                );
            }
        }
    }
    text
}

/// The goals a cap kept out, as `coverage.truncated` in `--json`.
fn truncated_json(
    program: &Program,
    truncated: &[spock_engine::cover::Truncated],
) -> serde_json::Value {
    use spock_engine::cover::Truncated;
    let name = |a: spock_ir::ActionId| program.actions[a.index()].name.clone();
    truncated
        .iter()
        .map(|t| match t {
            Truncated::Writes { action, cap, left_out } => serde_json::json!({
                "family": "writes", "action": name(*action), "cap": cap, "left_out": left_out,
            }),
        })
        .collect()
}

/// A line saying what a cap kept out.
fn truncated_text(program: &Program, t: &spock_engine::cover::Truncated) -> String {
    use spock_engine::cover::Truncated;
    let name = |a: spock_ir::ActionId| program.actions[a.index()].name.clone();
    match t {
        Truncated::Writes { action, cap, left_out } => format!(
            "note: {} has more wrong writes than the cap of {cap}: {left_out} more are not goals",
            name(*action)
        ),
    }
}

/// The source text of `span`.
fn require_text(sources: &Sources, span: spock_ir::Span) -> Option<String> {
    let (_, source) = sources.source(span)?;
    source.get(span.lo as usize..span.hi as usize).map(str::to_string)
}

/// Where `span` is in the spec or a file it uses, for a report.
fn span_location(sources: &Sources, span: spock_ir::Span) -> Option<json::Location> {
    let (path, source) = sources.source(span)?;
    Some(location(&path, &source, Span { lo: span.lo, hi: span.hi }))
}

/// Whether to print to `stream` in color: when it's a terminal, unless `NO_COLOR` is set.
fn in_color(stream: &impl std::io::IsTerminal) -> bool {
    stream.is_terminal() && std::env::var_os("NO_COLOR").is_none()
}

fn location(path: &str, source: &str, span: Span) -> json::Location {
    json::Location::at(path, source, span.lo)
}

/// Structured single-line JSON records emitted on stderr when `--json` is active, so callers
/// that merge stdout and stderr (such as BEAM ports) still receive valid JSON lines.
pub(crate) fn json_stderr_error(message: &str) -> String {
    serde_json::json!({
        "version": 1,
        "kind": "error",
        "message": message,
    })
    .to_string()
}

pub(crate) fn json_stderr_note(spec: &str, model: Option<&str>, message: &str) -> String {
    serde_json::json!({
        "version": 1,
        "kind": "note",
        "spec": spec,
        "model": model,
        "message": message,
    })
    .to_string()
}

pub(crate) fn json_stderr_diagnostic(
    spec: &str,
    model: Option<&str>,
    message: &str,
    detail: &str,
) -> String {
    serde_json::json!({
        "version": 1,
        "kind": "diagnostic",
        "spec": spec,
        "model": model,
        "message": message,
        "detail": detail,
    })
    .to_string()
}

#[cfg(test)]
mod reduction_tests {
    use super::{Cli, Command};
    use clap::{Parser as _, error::ErrorKind};

    #[test]
    fn bare_and_check_require_explicit_reductions() {
        for prefix in [&["spock"][..], &["spock", "check"]] {
            for (flags, expected) in [
                (&[][..], (false, false)),
                (&["--exact"], (false, false)),
                (&["--no-coi"], (false, false)),
                (&["--no-por"], (false, false)),
                (&["--coi"], (true, false)),
                (&["--por"], (false, true)),
                (&["--reduce"], (true, true)),
                (&["--coi", "--por"], (true, true)),
                (&["--coi", "--no-coi"], (false, false)),
                (&["--no-por", "--por"], (false, false)),
                (&["--reduce", "--no-coi"], (false, true)),
                (&["--no-por", "--reduce"], (true, false)),
                (&["--reduce", "--exact"], (false, false)),
                (&["--exact", "--coi", "--por"], (false, false)),
            ] {
                let argv = [prefix, flags].concat();
                let cli = Cli::try_parse_from(&argv).unwrap();
                let args = match cli.command {
                    Some(Command::Check(args)) => args,
                    None => cli.check,
                    _ => panic!("unexpected command for {argv:?}"),
                };
                assert_eq!(args.reductions(), expected, "{argv:?}");
            }
        }
    }

    #[test]
    fn reduction_flags_are_incompatible_with_symbolic_search() {
        for flag in ["--coi", "--por", "--reduce", "--no-coi", "--no-por", "--exact"] {
            let Err(error) = Cli::try_parse_from(["spock", "check", "--symbolic", flag]) else {
                panic!("accepted --symbolic with {flag}");
            };
            assert_eq!(error.kind(), ErrorKind::ArgumentConflict, "{flag}");
        }
    }
}
