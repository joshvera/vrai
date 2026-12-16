//! `spock lint [PATHS...] [--model NAME] [--filter SUBSTR] [--measure N] [--json]`:
//! static and state-space lints for Spock models (powered by [`spock_lint`], adapted from
//! Josh Vera's `joshvera/vrai`).
//!
//! Uses the same recursive `./spec` discovery and `--model` / `--filter` / `--root` selection as
//! `spock check` and `spock prove`.

use std::{path::PathBuf, process::ExitCode, time::Instant};

use serde_json::{Value, json};
use spock_engine::{ErrorKind, Options, Outcome, Report};
use spock_ir::Program;
use spock_lint::{Lint, LintOptions};
use spock_report::json::Location;
use spock_types::{Expect, Warning, symmetry};

use crate::{
    SPEC_ERROR, in_color,
    suite::{
        load::{self, Binding},
        select::{self, Selection, Subject},
    },
};

#[derive(clap::Args)]
pub struct LintArgs {
    /// `.spock` files or directories to search recursively [default: ./spec].
    paths: Vec<PathBuf>,
    /// Lint only models with exactly this name, across all selected files.
    #[arg(long, value_name = "NAME")]
    model: Option<String>,
    /// Lint only models whose `FILE MODEL` contains SUBSTR.
    #[arg(long, value_name = "SUBSTR")]
    filter: Option<String>,
    /// Resolve every `use` from DIR (also select DIR when no paths are given).
    /// Otherwise use the containing spec root, else entry directory.
    #[arg(long, value_name = "DIR")]
    root: Option<PathBuf>,
    /// Measure each suggested symmetry: check the model with and without it, each stopped
    /// at N distinct states, and compare the states found and the answers.
    #[arg(long, value_name = "N")]
    measure: Option<u64>,
    /// Stop the coverage searches for `dead-action`, `redundant-guard` and `dead-arm` at N
    /// distinct states.
    #[arg(long, value_name = "N", default_value_t = 1_000_000)]
    max_distinct: u64,
    /// Skip the state-space searches: report only static IR findings.
    #[arg(long)]
    no_search: bool,
    /// Experimental advisory suggesting F0014 opt-in for plain stateful traits.
    #[arg(long)]
    experimental_trait_effect: bool,
    /// Show only models with lints or errors, plus the summary.
    #[arg(short, long, conflicts_with = "json")]
    quiet: bool,
    /// Show `verify` and `breaks` details for every finding.
    #[arg(short, long, conflicts_with = "json")]
    verbose: bool,
    /// Print one machine-readable report per model as JSON (JSON lines when multiple models run).
    #[arg(long)]
    json: bool,
}

#[derive(Clone, Copy)]
struct Palette {
    color: bool,
}

impl Palette {
    fn paint(self, code: &str, text: &str) -> String {
        if self.color { format!("\x1b[{code}m{text}\x1b[0m") } else { text.to_owned() }
    }
    fn green(self, text: &str) -> String {
        self.paint("32", text)
    }
    fn yellow(self, text: &str) -> String {
        self.paint("33", text)
    }
    fn cyan(self, text: &str) -> String {
        self.paint("36", text)
    }
    fn red(self, text: &str) -> String {
        self.paint("31", text)
    }
    fn bold(self, text: &str) -> String {
        self.paint("1", text)
    }
    fn dim(self, text: &str) -> String {
        self.paint("2", text)
    }
}

pub fn run(args: LintArgs) -> ExitCode {
    let start = Instant::now();
    let paths =
        if args.paths.is_empty() { args.root.iter().cloned().collect() } else { args.paths };
    let selection =
        Selection { paths, root: args.root.clone(), model: args.model, filter: args.filter };
    let color = !args.json && in_color(&std::io::stdout());
    let err_color = !args.json && in_color(&std::io::stderr());
    let pal = Palette { color };

    let cases = match select::select(&selection, err_color) {
        Ok(cases) => cases,
        Err(error) => {
            eprintln!("error: {error}");
            return ExitCode::from(SPEC_ERROR);
        }
    };

    let mut clean_models = 0usize;
    let mut total_warnings = 0usize;
    let mut total_notes = 0usize;
    let mut failed_models = 0usize;

    for case in &cases {
        match &case.subject {
            Subject::File(problem) => {
                failed_models += 1;
                if args.json {
                    println!(
                        "{}",
                        serde_json::json!({
                            "spec": case.spec,
                            "error": problem.message,
                        })
                    );
                } else {
                    println!("{}  {}", pal.red("FAIL"), case.label());
                    eprint!("{}", problem.detail);
                }
            }
            Subject::Model(model_name) => {
                let (loaded, unbounded) = match load::load(
                    case,
                    model_name,
                    Binding::Concrete,
                    args.root.as_deref(),
                    err_color,
                ) {
                    Ok(loaded) => (loaded, false),
                    Err(concrete_err) => match load::load(
                        case,
                        model_name,
                        Binding::AllowAbstract,
                        args.root.as_deref(),
                        err_color,
                    ) {
                        Ok(loaded) => (loaded, true),
                        Err(_) => {
                            failed_models += 1;
                            if args.json {
                                println!(
                                    "{}",
                                    serde_json::json!({
                                        "spec": case.spec,
                                        "model": model_name,
                                        "error": concrete_err.message,
                                    })
                                );
                            } else {
                                println!("{}  {}", pal.red("FAIL"), case.label());
                                eprint!("{}", concrete_err.detail);
                            }
                            continue;
                        }
                    },
                };

                let is_negative_test = loaded.expect != Expect::Ok;
                let static_only = unbounded || is_negative_test;
                let options = LintOptions {
                    // Measure only candidates the fork's reachability analysis accepts.
                    measure: None,
                    max_distinct: args.max_distinct,
                    no_search: args.no_search || static_only,
                };
                let mut report =
                    spock_lint::lint(&case.spec, &case.source, &loaded.program, &options);

                // The loader also follows log actions and sequence domains. Its warnings
                // describe the fork's tie error. Emit each once before the other findings.
                let mut findings: Vec<_> = loaded
                    .warnings
                    .iter()
                    .map(|w| choose_lint(&case.spec, &case.source, w))
                    .collect();
                if args.experimental_trait_effect {
                    findings.extend(trait_effects(&case.spec, &case.source));
                }
                if !static_only {
                    // A sequence built in atom order can distinguish renamings even
                    // without a choose. Check the same restriction as a declared symmetry.
                    let candidates = symmetry::candidates(&loaded.program);
                    let types: Vec<_> = candidates.iter().map(|c| c.ty).collect();
                    let ordered = symmetry::ordered(&loaded.program, &types);
                    for candidate in candidates {
                        if !ordered.iter().any(|b| b.types.contains(&candidate.ty)) {
                            findings.push(undeclared(&loaded.program, &candidate, args.measure));
                        }
                    }
                }
                findings.extend(
                    report
                        .lints
                        .into_iter()
                        .filter(|l| !matches!(l.code, "symmetry-choose" | "symmetry-undeclared")),
                );
                report.lints = findings;

                let warnings = report.lints.iter().filter(|l| l.severity == "warning").count();
                let notes = report.lints.len() - warnings;
                total_warnings += warnings;
                total_notes += notes;
                if report.lints.is_empty() {
                    clean_models += 1;
                }

                if args.json {
                    println!("{}", spock_lint::to_json(&report));
                    continue;
                }

                if report.lints.is_empty() {
                    if !args.quiet {
                        let tag = if unbounded {
                            format!(" {}", pal.dim("(unbounded, static only)"))
                        } else if is_negative_test {
                            format!(" {}", pal.dim(&format!("(expect {})", loaded.expect)))
                        } else {
                            String::new()
                        };
                        println!("{}    {}{tag}", pal.green("ok"), case.label());
                    }
                    continue;
                }

                let counts = format_counts(warnings, notes);
                let badge = if warnings > 0 { pal.yellow("warn") } else { pal.cyan("note") };
                println!(
                    "{badge}  {} {}",
                    pal.bold(&case.label()),
                    pal.dim(&format!("({counts})"))
                );
                for lint in &report.lints {
                    print_finding(lint, pal, args.verbose);
                }
            }
        }
    }

    if !args.json {
        let elapsed = start.elapsed().as_secs_f64();
        let total = cases.len();
        let noun = if total == 1 { "model" } else { "models" };
        let mark = if total_warnings == 0 && failed_models == 0 { "🖖 " } else { "" };
        let mut parts = vec![
            format!("{clean_models} clean"),
            format!("{total_warnings} {}", plural(total_warnings, "warning", "warnings")),
            format!("{total_notes} {}", plural(total_notes, "note", "notes")),
        ];
        if failed_models > 0 {
            parts.push(format!("{failed_models} failed"));
        }
        println!("{mark}{total} {noun}: {} ({elapsed:.2} s)", parts.join(", "));
    }

    if failed_models > 0 { ExitCode::from(SPEC_ERROR) } else { ExitCode::SUCCESS }
}

fn print_finding(lint: &Lint, pal: Palette, verbose: bool) {
    let sev = if lint.severity == "warning" { pal.yellow("warning") } else { pal.cyan("note") };
    let code = pal.bold(&format!("[{}]", lint.code));
    let loc = match &lint.location {
        Some(l) => format!(" {}", pal.dim(&format!("{}:{}:{}", l.file, l.line, l.column))),
        None => String::new(),
    };
    println!("  {sev}{code}{loc}");
    println!("    {}", lint.message);
    if !lint.fix.is_empty() {
        println!("    {} {}", pal.dim("fix:"), pal.dim(&lint.fix));
    }
    if let Some(m) = &lint.measured
        && let Some(s) = format_measured(m)
    {
        println!("    {} {s}", pal.dim("measured:"));
    }
    if verbose {
        if !lint.verify.is_empty() {
            println!("    {} {}", pal.dim("verify:"), pal.dim(&lint.verify));
        }
        for b in &lint.breaks {
            println!("    {} {}", pal.dim("breaks:"), pal.dim(b));
        }
    }
}

fn format_measured(m: &serde_json::Value) -> Option<String> {
    if let Some(err) = m.get("error").and_then(|v| v.as_str()) {
        return Some(format!("rejected by check: {err}"));
    }
    // Complete measurements and equal-depth prefixes use different v1 fields.
    if let Some(depth) = m.get("at_depth").filter(|d| d.is_object()) {
        return Some(format!(
            "{} -> {} states at depth {} (budget stopped the comparison)",
            depth["without"].as_u64()?,
            depth["with"].as_u64()?,
            depth["depth"].as_u64()?
        ));
    }
    if let (Some(without), Some(with)) =
        (m["without"]["distinct"].as_u64(), m["with"]["distinct"].as_u64())
    {
        let label = if m["complete"] == true { "states" } else { "states (stopped)" };
        let mut text = format!("{without} -> {with} {label}");
        if let Some(factor) = m["factor"].as_f64() {
            text.push_str(&format!(", {factor:.2}x"));
        }
        if m["same_answer"] == false {
            text.push_str(" (answers differ)");
        }
        return Some(text);
    }
    let without = m.get("without_symmetry")?.as_u64()?;
    let with = m.get("with_symmetry")?.as_u64()?;
    let mut s = format!("{without} -> {with} states");
    if let Some(depth) = m.get("at_depth").and_then(|v| v.as_u64()) {
        s.push_str(&format!(" (at depth {depth})"));
    }
    if let Some(factor) = m.get("factor").and_then(|v| v.as_f64()) {
        s.push_str(&format!(", {factor:.2}x"));
    }
    if m.get("same_answer").and_then(|v| v.as_bool()) == Some(false) {
        s.push_str(" (answers differ)");
    }
    Some(s)
}

fn format_counts(warnings: usize, notes: usize) -> String {
    match (warnings, notes) {
        (w, 0) => format!("{w} {}", plural(w, "warning", "warnings")),
        (0, n) => format!("{n} {}", plural(n, "note", "notes")),
        (w, n) => {
            format!("{w} {}, {n} {}", plural(w, "warning", "warnings"), plural(n, "note", "notes"))
        }
    }
}

fn plural(n: usize, singular: &'static str, plural: &'static str) -> &'static str {
    if n == 1 { singular } else { plural }
}

fn trait_effects(spec: &str, source: &str) -> Vec<Lint> {
    let Ok(file) = spock_syntax::parse(source) else { return Vec::new() };
    spock_types::effects_written_trait(&file)
        .map(|t| Lint {
            span: None,
            code: "trait-effect",
            severity: "note",
            class: "verification",
            message: format!(
                "{} is a plain trait. Declare it with `effect` to opt into action discipline",
                t.name.text
            ),
            location: Some(Location::at(spec, source, t.span.lo)),
            fix: format!(
                "If intended, declare `effect {}` to enforce handler identity",
                t.name.text
            ),
            verify: "Recheck each model and inspect its operation marks".into(),
            breaks: vec![
                "Stricter checks can reject this model. Upstream Spock lacks `effect`".into(),
            ],
            measured: None,
        })
        .collect()
}

fn choose_lint(spec: &str, source: &str, w: &Warning) -> Lint {
    let d = &w.diagnostic;
    let location = match &d.file {
        Some(path) if path != spec => {
            let text = std::fs::read_to_string(path).unwrap_or_default();
            Location::at(path, &text, d.span.lo)
        }
        _ => Location::at(spec, source, d.span.lo),
    };
    Lint {
        span: None,
        code: w.code,
        severity: "warning",
        class: "soundness",
        message: d.message.clone(),
        location: Some(location),
        fix: w.fix.clone(),
        verify: w.verify.clone(),
        breaks: Vec::new(),
        measured: None,
    }
}

fn undeclared(program: &Program, candidate: &symmetry::Candidate, measure: Option<u64>) -> Lint {
    let def = program.def(candidate.ty);
    let ty = &def.name;
    let model = &program.model.name;
    // Only the added type contributes to this bound. Keep n! symbolic if it exceeds u64.
    let bound = match (1..=candidate.atoms as u64).try_fold(1u64, u64::checked_mul) {
        Some(factor) => format!("at most {factor}x fewer states"),
        None => {
            format!("with {}! permutations of {ty} (more than u64 can represent)", candidate.atoms)
        }
    };
    let mut declared = program.model.symmetry.clone();
    declared.push(candidate.ty);
    let names: Vec<&str> = declared.iter().map(|id| program.def(*id).name.as_str()).collect();
    let measured = measure.map(|budget| {
        let mut with = program.clone();
        with.model.symmetry = declared.clone();
        compare(program, &with, budget)
    });
    // A failed check is evidence against recommending the change, even when the
    // static pass found no obstacle (for example, a constant can name one atom).
    if measured.as_ref().is_some_and(|m| m.get("error").is_some()) {
        return Lint {
            span: Some(program.model.span),
            code: "symmetry-undeclared",
            severity: "note",
            class: "verification",
            message: format!("Could not verify symmetry over {ty} for {model}"),
            location: None,
            fix: "Resolve the check error before considering this symmetry".into(),
            verify: "Rerun the comparison after the check succeeds".into(),
            breaks: Vec::new(),
            measured,
        };
    }
    Lint {
        span: Some(program.model.span),
        code: "symmetry-undeclared",
        severity: "note",
        class: "exact",
        message: format!(
            "{ty}'s {} atoms are interchangeable in the code the search runs, but the model \
             doesn't declare a symmetry over {ty}; one would count each state and its \
             renamings once, {bound}",
            candidate.atoms
        ),
        location: None,
        fix: format!(
            "add `symmetry = [{}];` to a sibling model, `model {model}_sym {{ ..{model}; \
             symmetry = [{}]; }}`, and keep {model} for the commands that refuse a symmetry",
            names.join(", "),
            names.join(", ")
        ),
        verify: format!(
            "`spock check` rejects the symmetry if a constant names {ty}'s atoms unevenly; \
             then check both models (or `spock lint --measure N`) and compare their answers"
        ),
        breaks: vec![
            "`spock walk` and `spock reach` refuse a model with a symmetry".into(),
            "liveness isn't checked under a symmetry".into(),
        ],
        measured,
    }
}

/// An answer includes a counterexample. Neither a budget stop nor a failed
/// evaluation is an answer, regardless of how many states the engine visited.
fn complete(report: &Report) -> bool {
    !matches!(report.outcome, Outcome::Error { .. })
}

/// Compare the two models with the same distinct-state budget.
fn compare(without: &Program, with: &Program, budget: u64) -> Value {
    let options = Options { max_distinct: Some(budget), ..Options::exact() };
    let plain = spock_check::check(without, &options, None).report;
    let reduced = spock_check::check(with, &options, None).report;
    let both = complete(&plain) && complete(&reduced);
    let mut out = json!({
        "budget": budget,
        "without": summary(&plain),
        "with": summary(&reduced),
        "complete": both,
    });
    // Rejection takes precedence even when the other search ran out of budget.
    let mut errors = Vec::new();
    for (side, report) in [("without", &plain), ("with", &reduced)] {
        if let Outcome::Error { kind, message, .. } = &report.outcome
            && *kind != ErrorKind::Budget
        {
            out[side]["error"] = json!(message);
            errors.push(format!("{side} symmetry: {message}"));
        }
    }
    if !errors.is_empty() {
        out["error"] = json!(errors.join("; "));
    } else if both && reduced.distinct > 0 {
        out["factor"] = json!(plain.distinct as f64 / reduced.distinct as f64);
        out["same_answer"] = json!(answer(&plain.outcome) == answer(&reduced.outcome));
    } else if !both
        && let Some((depth, a, b)) = equal_depth(&plain, &reduced)
        && b > 0
    {
        // The budget stopped a search: compare the states each found within the deepest
        // level both finished.
        out["at_depth"] = json!({
            "depth": depth,
            "without": a,
            "with": b,
            "factor": a as f64 / b as f64,
        });
    }
    out
}

/// The deepest level both searches finished, and the distinct states each had found by then.
fn equal_depth(a: &Report, b: &Report) -> Option<(usize, u64, u64)> {
    // Only an exhausted frontier can be extended unchanged to later depths.
    let exhausted = |r: &Report| matches!(r.outcome, Outcome::Ok);
    let at = |r: &Report, i: usize| -> Option<u64> {
        let levels = &r.distinct_by_depth;
        levels.get(i).copied().or_else(|| levels.last().copied().filter(|_| exhausted(r)))
    };
    let deepest = |r: &Report| r.distinct_by_depth.len();
    let finished = |r: &Report| if exhausted(r) { usize::MAX } else { deepest(r) };
    let depth = finished(a).min(finished(b)).min(deepest(a).max(deepest(b)));
    let i = depth.checked_sub(1)?;
    Some((depth, at(a, i)?, at(b, i)?))
}

fn summary(report: &Report) -> Value {
    json!({
        "distinct": report.distinct,
        "depth": report.depth,
        "complete": complete(report),
        "answer": answer(&report.outcome),
        "seconds": report.elapsed.as_secs_f64(),
    })
}

/// The kind of answer and what it names, as the check's exit code distinguishes them.
pub(crate) fn answer(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Ok => "ok".into(),
        Outcome::AssumptionViolated { name } => format!("assumption {name}"),
        Outcome::InvariantViolated { name, .. } => format!("invariant {name}"),
        Outcome::PropertyViolated { name, .. } => format!("step property {name}"),
        Outcome::TemporalViolated { name, .. } => format!("property {name}"),
        Outcome::Deadlock { .. } => "deadlock".into(),
        Outcome::Error { kind: ErrorKind::Budget, .. } => "budget".into(),
        Outcome::Error { .. } => "error".into(),
    }
}
