//! Static and state-space lints for Spock models.
//!
//! Adapted from Josh Vera's `spock lint` work in `vrai-lang/vrai` (MIT).
//!
//! Each finding has a stable `code`, a `class` naming what kind of edit the fix is, a source
//! `location`, a `fix`, how to `verify` it, what the fix costs elsewhere (`breaks`), and an
//! optional `measured` comparison from running the model checker directly.
//!
//! Rules:
//! - `symmetry-choose` (warning, `soundness`): a `choose` the search runs may break the
//!   model's symmetry ([`symmetry`]).
//! - `symmetry-undeclared` (note, `exact`): an atom type that a symmetry could permute. With
//!   `measure`, the model is checked with and without it and compared (including `at_depth` when
//!   a budget stops either search).
//! - `symmetry-inert` (note, `simplify`): a type the model's `symmetry` names that has fewer
//!   than two atoms in this model, so it merges no states.
//! - `dead-action` (warning, `spec-bug`): an action of `next` no reachable state takes.
//! - `redundant-guard` (note, `simplify`): a `require` that never alone refuses its action in
//!   any reachable state and whose deletion leaves the answer, states, and transitions identical
//!   across every model of the file.
//! - `dead-arm` (warning, `spec-bug`; note, `configuration`): an arm of an `if` or `match`
//!   in `next` that no reachable state takes.

pub mod symmetry;

mod arms;
mod guard;

use serde::Serialize;
use serde_json::{Value, json};
use spock_engine::{
    ErrorKind, Options, Outcome, Report,
    cover::{self, Family},
    requires::RequireGoal,
};
use spock_ir::{Program, Span, TypeId};
use spock_report::json::Location;

use crate::guard::Models;

/// The version of `to_json`'s output. A change that removes or renames a field bumps it.
pub const VERSION: u32 = 1;

/// Configuration for [`lint`].
#[derive(Clone, Debug)]
pub struct LintOptions {
    /// Measure each suggested symmetry: check the model with and without it, each stopped at
    /// this many distinct states, and compare the states found and the answers.
    pub measure: Option<u64>,
    /// Stop the coverage and arm searches for `dead-action`, `redundant-guard`, and `dead-arm`
    /// at this many distinct states.
    pub max_distinct: u64,
    /// Skip state-space exploration: report only static IR findings.
    pub no_search: bool,
}

impl Default for LintOptions {
    fn default() -> Self {
        Self { measure: None, max_distinct: 1_000_000, no_search: false }
    }
}

/// One lint finding.
#[derive(Clone, Debug, Serialize)]
pub struct Lint {
    pub code: &'static str,
    pub severity: &'static str,
    pub class: &'static str,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub location: Option<Location>,
    /// Byte span in the file named by `location` (or the model's span), for editor/LSP ranges.
    #[serde(skip)]
    pub span: Option<Span>,
    pub fix: String,
    pub verify: String,
    pub breaks: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub measured: Option<Value>,
}

/// Complete report for linting one model of a `.spock` file.
#[derive(Clone, Debug, Serialize)]
pub struct LintReport {
    pub version: u32,
    pub spec: String,
    pub model: String,
    pub lints: Vec<Lint>,
}

/// Run all enabled lint rules on `program`.
pub fn lint(spec: &str, source: &str, program: &Program, options: &LintOptions) -> LintReport {
    let mut lints = Vec::new();
    if !program.model.covers.is_empty() {
        lints.push(note(
            "experimental-history-goals",
            "The covers setting is experimental and inert during ordinary checks.".into(),
            "Use --experimental-history-goals --cover history to search these goals.".into(),
        ));
    }
    let plain_models = sibling_plain_models(spec, source, program);
    for breaker in symmetry::breakers(program, &program.model.symmetry) {
        lints.push(symmetry_choose(spec, source, program, &breaker, &plain_models));
    }
    for candidate in symmetry::candidates(program) {
        lints.push(undeclared(program, &candidate, options.measure));
    }
    let inert = symmetry::inert(program);
    for one in &inert {
        lints.push(inert_symmetry(program, one, &inert));
    }
    if !options.no_search {
        if program.model.view.is_some() {
            lints.push(note(
                "coverage-unavailable",
                "a view can merge states that take different actions, guards or arms".into(),
                "run coverage on a model without a view".into(),
            ));
        } else {
            lints.extend(coverage_lints(spec, source, program, options.max_distinct));
            lints.extend(arms::lints(spec, source, program, options.max_distinct));
        }
    }
    LintReport {
        version: VERSION,
        spec: spec.to_string(),
        model: program.model.name.clone(),
        lints,
    }
}

/// Serialize `report` to the stable JSON schema (`version: 1`).
pub fn to_json(report: &LintReport) -> Value {
    let lints: Vec<Value> = report.lints.iter().map(lint_to_json).collect();
    json!({
        "version": report.version,
        "spec": report.spec,
        "model": report.model,
        "lints": lints,
    })
}

/// Render `report` for human-readable terminal output.
pub fn format_text(report: &LintReport) -> String {
    let mut out = String::new();
    for lint in &report.lints {
        let at = lint
            .location
            .as_ref()
            .map(|l| format!("{}:{}:{}: ", l.file, l.line, l.column))
            .unwrap_or_default();
        out += &format!("{at}{} [{}]: {}\n", lint.severity, lint.code, lint.message);
        out += &format!("  fix: {}\n", lint.fix);
        if !lint.verify.is_empty() {
            out += &format!("  verify: {}\n", lint.verify);
        }
        for b in &lint.breaks {
            out += &format!("  breaks: {b}\n");
        }
        if let Some(m) = &lint.measured {
            let side = |k: &str| {
                let s = &m[k];
                format!(
                    "{} distinct, depth {}, {}{}",
                    s["distinct"],
                    s["depth"],
                    s["answer"].as_str().unwrap_or("?"),
                    if s["complete"].as_bool() == Some(true) { "" } else { " (stopped)" }
                )
            };
            if m.get("without").is_some() && m.get("with").is_some() {
                out += &format!("  measured without: {}\n", side("without"));
                out += &format!("  measured with:    {}\n", side("with"));
                if let Some(error) = m["error"].as_str() {
                    out += &format!("  measured: rejected by check: {error}\n");
                }
                if let Some(d) = m.get("at_depth") {
                    out += &format!(
                        "  measured: {:.1}x fewer states within depth {} ({} vs {}), the deepest \
                         level both finished before the budget\n",
                        d["factor"].as_f64().unwrap_or(0.0),
                        d["depth"],
                        d["without"],
                        d["with"]
                    );
                }
                if let Some(f) = m["factor"].as_f64() {
                    let same = m["same_answer"].as_bool() == Some(true);
                    out += &format!(
                        "  measured: {f:.1}x fewer states, {}\n",
                        if same { "same answer" } else { "DIFFERENT ANSWER" }
                    );
                }
            }
        }
    }
    let n = report.lints.len();
    out += &format!("{}: {n} lint{}\n", report.model, if n == 1 { "" } else { "s" });
    out
}

fn lint_to_json(lint: &Lint) -> Value {
    let mut out = json!({
        "code": lint.code,
        "severity": lint.severity,
        "class": lint.class,
        "message": lint.message,
        "fix": lint.fix,
        "verify": lint.verify,
        "breaks": lint.breaks,
    });
    if let Some(at) = &lint.location {
        out["location"] = json!({ "file": at.file, "line": at.line, "column": at.column });
    }
    if let Some(measured) = &lint.measured {
        out["measured"] = measured.clone();
    }
    out
}

fn sibling_plain_models(spec: &str, source: &str, program: &Program) -> Vec<String> {
    if program.model.symmetry.is_empty() {
        return Vec::new();
    }
    let current = &program.model.name;
    spock_syntax::parse(source)
        .map(|f| spock_types::models(&f))
        .unwrap_or_default()
        .into_iter()
        .filter(|name| name != current)
        .filter(|name| {
            spock_types::load(spec, source, Some(name))
                .is_ok_and(|other| other.model.symmetry.is_empty())
        })
        .collect()
}

fn symmetry_choose(
    spec: &str,
    source: &str,
    program: &Program,
    breaker: &symmetry::Breaker,
    plain_models: &[String],
) -> Lint {
    let mut names: Vec<&str> =
        breaker.types.iter().map(|t| program.def(*t).name.as_str()).collect();
    names.sort();
    let ty = type_names(program, &breaker.types);
    let any_ty = names.join(" or ");
    let message = format!(
        "symmetry over {ty} may break soundness: `choose` picks the least match in spock's \
         value order, which compares {ty}'s atoms, so renaming atoms can pick a different value \
         whenever several values match"
    );
    let fix = format!(
        "make the condition pin one value (`x == e`), pick by a value that holds no {any_ty}, \
         or make the pick an input (`any x in S` in an action); else remove {ty} from \
         `symmetry`"
    );
    let verify = match plain_models {
        [] => format!(
            "add a sibling model without the symmetry, \
             `model {0}_plain {{ ..{0}; symmetry = []; }}`, and check that it gives the same \
             answer",
            program.model.name
        ),
        names => format!(
            "model {} checks this spec without a symmetry; check that it gives the same answer",
            names.join(", model ")
        ),
    };
    let location = span_location(spec, source, program, breaker.span);
    Lint {
        code: "symmetry-choose",
        severity: "warning",
        class: "soundness",
        message,
        location,
        span: Some(breaker.span),
        fix,
        verify,
        breaks: Vec::new(),
        measured: None,
    }
}

fn type_names(program: &Program, types: &[TypeId]) -> String {
    let mut names: Vec<&str> = types.iter().map(|t| program.def(*t).name.as_str()).collect();
    names.sort();
    match names.as_slice() {
        [one] => (*one).to_string(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
        [] => String::new(),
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
        span: Some(program.model.span),
        fix: format!(
            "add `symmetry = [{}];` to a sibling model, `model {model}_sym {{ ..{model}; \
             symmetry = [{}]; }}`, and keep {model} for commands that refuse a symmetry",
            names.join(", "),
            names.join(", ")
        ),
        verify: format!(
            "`spock check` rejects the symmetry if a constant names {ty}'s atoms unevenly; \
             then check both models (or `spock lint --measure N`) and compare their answers"
        ),
        breaks: vec!["liveness isn't checked under a symmetry".into()],
        measured,
    }
}

/// `symmetry-inert` for `inert`, one of `all`; the fix removes all of them at once.
fn inert_symmetry(
    program: &Program,
    inert: &symmetry::Candidate,
    all: &[symmetry::Candidate],
) -> Lint {
    let ty = &program.def(inert.ty).name;
    let model = &program.model.name;
    let kept: Vec<&str> = program
        .model
        .symmetry
        .iter()
        .filter(|id| all.iter().all(|c| c.ty != **id))
        .map(|id| program.def(*id).name.as_str())
        .collect();
    let fix = if kept.is_empty() {
        format!("delete `symmetry` from {model}")
    } else {
        format!("declare `symmetry = [{}];` in {model}", kept.join(", "))
    };
    Lint {
        code: "symmetry-inert",
        severity: "note",
        class: "simplify",
        message: format!(
            "{model}'s symmetry names {ty}, which has {} atom{} in {model}: the only renaming \
             of it is the identity, so it merges no states",
            inert.atoms,
            if inert.atoms == 1 { "" } else { "s" }
        ),
        location: None,
        span: Some(program.model.span),
        fix,
        verify: format!(
            "`spock check` of {model} finds the same distinct states with and without {ty} in \
             the symmetry"
        ),
        breaks: Vec::new(),
        measured: None,
    }
}

/// `dead-action` and `redundant-guard` via in-process `spock_engine::cover::cover`.
fn coverage_lints(spec: &str, source: &str, program: &Program, budget: u64) -> Vec<Lint> {
    let model = &program.model.name;
    let options = Options { max_distinct: Some(budget), ..Options::exact() };
    let (report, covered) = cover::cover(program, &options, &[Family::Guards]);
    let Some(covered) = covered else {
        let reason = match &report.outcome {
            Outcome::Ok => "it didn't run".to_string(),
            Outcome::AssumptionViolated { name } => format!("the check found assumption {name}"),
            Outcome::InvariantViolated { name, .. } => format!("the check found invariant {name}"),
            Outcome::PropertyViolated { name, .. } => {
                format!("the check found step property {name}")
            }
            Outcome::TemporalViolated { name, .. } => format!("the check found property {name}"),
            Outcome::Deadlock { .. } => "the check found deadlock".to_string(),
            Outcome::Error { message, .. } => message.clone(),
        };
        return vec![note(
            "coverage-unavailable",
            format!(
                "the coverage search gave no goals, so dead actions and redundant guards \
                 weren't looked for: {reason}"
            ),
            format!("run `spock check {spec} --model {model}` and fix what stops it"),
        )];
    };
    if !covered.actions.complete {
        return vec![note(
            "coverage-incomplete",
            format!(
                "the coverage search stopped at {} distinct states, before every \
                 state was explored, so it can't show an action, a guard or an arm \
                 unreachable",
                report.distinct
            ),
            format!("rerun with a larger `--max-distinct`, above {budget}"),
        )];
    }

    let mut lints = Vec::new();
    let constrained = covered.actions.constrained;
    for &action_id in &covered.actions.unreachable {
        let name = &program.actions[action_id.index()].name;
        lints.push(dead_action(spec, source, program, name, constrained));
    }

    let missed: Vec<&str> = covered
        .actions
        .unreachable
        .iter()
        .map(|id| program.actions[id.index()].name.as_str())
        .collect();
    let steps = spock_engine::trace::step_actions(program);
    let taken: Vec<&str> =
        steps.iter().map(String::as_str).filter(|a| !missed.contains(a)).collect();

    if let Some(guards) = &covered.guards {
        let mut models = None;
        for goal in guards {
            let action = program.actions[goal.action.index()].name.as_str();
            if goal.witness.is_none()
                && goal.complete
                && taken.contains(&action)
                && !is_domain_guard(program, action, goal)
            {
                let Some(location) = span_location(spec, source, program, goal.span) else {
                    continue;
                };
                let models =
                    models.get_or_insert_with(|| Models::of(spec, source, program, budget));
                if let Some(measured) = models.deletable(action, &location, goal.part.is_some()) {
                    let condition = span_text(spec, source, program, goal.span)
                        .unwrap_or_else(|| "?".to_string());
                    lints.push(redundant_guard(&condition, location, goal.span, action, measured));
                }
            }
        }
    }
    lints
}

/// Whether `goal`'s condition is `p in S` for a parameter `p` of `action`: the action's
/// contract for an input from outside the set, which `next` never offers when it draws `p` from
/// `S`. A driver can still deliver such an input, so the guard isn't redundant for tests.
fn is_domain_guard(program: &Program, action: &str, goal: &RequireGoal) -> bool {
    let Some(a) = program.actions.iter().find(|a| a.name == action) else { return false };
    let mut found = false;
    a.body.visit(
        &mut |e| {
            if let spock_ir::ExprKind::Binary(spock_ir::BinOp::In, lhs, _) = &e.kind
                && let spock_ir::ExprKind::Local(l) = lhs.kind
                && l.index() < a.params as usize
                && e.span == goal.span
            {
                found = true;
            }
        },
        &mut |_| {},
    );
    found
}

fn note(code: &'static str, message: String, fix: String) -> Lint {
    Lint {
        code,
        severity: "note",
        class: "coverage",
        message,
        location: None,
        span: None,
        fix,
        verify: String::new(),
        breaks: Vec::new(),
        measured: None,
    }
}

fn dead_action(spec: &str, source: &str, program: &Program, name: &str, constrained: bool) -> Lint {
    let action_span = program.actions.iter().find(|a| a.name == name).map(|a| a.span);
    let location = action_span.and_then(|span| span_location(spec, source, program, span));
    let within = if constrained { " within the model's constraints" } else { "" };
    Lint {
        code: "dead-action",
        severity: "warning",
        class: "spec-bug",
        message: format!(
            "{name} is never taken: no reachable state{within} enables it, so no test drives \
             it and the invariants never see its steps"
        ),
        location,
        span: action_span,
        fix: format!(
            "find the guard or the initial state that keeps {name} off, and fix it, or drop \
             {name} from `next` if the model is meant not to take it"
        ),
        verify: format!("`spock lint` no longer reports `dead-action` for {name}"),
        breaks: Vec::new(),
        measured: None,
    }
}

fn redundant_guard(
    condition: &str,
    location: Location,
    span: Span,
    action: &str,
    measured: Value,
) -> Lint {
    let condition = condition.split_whitespace().collect::<Vec<_>>().join(" ");
    Lint {
        code: "redundant-guard",
        severity: "note",
        class: "simplify",
        message: format!(
            "`{condition}` never alone refuses {action}: in every reachable state where it is \
             false, another guard, or the way `next` calls {action}, refuses it too, so it \
             adds no behavior and no refusal test"
        ),
        location: Some(location),
        span: Some(span),
        fix: format!(
            "remove `{condition}` from {action}, or keep it as documentation; if it should \
             matter, find the input that ought to reach it and let `next` offer it"
        ),
        verify: format!(
            "checked: without it, each model of the file in `measured.models` gives the same \
             answer, distinct states and transitions{}; `spock check` on each model after the \
             edit shows the same",
            unchecked(&measured)
        ),
        breaks: vec![
            "an implementation test that probes this refusal directly has no spec goal".into(),
        ],
        measured: Some(measured),
    }
}

/// The models a deletion couldn't be checked in, as a clause of `verify`.
fn unchecked(measured: &Value) -> String {
    let names: Vec<&str> =
        measured["unchecked"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    if names.is_empty() {
        String::new()
    } else {
        format!(" (not checked in {}: their searches didn't finish)", names.join(", "))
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
    let result = match &report.outcome {
        Outcome::Error { kind: ErrorKind::Budget, .. } => "budget".into(),
        outcome => answer(outcome),
    };
    json!({
        "distinct": report.distinct,
        "depth": report.depth,
        "complete": complete(report),
        "answer": result,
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
        Outcome::Error { .. } => "error".into(),
    }
}

pub(crate) fn span_location(
    spec: &str,
    source: &str,
    program: &Program,
    span: Span,
) -> Option<Location> {
    let path = program.files.get(span.file as usize)?;
    if path == spec {
        Some(Location::at(spec, source, span.lo))
    } else {
        let text = std::fs::read_to_string(path).ok()?;
        Some(Location::at(path, &text, span.lo))
    }
}

pub(crate) fn span_text(spec: &str, source: &str, program: &Program, span: Span) -> Option<String> {
    let path = program.files.get(span.file as usize)?;
    let slice = |text: &str| text.get(span.lo as usize..span.hi as usize).map(str::to_string);
    if path == spec {
        slice(source)
    } else {
        let text = std::fs::read_to_string(path).ok()?;
        slice(&text)
    }
}

#[test]
fn symmetry_advice_keeps_large_factorials_exact() {
    for n in [20, 21] {
        let atoms = (0..n).map(|i| format!("p{i}")).collect::<Vec<_>>().join(", ");
        let source = format!(
            "type P;
             struct State {{ owner: Option<P> }}
             impl State {{
                 action init() -> State {{ State {{ owner: None }} }}
                 action next(self) -> State {{ any x: P {{ Self {{ owner: Some(x) }} }} }}
             }}
             model m {{ type P = {{{atoms}}}; init = State::init; next = State::next; }}"
        );
        let path = "atoms.spock";
        let program = spock_types::load(path, &source, Some("m")).unwrap();
        let options = LintOptions { no_search: true, ..LintOptions::default() };
        let report = lint(path, &source, &program, &options);
        assert_eq!(report.lints.len(), 1);
        let finding = &report.lints[0];
        assert_eq!(finding.code, "symmetry-undeclared");
        let message = &finding.message;
        if n == 20 {
            assert!(message.ends_with("at most 2432902008176640000x fewer states"), "{message}");
        } else {
            assert!(message.contains("21! permutations of P"), "{message}");
            assert!(!message.contains("x fewer states"), "{message}");
        }
    }
}

#[cfg(test)]
mod measurement_tests {
    use super::*;

    fn measure(atoms: usize, budget: u64) -> LintReport {
        let values = (0..atoms).map(|i| format!("p{i}")).collect::<Vec<_>>().join(", ");
        let source = format!(
            "type P;
             type Q;
             struct State {{ owner: Option<P>, q: Option<Q> }}
             impl State {{
                 action init() -> State {{ State {{ owner: None, q: None }} }}
                 action next(self) -> State {{ any p: P {{ Self {{ ..self, owner: Some(p) }} }} }}
             }}
             model combined {{
                 type P = {{{values}}};
                 type Q = {{a, b, c, d}};
                 init = State::init;
                 next = State::next;
                 symmetry = [Q];
             }}"
        );
        let path = "combined.spock";
        let program = spock_types::load(path, &source, Some("combined")).unwrap();
        let options = LintOptions { measure: Some(budget), no_search: true, ..Default::default() };
        lint(path, &source, &program, &options)
    }

    #[test]
    fn a_rejected_symmetry_is_not_a_completed_comparison() {
        for budget in [80, 2] {
            let report = measure(21, budget);
            let finding = &report.lints[0];
            let m = finding.measured.as_ref().unwrap();
            assert_eq!(m["complete"], false, "{m}");
            assert_eq!(m["without"]["answer"], if budget == 80 { "ok" } else { "budget" });
            assert_eq!(m["with"]["answer"], "error");
            assert_eq!(m["with"]["complete"], false);
            let reason = m["with"]["error"].as_str().unwrap();
            assert!(reason.contains("362880 renamings"), "{reason}");
            assert_eq!(m["error"], format!("with symmetry: {reason}"));
            for key in ["factor", "same_answer", "at_depth"] {
                assert!(m.get(key).is_none(), "{m}");
            }
            assert_eq!(finding.class, "verification");
            assert!(!finding.fix.contains("symmetry ="));
            assert!(format_text(&report).contains(reason));
        }
    }

    #[test]
    fn finishing_at_the_budget_differs_from_stopping_at_it() {
        let report = measure(2, 3);
        let m = report.lints[0].measured.as_ref().unwrap();
        assert_eq!(m["without"]["distinct"], 3);
        assert_eq!(m["complete"], true, "{m}");
        assert_eq!(m["same_answer"], true);
        assert_eq!(m["factor"], 1.5);

        let report = measure(2, 2);
        let m = report.lints[0].measured.as_ref().unwrap();
        assert_eq!(m["complete"], false);
        assert_eq!(m["without"]["answer"], "budget");
        assert_eq!(m["with"]["complete"], true);
        assert_eq!(m["at_depth"]["depth"], 1);
        assert!(m.get("factor").is_none() && m.get("same_answer").is_none());
        assert!(m.get("error").is_none());
    }
}
