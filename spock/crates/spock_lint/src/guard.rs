//! Verifying `redundant-guard` by deleting the guard and re-running exact BFS across every
//! model of the file whose search finishes: a guard one model's constants make redundant may
//! be the one that keeps another model's invariant.
//!
//! Adapted from Josh Vera's `lint_guard.rs` in `vrai-lang/vrai` (MIT).

use serde_json::{Value, json};
use spock_engine::{ErrorKind, Options, Outcome, Report};
use spock_ir::{BinOp, Expr, ExprKind, Program, Step};
use spock_report::json::Location;

use crate::answer;

/// What deleting a guard does to one model's search.
enum Effect {
    /// The same answer, states and transitions, with the deleted model's numbers.
    Same(Value),
    /// A different answer, states or transitions.
    Changed,
    /// A search stopped without an answer, or the guard isn't in the model.
    Unknown,
}

/// One model of the file, and its search once a deletion asks for it.
struct Model {
    name: String,
    program: Program,
    report: Option<Report>,
}

/// The file's models: the linted one first, then the others. A guard one model makes
/// redundant may be load-bearing in another, with other constants, so a deletion is checked
/// in each.
pub(crate) struct Models {
    models: Vec<Model>,
    budget: u64,
}

impl Models {
    pub(crate) fn of(spec: &str, source: &str, program: &Program, budget: u64) -> Models {
        let linted = &program.model.name;
        let mut models =
            vec![Model { name: linted.clone(), program: program.clone(), report: None }];
        let names = spock_syntax::parse(source).map(|f| spock_types::models(&f));
        for name in names.unwrap_or_default().into_iter().filter(|m| m != linted) {
            if let Ok(program) = spock_types::load(spec, source, Some(&name)) {
                models.push(Model { name, program, report: None });
            }
        }
        Models { models, budget }
    }

    /// The comparison when deleting the guard at `location` (or its conjunct there when
    /// `part`) from `action` changes nothing in the linted model and in each other model
    /// whose searches finish; `None` when it changes something in any model, or when the
    /// linted model's searches don't finish or a sibling uses a view.
    pub(crate) fn deletable(
        &mut self,
        action: &str,
        location: &Location,
        part: bool,
    ) -> Option<Value> {
        // The fix edits a shared guard. A quotient cannot justify that edit, and the
        // default recommendation does not show the list of unchecked siblings.
        if self.models.iter().any(|model| model.program.model.view.is_some()) {
            return None;
        }
        let budget = self.budget;
        let mut checked = serde_json::Map::new();
        let mut unchecked = Vec::new();
        for (i, model) in self.models.iter_mut().enumerate() {
            match model.effect(action, location, part, budget) {
                Effect::Same(numbers) => {
                    checked.insert(model.name.clone(), numbers);
                }
                Effect::Changed => return None,
                Effect::Unknown if i == 0 => return None,
                Effect::Unknown => unchecked.push(model.name.clone()),
            }
        }
        Some(json!({
            "budget": budget,
            "models": checked,
            "unchecked": unchecked,
            "same_answer": true,
            "same_states": true,
            "same_transitions": true,
        }))
    }
}

impl Model {
    fn effect(&mut self, action: &str, location: &Location, part: bool, budget: u64) -> Effect {
        let Some(without) = without_guard(&self.program, action, location, part) else {
            return Effect::Unknown;
        };
        // A counterexample can arrive at the limit. Only the outcome tells us we stopped.
        let budget_stop =
            |r: &Report| matches!(r.outcome, Outcome::Error { kind: ErrorKind::Budget, .. });
        let before = self.report.get_or_insert_with(|| search(&self.program, budget));
        if budget_stop(before) {
            return Effect::Unknown;
        }
        let after = search(&without, budget);
        if budget_stop(&after) {
            return Effect::Unknown;
        }
        // Two failures verify nothing. A deletion that introduces or removes a failure
        // must still veto the suggestion, even in a sibling model.
        match (&before.outcome, &after.outcome) {
            (Outcome::Error { .. }, Outcome::Error { .. }) => return Effect::Unknown,
            (Outcome::Error { .. }, _) | (_, Outcome::Error { .. }) => return Effect::Changed,
            _ => {}
        }
        if answer(&before.outcome) == answer(&after.outcome)
            && before.distinct == after.distinct
            && before.generated == after.generated
        {
            Effect::Same(json!({
                "answer": answer(&after.outcome),
                "distinct": after.distinct,
                "generated": after.generated,
            }))
        } else {
            Effect::Changed
        }
    }
}

fn search(program: &Program, budget: u64) -> Report {
    let options = Options { max_distinct: Some(budget), ..Options::exact() };
    spock_check::check(program, &options, None).report
}

/// `program` with the require of `action` that starts at `location`, or its conjunct there
/// when `part`, made `true`.
fn without_guard(
    program: &Program,
    action: &str,
    location: &Location,
    part: bool,
) -> Option<Program> {
    let place = (location.line, location.column);
    let index = program.files.iter().position(|f| f == &location.file)? as u32;
    let text = std::fs::read_to_string(&location.file).ok()?;
    let starts_here =
        |e: &Expr| e.span.file == index && spock_syntax::line_col(&text, e.span.lo) == place;
    let mut out = program.clone();
    let a = out.actions.iter_mut().find(|a| a.name == action)?;
    delete(&mut a.body, &starts_here, part).then_some(out)
}

/// Makes the first require condition that `here` picks, or with `part` the first conjunct of
/// one, `true`.
fn delete(step: &mut Step, here: &impl Fn(&Expr) -> bool, part: bool) -> bool {
    match step {
        Step::If { cond, then, otherwise } => {
            let found = if part {
                conjunct(cond, here)
            } else if here(cond) {
                cond.kind = ExprKind::Bool(true);
                true
            } else {
                false
            };
            found || delete(then, here, part) || delete(otherwise, here, part)
        }
        Step::Let { then, .. } | Step::OneOf { then, .. } | Step::Bind { then, .. } => {
            delete(then, here, part)
        }
        Step::Any(steps) => steps.iter_mut().any(|s| delete(s, here, part)),
        Step::Match { arms, .. } => arms.iter_mut().any(|(_, s)| delete(s, here, part)),
        Step::Yield(_) | Step::Stop | Step::Random { .. } => false,
    }
}

/// Makes the conjunct of `e` that `here` picks, one that isn't itself a conjunction, `true`.
fn conjunct(e: &mut Expr, here: &impl Fn(&Expr) -> bool) -> bool {
    if let ExprKind::Binary(BinOp::And, a, b) = &mut e.kind {
        return conjunct(a, here) || conjunct(b, here);
    }
    if here(e) {
        e.kind = ExprKind::Bool(true);
        return true;
    }
    false
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use crate::{LintOptions, lint};

    const SPEC: &str =
        concat!(env!("CARGO_MANIFEST_DIR"), "/../spock/tests/fixtures/lint_models.spock");

    fn deletions(source: &str, max_distinct: u64) -> Vec<Value> {
        let program = spock_types::load(SPEC, source, Some("small")).unwrap();
        let options = LintOptions { max_distinct, ..LintOptions::default() };
        lint(SPEC, source, &program, &options)
            .lints
            .into_iter()
            .filter(|l| l.code == "redundant-guard")
            .map(|l| l.measured.unwrap())
            .collect()
    }

    #[test]
    fn viewed_sibling_needs_the_guard_even_when_the_linted_model_does_not() {
        let source = std::fs::read_to_string(SPEC)
            .unwrap()
            .replace("fn low(", "fn identity(self) -> State { self } fn low(")
            .replace("model big {", "model big { view = State::identity;");

        // Keep the guard at its on-disk location. It is redundant in small alone.
        let (small, _) = source.split_once("model big {").unwrap();
        assert_eq!(deletions(small, 80).len(), 1);
        // Keep MAX = 5. Removing the guard lets big increment past low's bound.
        let without = source.replace("require self.n < 3;", "");
        let broken = spock_types::load(SPEC, &without, Some("big")).unwrap();
        let report = spock_engine::check(&broken, &spock_engine::Options::exact());
        let spock_engine::Outcome::InvariantViolated { name, trace } = &report.outcome else {
            panic!("expected the missing guard to break low: {report:?}");
        };
        assert_eq!(name, "State::low");
        assert_eq!(trace.last().unwrap().fields, [spock_ir::Value::Int(4)]);
        let findings = deletions(&source, 80);
        assert!(findings.is_empty(), "{findings:?}");

        let program = spock_types::load(SPEC, &source, Some("big")).unwrap();
        let report = lint(SPEC, &source, &program, &LintOptions::default());
        assert!(report.lints.iter().any(|l| l.code == "coverage-unavailable"));
        assert!(
            !report
                .lints
                .iter()
                .any(|l| { matches!(l.code, "dead-arm" | "dead-action" | "redundant-guard") })
        );
    }

    #[test]
    fn a_counterexample_at_the_limit_vetoes_deletion() {
        let source = std::fs::read_to_string(SPEC).unwrap();
        // Without self.n < 3, big breaks low on the fifth distinct state.
        let findings = deletions(&source, 5);
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn finishing_at_the_limit_counts_but_a_budget_stop_does_not() {
        let source = std::fs::read_to_string(SPEC).unwrap();
        let findings = deletions(&source, 3);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0]["models"]["small"]["distinct"], 3);
        assert_eq!(findings[0]["unchecked"], json!(["big"]));
        assert!(deletions(&source, 2).is_empty());
    }

    #[test]
    fn a_deletion_that_makes_a_sibling_undefined_is_vetoed() {
        // Only removing the guard lets big reach 4, where the invariant is undefined.
        let source =
            std::fs::read_to_string(SPEC).unwrap().replace("self.n <= 3", "1 / (4 - self.n) >= 0");
        let findings = deletions(&source, 80);
        assert!(findings.is_empty(), "{findings:?}");
    }

    #[test]
    fn two_failed_evaluations_do_not_verify_a_deletion() {
        // Change only big's constant, leaving the guard's source location intact.
        let source = std::fs::read_to_string(SPEC).unwrap().replace("MAX = 5", "MAX = 1 / 0");
        let findings = deletions(&source, 80);
        assert_eq!(findings.len(), 1);
        let m = &findings[0];
        assert_eq!(m["unchecked"], json!(["big"]), "{m}");
        assert!(m["models"].get("big").is_none());
        assert_eq!(m["models"]["small"]["answer"], "ok");
    }
}
