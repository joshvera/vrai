//! Shared action, guard and write goals of `spock check --cover` in one search (RFD0016).
//!
//! Each family (guards, writes) is a transform of the program that
//! adds goal actions, each a stutter, and binds them in `next` beside the action they're
//! about. Stutters add no states, so the goals of every family fit in one program whose
//! states are the model's: one breadth-first search finds a shortest witness for each, where
//! a search per family would explore the same states once per family.
//!
//! The model's own answer comes from a search of the model as written, as `--cover actions`
//! gives it; the goals come from a second search of a copy that checks nothing. Each goal is
//! in `Builtin::Defined`: where it is undefined (a negated require that makes the rest of its
//! action fail, a wrong write with no value) it is only not met, so no goal can stop the
//! search, and every goal is the one the family asks for. Guards search their unique-cause and
//! short-circuit goals together; each goal's report takes the witness its family prefers.

#[path = "negated_guards.rs"]
pub mod negated_guards;

use std::collections::HashMap;

use spock_ir::{ActionId, Program};

use crate::report::{Coverage, Options, Report, State};
use crate::requires::{self, RequireGoal};
use crate::writes::{self, WriteGoal};

/// A goal family of `--cover`.
#[cfg_attr(
    not(feature = "experimental-history-goals"),
    doc = r#"
The experimental history APIs are absent from default builds.

```compile_fail
use spock_engine::cover::Family::History;
```
```compile_fail
use spock_engine::cover::with_history;
```
```compile_fail
use spock_engine::history;
```
"#
)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Family {
    /// A shortest behavior ending in each action of `next`.
    Actions,
    /// A state where each guard alone disables an input.
    Guards,
    /// A state where each plausible wrong write would write something else.
    Writes,
    /// Experimental F0027 ladder, searched independently after shared coverage.
    #[cfg(feature = "experimental-history-goals")]
    History,
}

impl Family {
    pub fn case_name(self) -> &'static str {
        match self {
            Self::Actions => "action",
            Self::Guards => "guard",
            Self::Writes => "write",
            #[cfg(feature = "experimental-history-goals")]
            Self::History => "history",
        }
    }

    pub fn report_key(self) -> &'static str {
        match self {
            Self::Actions => "actions",
            Self::Guards => "guards",
            Self::Writes => "writes",
            #[cfg(feature = "experimental-history-goals")]
            Self::History => "history",
        }
    }
}

/// A positive test of refusal for case replay. The final input must match
/// `entry` in the augmented program with the recorded arguments. Its stutter
/// is evidence for the guard, never a step of the case's prefix.
pub struct RefusalProbe {
    pub action: ActionId,
    pub spans: Vec<spock_ir::Span>,
    pub entry: ActionId,
}

/// What the search found for each family asked for.
#[derive(Debug, Default)]
pub struct Covered {
    pub actions: Coverage,
    #[cfg(feature = "experimental-history-goals")]
    pub history: Option<Vec<crate::history::HistoryGoal>>,
    pub guards: Option<Vec<RequireGoal>>,
    pub writes: Option<Vec<WriteGoal>>,
    /// Present only for explicit experimental whole-action coverage.
    pub negated_guards: Option<Vec<negated_guards::NegatedGuardGoal>>,
    /// The goals a cap kept out, so none is left out silently.
    pub truncated: Vec<Truncated>,
    /// Ordinary coverage searches: 1 for actions alone, 2 when the goals fit in
    /// one search, more when a family needed its own.
    pub searches: u32,
    /// Separate accounting keeps the ordinary families' report stable.
    #[cfg(feature = "experimental-history-goals")]
    pub history_searches: u32,
    /// The goals' search's report when it failed though the model's check passed: the
    /// families other than actions then have no goals.
    pub failure: Option<Report>,
    /// The families asked for that weren't searched, with why: under step constraints,
    /// condition and write goals, whose taken inputs' real steps aren't checked against the
    /// constraints yet (F0005). Guard goals are searched.
    pub unsupported: Vec<(Family, Unsupported)>,
}

/// Why a family wasn't searched.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unsupported {
    /// The model has step constraints; the family's goals are stutters.
    StepConstraints,
    #[cfg(feature = "experimental-history-goals")]
    Symmetry,
    #[cfg(feature = "experimental-history-goals")]
    Walks,
}

impl Unsupported {
    /// The name in a JSON report.
    pub fn as_str(self) -> &'static str {
        match self {
            Unsupported::StepConstraints => "step_constraints",
            #[cfg(feature = "experimental-history-goals")]
            Unsupported::Symmetry => "symmetry",
            #[cfg(feature = "experimental-history-goals")]
            Unsupported::Walks => "walks",
        }
    }
}

/// Goals a cap kept out of a family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Truncated {
    /// An action with more wrong versions of its writes than
    /// [`crate::writes::MAX_PER_ACTION`]: the first `cap` are goals, `left_out` more aren't.
    Writes { action: ActionId, cap: usize, left_out: usize },
}

/// The goal families' program: `program` with every requested family's goal actions bound
/// in `next`, and nothing to check. Shared by [`plan`] and [`cover`], so the goals a plan lists
/// are the goals a search looks for.
struct Augmented {
    program: Program,
    base: usize,
    guards: Option<Vec<requires::Goal>>,
    writes: Option<Vec<writes::Goal>>,
    refusals: Option<Vec<negated_guards::Goal>>,
    truncated: Vec<Truncated>,
}

fn augment(program: &Program, families: &[Family], refusals: bool) -> Augmented {
    let want = |f: Family| families.contains(&f);
    let mut augmented = program.clone();
    let model = &mut augmented.model;
    model.invariants.clear();
    model.refinements.iter_mut().for_each(|r| r.images = None);
    model.step_properties.clear();
    model.properties.clear();
    model.fairness.clear();
    let base = augmented.actions.len();
    let mut out = Augmented {
        program: augmented,
        base,
        guards: None,
        writes: None,
        refusals: None,
        truncated: Vec::new(),
    };
    if want(Family::Guards) {
        let (p, goals) = requires::augment(&out.program, base);
        out.program = p;
        out.guards = Some(goals);
    }
    if want(Family::Writes) {
        let (mut p, goals, left_out) = writes::augment(&out.program, base);
        out.truncated.extend(left_out.into_iter().map(|(action, left_out)| Truncated::Writes {
            action,
            cap: writes::MAX_PER_ACTION,
            left_out,
        }));
        writes::bind_probes(&mut p, base, &goals);
        out.program = p;
        out.writes = Some(goals);
    }
    if refusals {
        out.refusals = Some(negated_guards::augment(program, &mut out.program));
    }
    out
}

/// Each family's goals from the witnesses `found` reached (none, for a [`plan`]).
/// `walked`: the goals come from one random walk ([`cover_by_walks`]), not a search.
fn finish(covered: &mut Covered, augmented: &Augmented, found: &Coverage, walked: bool) {
    let Augmented { guards, writes, truncated, .. } = augmented;
    let (guards, writes) = (guards.clone(), writes.clone());
    covered.truncated.extend(truncated.iter().cloned());
    let mut reached: HashMap<ActionId, Vec<State>> = found.witnesses.iter().cloned().collect();
    covered.negated_guards = augmented
        .refusals
        .as_ref()
        .map(|goals| negated_guards::finish(goals, &mut reached, found, covered.searches == 0));
    covered.guards = guards.map(|g| requires::finish(g, &mut reached, found, walked));
    covered.writes = writes.map(|g| writes::finish(g, &mut reached, found));
}

/// Every goal the families of a [`cover`] would search for, without searching: the step
/// actions of `next` are all missing and no goal has a witness. A plan's missing witnesses
/// are not search results; its `actions.complete` is false and its depth 0.
pub fn plan(program: &Program, families: &[Family]) -> Covered {
    plan_selected(program, families, false)
}

fn plan_selected(program: &Program, families: &[Family], refusals: bool) -> Covered {
    let names = crate::trace::step_actions(program);
    let constrained =
        !program.model.constraints.is_empty() || !program.model.step_constraints.is_empty();
    let actions = Coverage {
        unreachable: (0..program.actions.len())
            .map(|i| ActionId(i as u32))
            .filter(|id| names.contains(&program.actions[id.index()].name))
            .collect(),
        constrained,
        ..Coverage::default()
    };
    let mut covered = Covered { actions, ..Covered::default() };
    #[cfg(feature = "experimental-history-goals")]
    if families.contains(&Family::History) {
        covered.history = Some(crate::history::plan(program));
    }
    let augmented = augment(program, families, refusals);
    let found = Coverage { complete: false, depth: 0, ..covered.actions.clone() };
    finish(&mut covered, &augmented, &found, false);
    covered
}

/// The model's answer, and each family's goals with their witnesses. When the model's own
/// check fails there is no coverage. When it passes but the goals' search fails (a limit, or an
/// error outside any goal), the coverage has the actions and that search's report in
/// [`Covered::failure`], with no goals: the model's answer is never replaced by the goals'.
pub fn cover(
    program: &Program,
    options: &Options,
    families: &[Family],
) -> (Report, Option<Covered>) {
    cover_selected(program, options, families, false)
}

fn cover_selected(
    program: &Program,
    options: &Options,
    families: &[Family],
    refusals: bool,
) -> (Report, Option<Covered>) {
    #[cfg(not(feature = "experimental-history-goals"))]
    {
        shared_cover(program, options, families, refusals)
    }
    #[cfg(feature = "experimental-history-goals")]
    with_history(
        program,
        options,
        families,
        refusals,
        std::num::NonZeroUsize::new(8).unwrap_or(std::num::NonZeroUsize::MIN),
    )
}

/// Experimental F0027 cover. A nonzero limit keeps the first K distinct hits.
/// Pass [`crate::history::SeedSelection::ByDepth`] to spread roots across depths.
#[cfg(feature = "experimental-history-goals")]
pub fn with_history(
    program: &Program,
    options: &Options,
    families: &[Family],
    refusals: bool,
    selection: impl Into<crate::history::SeedSelection>,
) -> (Report, Option<Covered>) {
    with_history_budget(program, options, families, refusals, selection, options.max_distinct)
}

/// Keep the model check and ordinary families on their original budget.
/// Each history stage has its own level-boundary stop.
#[cfg(feature = "experimental-history-goals")]
pub fn with_history_budget(
    program: &Program,
    options: &Options,
    families: &[Family],
    refusals: bool,
    selection: impl Into<crate::history::SeedSelection>,
    stage_max_distinct: Option<u64>,
) -> (Report, Option<Covered>) {
    if !families.contains(&Family::History) {
        return shared_cover(program, options, families, refusals);
    }
    let shared: Vec<_> = families.iter().copied().filter(|f| *f != Family::History).collect();
    let (report, mut covered) = shared_cover(program, options, &shared, refusals);
    if let Some(c) = &mut covered
        && c.failure.is_none()
    {
        let stage_options = Options { max_distinct: stage_max_distinct, ..*options };
        crate::history::ladder(program, &stage_options, selection.into(), c);
    }
    (report, covered)
}

fn shared_cover(
    program: &Program,
    options: &Options,
    families: &[Family],
    refusals: bool,
) -> (Report, Option<Covered>) {
    let (report, coverage) = crate::cover_actions(program, options);
    let Some(actions) = coverage else { return (report, None) };
    let mut covered = Covered { actions, searches: 1, ..Covered::default() };
    let goals: Vec<Family> = families.iter().copied().filter(|f| *f != Family::Actions).collect();
    if goals.is_empty() && !refusals {
        return (report, Some(covered));
    }
    // Under step constraints only guard goals are searched (F0005): a guard goal's input is
    // refused, so it takes no step to constrain, its prefix is a stored path, and its probe's
    // stutter is exempt as every stutter is. Write goals whose input is
    // taken would need its real step checked against the constraints, which they don't do yet.
    let mut families = families.to_vec();
    if !program.model.step_constraints.is_empty() {
        let (kept, unsupported): (Vec<Family>, Vec<Family>) =
            goals.iter().partition(|f| **f == Family::Guards);
        covered.unsupported =
            unsupported.iter().map(|f| (*f, Unsupported::StepConstraints)).collect();
        if kept.is_empty() && !refusals {
            return (report, Some(covered));
        }
        families.retain(|f| *f == Family::Actions || *f == Family::Guards);
    }
    let augmented = augment(program, &families, refusals);
    // No family has a goal: nothing for a second search to find.
    let found = if augmented.program.actions.len() == augmented.base {
        Coverage { witnesses: Vec::new(), ..covered.actions.clone() }
    } else {
        let (searched, found) = crate::cover_actions(&augmented.program, options);
        covered.searches += 1;
        match found {
            Some(found) => found,
            None => {
                covered.failure = Some(searched);
                return (report, Some(covered));
            }
        }
    };
    finish(&mut covered, &augmented, &found, false);
    (report, Some(covered))
}

/// What [`cover_by_walks`] hands each walk to: its index, report, coverage, and the walk.
pub type EachWalk<'a> = dyn Fn(usize, Report, Option<Covered>, &crate::walk::Walked) + Sync + 'a;

/// The goals each of many random walks reaches ([`crate::walk::Walk`]): `cover` with the
/// search replaced by each walk in turn. The families' goals are generated, and their program
/// compiled, once for every walk ([`crate::walks`]), so a walk costs only its own steps.
///
/// Each walk picks among the model's own actions only; a goal is reached when its goal action
/// has a successor at some state the walk passes, and its witness is the walk up to that
/// state, then the goal's step. An action is reached when the walk takes it. Nothing is
/// complete: a goal the walk misses is `budget_exhausted`, never unreachable.
///
/// `each` gets every walk as it ends, in order: its index in `walks`, the report and coverage
/// a run of that walk alone gives (no coverage when the walk was refused or has no state),
/// and the walk. A walk's answer doesn't depend on the others in the batch. The report
/// returned is the run's: the initial states' answer, or what stopped the run. Each walk's
/// report is a check of the states it took: an invariant, a type or a step property the walk
/// breaks is its outcome, and the walk stops there.
///
/// Without `witnesses`, each witness is only its last state (and the goal's step): every
/// goal's status is the same, and a walk doesn't copy its prefix once per goal it reached.
pub fn cover_by_walks(
    program: &Program,
    options: &Options,
    families: &[Family],
    witnesses: bool,
    walks: &[crate::walk::Walk],
    each: &EachWalk<'_>,
) -> Report {
    let goals: Vec<Family> = families.iter().copied().filter(|f| *f != Family::Actions).collect();
    let mut augmented = augment(program, &goals, false);
    // A walk takes only the model's own steps (`pick_below`), so the states it passes are
    // the model's and their checks apply: the walk checks them as the search would. Goal
    // steps are only noted, never taken, so no goal state is checked. The properties' safety
    // parts are invariants and step properties of the walk too, and the parts only a whole
    // graph decides (liveness, branching, past) are reported unchecked.
    let model = &mut augmented.program.model;
    model.invariants.clone_from(&program.model.invariants);
    model.step_properties.clone_from(&program.model.step_properties);
    model.properties.clone_from(&program.model.properties);
    model.fairness.clone_from(&program.model.fairness);
    let base = augmented.base;
    let picking: Vec<crate::walk::Walk> = walks
        .iter()
        .map(|walk| crate::walk::Walk {
            seed: walk.seed,
            steps: walk.steps,
            weights: walk.weights.clone(),
            pick_below: Some(base),
            ..Default::default()
        })
        .collect();
    let names = crate::trace::step_actions(program);
    // Where a witness ending at state `at` starts.
    let from = |at: usize| if witnesses { 0 } else { at };
    let covered = |walked: &crate::walk::Walked| {
        let mut witnesses: Vec<(ActionId, Vec<State>)> = Vec::new();
        for (i, st) in walked.trace.iter().enumerate().skip(1) {
            if let Some(a) = st.action
                && !witnesses.iter().any(|(w, _)| *w == a)
            {
                witnesses.push((a, walked.trace[from(i)..=i].to_vec()));
            }
        }
        let actions = Coverage {
            unreachable: (0..base)
                .map(|i| ActionId(i as u32))
                .filter(|id| names.contains(&program.actions[id.index()].name))
                .filter(|id| !witnesses.iter().any(|(w, _)| w == id))
                .collect(),
            witnesses: witnesses.clone(),
            complete: false,
            depth: 0,
            ..Coverage::default()
        };
        let mut found = actions.clone();
        for (goal, at, step) in &walked.goals {
            let mut trace = walked.trace[from(*at)..=*at].to_vec();
            trace.push(step.clone());
            found.witnesses.push((*goal, trace));
        }
        let mut covered = Covered { actions, searches: 1, ..Covered::default() };
        #[cfg(feature = "experimental-history-goals")]
        if families.contains(&Family::History) {
            covered.unsupported.push((Family::History, Unsupported::Walks));
        }
        finish(&mut covered, &augmented, &found, true);
        covered
    };
    let batch = crate::walk::Walks {
        walks: &picking,
        each: &|i, report, walked| {
            let found =
                (walked.refused.is_none() && !walked.trace.is_empty()).then(|| covered(&walked));
            each(i, report, found, &walked);
        },
        probe: false,
    };
    crate::walks(&augmented.program, options, &batch)
}

/// State methods reachable by tail calls on the current state. Other step actions
/// get action goals only.
pub fn probed(program: &Program) -> Vec<ActionId> {
    requires::guarded(program, program.actions.len())
}
