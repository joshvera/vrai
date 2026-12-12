//! The obligations of a model's `rankings` (F0017 §7), as proof tasks.
//!
//! Each is a predicate the front end made (`spock_types`'s `lower/ranking.rs`). A state's
//! holds of every state of the inductive invariant and the constraints; a step's of every step
//! of `next` between two such states that changes the state. Their arithmetic owes the bounds
//! VCs of any other predicate (VC 4). With rankings the model also owes VC 5, that each
//! fairness condition's action is a sub-action of `next`: decided by `spock_ir::sub_action`
//! where it applies and put to the solver otherwise. VC 6, whether a fairness action is ever
//! enabled only by steps the constraints exclude, is asked and reported, and no proof depends
//! on it.

use serde::{Deserialize, Serialize};

use super::{VcTask, branch_smt, declare, state_field_count, wd_fast_bodies, written_fields};
use crate::{
    encode::{Encoded, EvalCheck, NamedPred},
    evidence::ObligationKind,
    source::Source,
};

/// Whether the constrained system's enabledness is the engine's, which ignores the constraints,
/// for every fairness condition of the model (F0017 §3, VC 6).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Agree {
    /// They agree on the invariant: the proof and `spock check` speak of the same behaviors.
    Yes,
    /// Some state of the invariant enables a fairness action only by a step the constraints
    /// exclude. `spock check` counts it enabled there and discards the behavior that waits.
    No,
    Unknown,
}

/// How one fairness condition's action is a sub-action of `next` (VC 5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubAction {
    /// `weakly_fair(State::system)`.
    pub fairness: String,
    /// `rule A`, `rule B`, `next itself`, or `the solver`.
    pub by: String,
}

/// What `spock prove` says of a model with `rankings`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LivenessReport {
    /// The properties the rankings certify: all of them when every obligation of the model is
    /// proved, and none otherwise.
    pub certified: Vec<String>,
    pub sub_actions: Vec<SubAction>,
    pub agree: Agree,
}

impl LivenessReport {
    /// The report of `enc`'s model, if it has rankings. `proved` says whether every obligation
    /// is; `agree` are the outcomes of the VC 6 tasks, `Some(true)` for a proved one and
    /// `Some(false)` for one with a counterexample.
    pub(super) fn of(enc: &Encoded<'_>, proved: bool, agree: &[Option<bool>]) -> Option<Self> {
        if enc.rankings.is_empty() {
            return None;
        }
        let agree = if agree.contains(&Some(false)) {
            Agree::No
        } else if agree.iter().all(|a| *a == Some(true)) {
            Agree::Yes
        } else {
            Agree::Unknown
        };
        let certified = match proved {
            true => enc.rankings.iter().map(|r| r.property.clone()).collect(),
            false => Vec::new(),
        };
        let sub_actions = enc
            .closure
            .iter()
            .map(|c| SubAction {
                fairness: c.name.clone(),
                by: c.rule.map_or("the solver", |rule| rule.label()).to_owned(),
            })
            .collect();
        Some(LivenessReport { certified, sub_actions, agree })
    }
}

/// The hypotheses `build_tasks` shares with these obligations.
pub(super) struct Hypotheses<'a> {
    pub(super) enc: &'a Encoded<'a>,
    /// `s_cur` is a state of the invariant and the constraints.
    pub(super) pre: &'a str,
    /// The same, and the invariant's own evaluation checks.
    pub(super) pre_wd: &'a str,
    pub(super) has_pre_wd: bool,
    /// `s_next` is in the constrained model.
    pub(super) step_in: &'a str,
    pub(super) discharged: &'a dyn Fn(&EvalCheck) -> bool,
}

impl Hypotheses<'_> {
    /// Queues VCs 0 to 5. Returns the number of obligations proved without the solver.
    pub(super) fn required(&self, tasks: &mut Vec<VcTask>) -> usize {
        let mut statically_proved = 0;
        for (vc, pred) in self.enc.rankings.iter().flat_map(|r| &r.vcs) {
            statically_proved += match vc.of_step() {
                true => self.of_steps(pred, tasks),
                false => self.of_states(pred, tasks),
            };
        }
        for c in &self.enc.closure {
            statically_proved += match &c.sub_action {
                Some(pred) => self.of_states(pred, tasks),
                None => 1,
            };
        }
        statically_proved
    }

    /// Queues VC 6 for each fairness condition: reported, and required by nothing.
    pub(super) fn agree(&self, tasks: &mut Vec<VcTask>) {
        for pred in self.enc.closure.iter().filter_map(|c| c.agree.as_ref()) {
            let mut body = Source::from(self.pre.to_owned());
            declare(&mut body, &pred.skolems, &pred.axioms);
            writeln!(body, "(assert (not {}))", pred.smt);
            tasks.push(state_task(ObligationKind::SafetyInvariant, pred, body.into_string()));
        }
    }

    /// `pred` holds of every state of the invariant, and evaluates there.
    fn of_states(&self, pred: &NamedPred, tasks: &mut Vec<VcTask>) -> usize {
        let mut prefix_no_wd = Source::from(self.pre.to_owned());
        let mut prefix = Source::from(self.pre_wd.to_owned());
        declare(&mut prefix_no_wd, &pred.skolems, &pred.axioms);
        declare(&mut prefix, &pred.skolems, &pred.axioms);
        let statically_proved = self.evaluates(pred, None, (&prefix_no_wd, &prefix), tasks);
        let body = format!("{prefix_no_wd}(assert (not {}))\n", pred.smt);
        tasks.push(state_task(ObligationKind::SafetyInvariant, pred, body));
        statically_proved
    }

    /// `pred` holds of every step into the constrained model that changes the state, and
    /// evaluates on it.
    fn of_steps(&self, pred: &NamedPred, tasks: &mut Vec<VcTask>) -> usize {
        let enc = self.enc;
        let state_def = enc.program.state.0 as usize;
        let fields = state_field_count(enc.program);
        let mut statically_proved = 0;
        for b in &enc.next_branches {
            // A branch that writes nothing only stutters.
            if written_fields(&b.next, state_def, fields) == Some(0) {
                statically_proved += 1;
                continue;
            }
            let branch = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{}{branch}", self.pre));
            let mut prefix = Source::from(format!("{}{branch}", self.pre_wd));
            for p in [&mut prefix_no_wd, &mut prefix] {
                declare(p, &pred.skolems, &pred.axioms);
                writeln!(p, "(assert (not (= s_cur s_next)))");
                p.push_str(self.step_in);
            }
            statically_proved += self.evaluates(pred, Some(b), (&prefix_no_wd, &prefix), tasks);
            let act_name = &enc.program.actions[b.action.index()].name;
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} satisfies {}", pred.name),
                action: Some(b.action),
                target: pred.name.clone(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: format!("{prefix_no_wd}(assert (not {}))\n", pred.smt),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        statically_proved
    }

    /// Queues that `pred` evaluates under `prefix`: its `choose` witnesses and its partial
    /// operations, the bounds of its arithmetic among them (VC 4).
    fn evaluates(
        &self,
        pred: &NamedPred,
        branch: Option<&crate::encode::Branch>,
        (prefix_no_wd, prefix): (&Source, &Source),
        tasks: &mut Vec<VcTask>,
    ) -> usize {
        let subject = match branch {
            Some(b) => format!("{} / ", self.enc.program.actions[b.action.index()].name),
            None => String::new(),
        };
        let no_wd = self.has_pre_wd.then_some(prefix_no_wd.as_str());
        let task =
            |label: String, goal: &str, simple: Option<&str>, uncertain_order: bool| VcTask {
                kind: ObligationKind::WellDefined,
                label,
                action: branch.map(|b| b.action),
                target: pred.name.clone(),
                fast_bodies: wd_fast_bodies(no_wd, prefix, goal, simple),
                relaxed: None,
                body: format!("{prefix}(assert (not {goal}))\n"),
                has_pre: true,
                has_post: branch.is_some(),
                step_args: branch.map(|b| b.args.clone()).unwrap_or_default(),
                uncertain_order,
            };
        if !pred.choose_defined.is_empty() {
            let goal = crate::encode::smt_and(&pred.choose_defined);
            let label = format!("{subject}{} satisfies choose witness", pred.name);
            tasks.push(task(label, &goal, None, false));
        }
        // One obligation for the predicate's partial operations under this prefix: a step's
        // predicate would otherwise owe each of them once for each branch of `next`.
        let owed: Vec<&EvalCheck> =
            pred.eval_checks.iter().filter(|ev| !(self.discharged)(ev)).collect();
        let statically_proved = pred.eval_checks.len() - owed.len();
        if !owed.is_empty() {
            let goal =
                crate::encode::smt_and(&owed.iter().map(|ev| ev.smt.clone()).collect::<Vec<_>>());
            let mut reasons: Vec<&str> = owed.iter().map(|ev| ev.reason.as_str()).collect();
            reasons.sort_unstable();
            reasons.dedup();
            let label =
                format!("{subject}{} evaluation well-defined: {}", pred.name, reasons.join(", "));
            let uncertain_order = owed.iter().any(|ev| ev.uncertain_order);
            tasks.push(task(label, &goal, None, uncertain_order));
        }
        statically_proved
    }
}

fn state_task(kind: ObligationKind, pred: &NamedPred, body: String) -> VcTask {
    VcTask {
        kind,
        label: format!("inductive implies {}", pred.name),
        action: None,
        target: pred.name.clone(),
        fast_bodies: Vec::new(),
        relaxed: None,
        body,
        has_pre: true,
        has_post: false,
        step_args: Vec::new(),
        uncertain_order: false,
    }
}
