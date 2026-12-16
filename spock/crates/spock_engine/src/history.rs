//! Experimental F0027 history cover. Only states reached by the preceding
//! search can become roots. Never carry a store-relative Word across searches.

use std::num::NonZeroUsize;

use crate::{
    Coverage, ErrorKind, Options, Outcome, State, Status, Value,
    cover::{Covered, Family, Unsupported},
    layout::Layout,
    rt::{Error, Heap},
    word::Word,
};

use spock_ir::{
    Action, ActionId, Builtin, CarrierPath, CoverGoal, Domain, Expr, ExprKind, Local, LocalId,
    Program, Step, Type,
};

pub(crate) struct Seeds<'a> {
    pub probe: Option<ActionId>,
    pub limit: usize,
    pub roots: Option<&'a [State]>,
}

/// Inverse of report::decode_fields, including nested flattened structs and
/// finite-domain maps. Every stage compiles against a fresh value store.
pub(crate) fn encode(layout: &Layout, heap: &mut Heap, state: &State) -> Result<Vec<Word>, Error> {
    fn place(
        layout: &Layout,
        heap: &mut Heap,
        slots: &mut [Word],
        i: usize,
        value: &Value,
    ) -> Result<(), Error> {
        let at = layout.fields[i];
        if let Some((first, n)) = at.parts {
            let Value::Struct(_, parts) = value else {
                return Err(Error::new("expected a struct in a history seed"));
            };
            if parts.len() != n as usize {
                return Err(Error::new("wrong struct width in a history seed"));
            }
            for (j, part) in parts.iter().enumerate() {
                place(layout, heap, slots, first as usize + j, part)?;
            }
        } else {
            let word = crate::trace::encode(heap, value).map_err(Error::new)?;
            let start = at.slot as usize;
            if let Some(keys) = at.keys {
                if !layout.domains[keys as usize].spread(
                    heap.store,
                    word,
                    &mut slots[start..start + at.width as usize],
                ) {
                    return Err(Error::new("map key outside its domain in a history seed"));
                }
            } else {
                slots[start] = word;
            }
        }
        Ok(())
    }
    let mut slots = vec![Word::ABSENT; layout.slots];
    for (i, value) in state.fields.iter().enumerate() {
        place(layout, heap, &mut slots, i, value)?;
    }
    Ok(slots)
}

/// Compile an observation separately from next. It can neither enable a
/// deadlocked workload nor interfere with its real step constraints.
fn augment(p: &mut Program, goal: &CoverGoal) -> ActionId {
    let span = goal.span;
    let state = p.intern(Type::Def(p.state));
    let this = Expr { kind: ExprKind::Local(LocalId(0)), ty: state, span };
    let mut locals = vec![Local { name: "self".into(), ty: state, span }];
    let (CarrierPath::Field(i) | CarrierPath::Keyed(i)) = goal.carrier;
    let ty = p.state_fields()[i as usize].ty;
    let field = Expr { kind: ExprKind::Field(Box::new(this.clone()), i), ty, span };
    let mut domain = None;
    let receiver = if let Type::Map(key, value) = *p.ty(ty) {
        locals.push(Local { name: "key".into(), ty: key, span });
        domain = Some(Domain::Set(Expr {
            kind: ExprKind::Builtin(Builtin::Keys, vec![field.clone()]),
            ty: p.intern(Type::Set(key)),
            span,
        }));
        let k = Expr { kind: ExprKind::Local(LocalId(1)), ty: key, span };
        Expr { kind: ExprKind::Index(Box::new(field), Box::new(k)), ty: value, span }
    } else {
        field
    };
    let boolean = p.intern(Type::Bool);
    let read = Expr { kind: ExprKind::Call(goal.pred, vec![receiver]), ty: boolean, span };
    let cond = Expr { kind: ExprKind::Builtin(Builtin::Defined, vec![read]), ty: boolean, span };
    let probe = ActionId(p.actions.len() as u32);
    p.actions.push(Action {
        name: format!("{}@history", goal.name),
        params: locals.len() as u32,
        locals: locals.clone(),
        body: Step::If {
            cond,
            then: Box::new(Step::Yield(this.clone())),
            otherwise: Box::new(Step::Stop),
        },
        span,
        op: None,
    });
    let Some(domain) = domain else { return probe };
    // The tail call exposes the winning key as the stutter's argument.
    let entry = ActionId(p.actions.len() as u32);
    let key = Expr { kind: ExprKind::Local(LocalId(1)), ty: locals[1].ty, span };
    locals.push(Local { name: "observed".into(), ty: state, span });
    let result = Expr { kind: ExprKind::Local(LocalId(2)), ty: state, span };
    p.actions.push(Action {
        name: format!("{}@keys", goal.name),
        params: 1,
        locals,
        body: Step::OneOf {
            local: LocalId(1),
            domain,
            then: Box::new(Step::Bind {
                local: LocalId(2),
                action: probe,
                args: vec![this, key],
                then: Box::new(Step::Yield(result)),
            }),
        },
        span,
        op: None,
    });
    entry
}

/// Replay-only goal entry. The case checker interleaves these observations
/// with real inputs. The engine retains one possible frontier throughout,
/// so different branches cannot satisfy different stages of the same case.
pub struct ReplayProbes {
    program: Program,
    entry: ActionId,
    pub actions: Vec<ActionId>,
}

impl ReplayProbes {
    pub fn new(program: &Program) -> Self {
        let mut p = program.clone();
        let state = p.intern(Type::Def(p.state));
        let span = p.actions[p.model.next.index()].span;
        let mut actions = Vec::new();
        let mut branches = Vec::new();
        for goal in &program.model.covers {
            // augment appends the yielding action first, then a key iterator
            // if needed. The yielding action carries the actual key.
            actions.push(ActionId(p.actions.len() as u32));
            let probe = augment(&mut p, goal);
            branches.push(Step::Bind {
                local: LocalId(1),
                action: probe,
                args: vec![Expr { kind: ExprKind::Local(LocalId(0)), ty: state, span }],
                then: Box::new(Step::Yield(Expr {
                    kind: ExprKind::Local(LocalId(1)),
                    ty: state,
                    span,
                })),
            });
        }
        let entry = ActionId(p.actions.len() as u32);
        p.actions.push(Action {
            name: "@history_replay".into(),
            params: 1,
            locals: vec![
                Local { name: "self".into(), ty: state, span },
                Local { name: "observed".into(), ty: state, span },
            ],
            body: Step::Any(branches),
            span,
            op: None,
        });
        Self { program: p, entry, actions }
    }

    /// Positions are zero-based offsets in the expanded replay, including
    /// the observation steps. Only real inputs are subject to step constraints.
    pub fn replay(
        &self,
        options: &Options,
        replay: &crate::walk::Replay<'_>,
        positions: &[usize],
    ) -> crate::Report {
        crate::search::history_replay(&self.program, options, replay, self.entry, positions)
    }
}

/// One hit per stage in this particular prefix. Depth counts real steps
/// since the previous hit (zero when the seed already satisfies the goal).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hit {
    pub depth: usize,
    pub key: Option<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoryWitness {
    pub trace: Vec<State>,
    pub hits: Vec<Hit>,
}

/// Stage numbers start at one. Only stage one can prove a global miss.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoryGoal {
    pub goal: CoverGoal,
    pub stage: usize,
    pub status: Status,
    pub shortest: bool,
    pub seeds: Vec<State>,
    pub distinct: u64,
    pub projected_distinct: u64,
    pub depth: usize,
    pub witnesses: Vec<HistoryWitness>,
}

pub(crate) fn plan(program: &Program) -> Vec<HistoryGoal> {
    program
        .model
        .covers
        .iter()
        .enumerate()
        .map(|(i, goal)| HistoryGoal {
            goal: goal.clone(),
            stage: i + 1,
            status: Status::BudgetExhausted { depth: 0 },
            shortest: false,
            seeds: vec![],
            distinct: 0,
            projected_distinct: 0,
            depth: 0,
            witnesses: vec![],
        })
        .collect()
}

fn finish(
    stage: &mut HistoryGoal,
    previous: &[HistoryWitness],
    coverage: Coverage,
) -> Result<(), String> {
    stage.depth = coverage.depth.saturating_sub(1);
    stage.projected_distinct =
        coverage.projected_distinct.ok_or("missing history projection count")?;
    for (_, mut segment) in coverage.witnesses {
        let observation = segment.pop().ok_or("missing history observation")?;
        let root = segment.first().ok_or("history segment lacks a root")?;
        let hit = Hit { depth: segment.len() - 1, key: observation.args.into_iter().next() };
        let mut witness = if stage.stage == 1 {
            HistoryWitness { trace: segment, hits: vec![] }
        } else {
            let mut prefix = previous
                .iter()
                .find(|w| w.trace.last().is_some_and(|s| s.fields == root.fields))
                .ok_or("history segment has no matching seed")?
                .clone();
            prefix.trace.extend(segment.into_iter().skip(1));
            prefix
        };
        witness.hits.push(hit);
        stage.witnesses.push(witness);
    }
    stage.shortest = stage.stage == 1 && !stage.witnesses.is_empty();
    stage.status = Status::of(
        !stage.witnesses.is_empty(),
        stage.stage == 1 && coverage.complete,
        coverage.constrained,
        stage.depth,
    );
    Ok(())
}

/// Run one isolated search per stage. Options::max_distinct applies afresh
/// to each search. Only the first stage starts at the model's init.
pub(crate) fn ladder(
    program: &Program,
    options: &Options,
    limit: NonZeroUsize,
    covered: &mut Covered,
) {
    if !program.model.symmetry.is_empty() {
        covered.unsupported.push((Family::History, Unsupported::Symmetry));
        return;
    }
    let stages = covered.history.insert(plan(program));
    if stages.is_empty() {
        return;
    }
    let mut p = program.clone();
    // The model check owns safety and liveness. A view can conflate
    // different monitor states, so use full-state equality even with a view.
    let m = &mut p.model;
    m.view = None;
    m.deadlock = false;
    m.invariants.clear();
    m.inductive.clear();
    m.step_properties.clear();
    m.properties.clear();
    m.fairness.clear();
    m.refinements.clear();
    for i in 0..stages.len() {
        let (earlier, rest) = stages.split_at_mut(i);
        let stage = &mut rest[0];
        let previous = earlier.last().map_or(&[][..], |s| s.witnesses.as_slice());
        stage.seeds = previous.iter().filter_map(|w| w.trace.last().cloned()).collect();
        let probe = augment(&mut p, &stage.goal);
        let seeds = Seeds {
            roots: (i > 0).then_some(&stage.seeds),
            probe: Some(probe),
            limit: limit.get(),
        };
        let (mut report, found) = crate::search::cover_from(&p, options, &seeds);
        p.actions.truncate(program.actions.len());
        covered.searches += 1;
        stage.distinct = report.distinct;
        let Some(found) = found else {
            covered.failure = Some(report);
            break;
        };
        if let Err(message) = finish(stage, previous, found) {
            report.outcome =
                Outcome::Error { message, span: None, trace: vec![], kind: ErrorKind::Internal };
            covered.failure = Some(report);
            break;
        }
        if stage.witnesses.is_empty() {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Options, Outcome};

    #[test]
    fn seeded_cover_rechecks_constraints_and_deduplicates_roots() {
        let p = spock_types::load(
            "seed.spock",
            "
            struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action step(self) -> State { State { n: self.n + 1 } }
                fn small(self) -> Bool { self.n <= 5 }
                fn allowed(self, after: State) -> Bool { after.n <= 4 }
            }
            model m { init = State::init; next = State::step; constraints = [State::small];
                      step_constraints = [State::allowed]; deadlock = false; }
        ",
            Some("m"),
        )
        .unwrap();
        let roots =
            [8, 3, 3].map(|n| State { fields: vec![Value::Int(n)], action: None, args: vec![] });
        for workers in [1, 4] {
            let options = Options { workers, progress: false, ..Options::exact() };
            let (report, _) = crate::search::cover_from(
                &p,
                &options,
                &Seeds { roots: Some(&roots), probe: None, limit: 1 },
            );
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!(report.distinct, 2);
        }
    }
}
