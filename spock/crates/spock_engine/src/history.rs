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
    Action, ActionId, Builtin, CarrierPath, CoverGoal, Domain, Expr, ExprKind, Field, Local,
    LocalId, Program, Step, Ty, Type, TypeDefKind,
};

/// How to choose up to K roots for the next history search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeedSelection {
    /// Keep the first K distinct hits in breadth-first order (the default).
    First(NonZeroUsize),
    /// Prefer one hit per distinct segment depth, filling spare slots in BFS order.
    ByDepth(NonZeroUsize),
}

impl From<NonZeroUsize> for SeedSelection {
    fn from(limit: NonZeroUsize) -> Self {
        Self::First(limit)
    }
}

pub(crate) struct Seeds<'a> {
    pub probe: Option<ActionId>,
    pub limit: usize,
    pub by_depth: bool,
    pub roots: Option<&'a [State]>,
}

/// Plan once per stage. Keep the raw-slot fast path for fields whose entire
/// type is visible. A boxed value can hide ghosts just as a flat struct can.
pub(crate) struct Projection {
    fields: Vec<(usize, bool)>,
}

impl Projection {
    pub fn new(p: &Program) -> Self {
        fn nested(p: &Program, ty: Ty, seen: &mut rustc_hash::FxHashSet<Ty>) -> bool {
            if !seen.insert(ty) {
                return false;
            }
            match p.ty(ty) {
                Type::Def(id) => {
                    let mut hidden = |f: &Field| f.is_ghost() || nested(p, f.ty, seen);
                    match &p.def(*id).kind {
                        TypeDefKind::Struct(fs) => fs.iter().any(&mut hidden),
                        TypeDefKind::Variant(cs) => cs.iter().flat_map(|c| &c.fields).any(hidden),
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                    }
                }
                Type::Seq(t) | Type::Set(t) => nested(p, *t, seen),
                Type::Map(k, v) => nested(p, *k, seen) || nested(p, *v, seen),
                Type::Tuple(ts) => ts.iter().any(|&t| nested(p, t, seen)),
                _ => false,
            }
        }
        let fields = p
            .state_fields()
            .iter()
            .enumerate()
            .filter(|(_, f)| !f.is_ghost())
            .map(|(i, f)| (i, nested(p, f.ty, &mut Default::default())))
            .collect();
        Self { fields }
    }

    pub fn key(
        &self,
        p: &Program,
        layout: &Layout,
        heap: &mut Heap,
        state: &[Word],
    ) -> Result<Vec<Word>, String> {
        let mut key = Vec::new();
        for &(i, nested) in &self.fields {
            if nested {
                let value = crate::report::decode_field(p, layout, heap.store, state, &[], i);
                key.push(crate::trace::encode(heap, &erase(p, value))?);
            } else {
                key.extend_from_slice(layout.slots(i, state));
            }
        }
        Ok(key)
    }
}

// Only projection keys use these values. Never replay an erased state.
// Re-encoding canonicalizes sets after erasure. Treat a map as its set of
// pairs because two formerly distinct keys can have the same projection.
fn erase(p: &Program, value: Value) -> Value {
    let visible = |fields: &[Field], parts: Vec<Value>| {
        fields.iter().zip(parts).filter(|(f, _)| !f.is_ghost()).map(|(_, v)| erase(p, v)).collect()
    };
    let all = |vs: Vec<Value>| vs.into_iter().map(|v| erase(p, v)).collect();
    match value {
        Value::Struct(id, parts) => {
            let TypeDefKind::Struct(fields) = &p.def(id).kind else {
                return Value::Struct(id, parts);
            };
            Value::Tuple(visible(fields, parts))
        }
        Value::Ctor(id, tag, parts) => {
            let TypeDefKind::Variant(cs) = &p.def(id).kind else {
                return Value::Ctor(id, tag, parts);
            };
            Value::Ctor(id, tag, visible(&cs[tag as usize].fields, parts))
        }
        Value::Tuple(vs) => Value::Tuple(all(vs)),
        Value::Set(vs) => Value::Set(all(vs)),
        Value::Seq(vs) => Value::Seq(all(vs)),
        Value::Map(pairs) => Value::Set(
            pairs.into_iter().map(|(k, v)| Value::Tuple(vec![erase(p, k), erase(p, v)])).collect(),
        ),
        scalar => scalar,
    }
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
    selection: SeedSelection,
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
    let (limit, by_depth) = match selection {
        SeedSelection::First(k) => (k, false),
        SeedSelection::ByDepth(k) => (k, true),
    };
    for i in 0..stages.len() {
        // The last stage produces no seeds. Keep its first K witnesses.
        let selecting_roots = i + 1 < stages.len();
        let (earlier, rest) = stages.split_at_mut(i);
        let stage = &mut rest[0];
        let previous = earlier.last().map_or(&[][..], |s| s.witnesses.as_slice());
        stage.seeds = previous.iter().filter_map(|w| w.trace.last().cloned()).collect();
        let probe = augment(&mut p, &stage.goal);
        let seeds = Seeds {
            roots: (i > 0).then_some(&stage.seeds),
            probe: Some(probe),
            limit: limit.get(),
            by_depth: selecting_roots && by_depth,
        };
        let (mut report, found) = crate::search::cover_from(&p, options, &seeds);
        p.actions.truncate(program.actions.len());
        covered.history_searches += 1;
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
                &Seeds { roots: Some(&roots), probe: None, limit: 1, by_depth: false },
            );
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!(report.distinct, 2);
        }
    }
}
