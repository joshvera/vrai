//! F0014's commit rule on the IR: after an interface operation, the action must finish.
//!
//! The front end refuses a step after an operation that may fail (`require`, a refutable
//! `let`, a choice from a set that may be empty, an empty `any`, or a bind of an action that
//! can do any of these). It accepts a choice over a type, such as `any k: K`, because whether
//! `K` has values depends on the model: a range whose bounds are constants, or the atoms the
//! model gives an abstract type. The explicit-state engine counts the states an operation's
//! continuation yields and reports a zero at run time. A backend that does not search the
//! reachable states, such as `spock prove`, instead needs the obligations this module lists:
//! [`commit_hazards`] finds every step after an operation that may yield no state, and
//! [`Program::inhabited`] says when a type has a value.

use std::collections::HashSet;

use crate::{
    ActionId, ConstId, Domain, Expr, ExprKind, Program, SelfMode, Step, TraitMeta, Ty, Type,
    TypeDefKind, TypeId,
};

/// A step after an operation that may yield no state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitHazard {
    /// The action whose body holds the step.
    pub action: ActionId,
    /// The bind that committed: an interface operation, or an action that does one.
    pub after: ActionId,
    pub kind: HazardKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HazardKind {
    /// A choice over every value of a type (`any k: K`, `one_of`, `random`): it yields no
    /// state exactly when the type is empty.
    TypeChoice(Ty),
    /// A step that may fail whatever the types are: `Stop`, an empty `any`, or a choice from a
    /// set that may be empty. The front end refuses each; a program that has one is not from
    /// it.
    MayFail,
}

/// Every step after an operation that may yield no state, in action order. A step in an
/// action that is bound after an operation counts once, attributed to the first such bind.
pub fn commit_hazards(program: &Program) -> Vec<CommitHazard> {
    let does_op: Vec<bool> =
        (0..program.actions.len()).map(|i| program.does_op(ActionId(i as u32))).collect();
    let mut walk = Walk { p: program, does_op, out: Vec::new(), after_seen: HashSet::new() };
    for (i, a) in program.actions.iter().enumerate() {
        walk.step(ActionId(i as u32), &a.body, None);
    }
    walk.out
}

struct Walk<'p> {
    p: &'p Program,
    does_op: Vec<bool>,
    out: Vec<CommitHazard>,
    /// The actions already walked as bound after an operation.
    after_seen: HashSet<ActionId>,
}

impl Walk<'_> {
    fn hazard(&mut self, action: ActionId, after: Option<ActionId>, kind: HazardKind) {
        if let Some(after) = after {
            self.out.push(CommitHazard { action, after, kind });
        }
    }

    fn domain(&mut self, action: ActionId, after: Option<ActionId>, domain: &Domain) {
        let kind = match domain {
            Domain::Type(ty) => HazardKind::TypeChoice(*ty),
            Domain::Set(set) if nonempty_literal(set) => return,
            Domain::Set(_) | Domain::Seq(_) => HazardKind::MayFail,
        };
        self.hazard(action, after, kind);
    }

    fn step(&mut self, action: ActionId, step: &Step, after: Option<ActionId>) {
        match step {
            Step::Yield(_) => {}
            Step::Stop => self.hazard(action, after, HazardKind::MayFail),
            Step::Let { then, .. } => self.step(action, then, after),
            Step::OneOf { domain, then, .. } => {
                self.domain(action, after, domain);
                self.step(action, then, after);
            }
            Step::Random { domain, .. } => self.domain(action, after, domain),
            Step::Any(branches) => {
                if branches.is_empty() {
                    self.hazard(action, after, HazardKind::MayFail);
                }
                for b in branches {
                    self.step(action, b, after);
                }
            }
            Step::If { then, otherwise, .. } => {
                self.step(action, then, after);
                self.step(action, otherwise, after);
            }
            Step::Match { arms, .. } => {
                for (_, arm) in arms {
                    self.step(action, arm, after);
                }
            }
            Step::Bind { action: callee, then, .. } => {
                // A bind after an operation must finish too: walk the callee as committed.
                if after.is_some() && self.after_seen.insert(*callee) {
                    let body = &self.p.actions[callee.index()].body;
                    self.step(*callee, body, after);
                }
                let commits =
                    self.p.actions[callee.index()].op.as_ref().is_some_and(|op| !op.constructs())
                        || self.does_op[callee.index()];
                self.step(action, then, after.or(commits.then_some(*callee)));
            }
        }
    }
}

/// Whether `e` is a set written out with at least one element: a choice from it can't fail.
fn nonempty_literal(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Set(xs) if !xs.is_empty())
}

/// When a type has a value, as a condition on the model's constants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inhabited {
    Always,
    Never,
    /// The range `lo..=hi` is not empty: `lo <= hi`.
    Range {
        lo: ConstId,
        hi: ConstId,
    },
    All(Vec<Inhabited>),
    Any(Vec<Inhabited>),
}

impl Inhabited {
    fn all(items: impl IntoIterator<Item = Inhabited>) -> Inhabited {
        let mut kept = Vec::new();
        for i in items {
            match i {
                Inhabited::Always => {}
                Inhabited::Never => return Inhabited::Never,
                other => kept.push(other),
            }
        }
        match kept.len() {
            0 => Inhabited::Always,
            1 => kept.pop().unwrap_or(Inhabited::Always),
            _ => Inhabited::All(kept),
        }
    }

    fn any(items: impl IntoIterator<Item = Inhabited>) -> Inhabited {
        let mut kept = Vec::new();
        for i in items {
            match i {
                Inhabited::Never => {}
                Inhabited::Always => return Inhabited::Always,
                other => kept.push(other),
            }
        }
        match kept.len() {
            0 => Inhabited::Never,
            1 => kept.pop().unwrap_or(Inhabited::Never),
            _ => Inhabited::Any(kept),
        }
    }
}

impl Program {
    /// When `ty` has a value. Sets, maps and sequences always do (the empty one); an unbound
    /// abstract type always does, as `spock prove` reads it as an SMT sort, which is nonempty
    /// (RFD0009); the atoms a model gives a type may be none. A type that needs itself to have
    /// a value does not, unless another of its constructors gives one.
    pub fn inhabited(&self, ty: Ty) -> Inhabited {
        self.inhabited_in(ty, &mut Vec::new())
    }

    fn inhabited_in(&self, ty: Ty, open: &mut Vec<TypeId>) -> Inhabited {
        match self.ty(ty) {
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => Inhabited::Always,
            Type::Set(_) | Type::Map(..) | Type::Seq(_) => Inhabited::Always,
            Type::Range { lo, hi } => Inhabited::Range { lo: *lo, hi: *hi },
            Type::Tuple(items) => Inhabited::all(
                items.iter().map(|t| self.inhabited_in(*t, open)).collect::<Vec<_>>(),
            ),
            Type::Def(id) => {
                if open.contains(id) {
                    return Inhabited::Never;
                }
                open.push(*id);
                let r = match &self.def(*id).kind {
                    TypeDefKind::Abstract => Inhabited::Always,
                    TypeDefKind::Atoms(atoms) if atoms.is_empty() => Inhabited::Never,
                    TypeDefKind::Atoms(_) => Inhabited::Always,
                    TypeDefKind::Struct(fields) => Inhabited::all(
                        fields.iter().map(|f| self.inhabited_in(f.ty, open)).collect::<Vec<_>>(),
                    ),
                    TypeDefKind::Variant(ctors) => Inhabited::any(
                        ctors
                            .iter()
                            .map(|c| {
                                Inhabited::all(
                                    c.fields
                                        .iter()
                                        .map(|f| self.inhabited_in(f.ty, open))
                                        .collect::<Vec<_>>(),
                                )
                            })
                            .collect::<Vec<_>>(),
                    ),
                };
                open.pop();
                r
            }
        }
    }

    /// This program with every action's operation mark taken off: each operation becomes an
    /// ordinary action, as it is in the model's meaning once the commit rule holds. A backend
    /// that has discharged [`commit_hazards`] may use it to reach the reductions that leave
    /// operations alone (`sroa`, `coi`). The front end's opacity and linearity checks
    /// (F0014 §1) make each state field that holds a handler a linear opaque field, as an
    /// `any Trait` field is, so the result records them as such ([`Program::opaque_fields`]).
    pub fn without_ops(&self) -> Program {
        let mut p = self.clone();
        let carriers = self.op_carriers();
        for a in &mut p.actions {
            a.op = None;
        }
        if p.opaque_fields.is_empty() && !carriers.is_empty() {
            for (field, meta) in carriers {
                let idx = match p.traits.iter().position(|t| t.impl_type == meta.impl_type) {
                    Some(i) => i,
                    None => {
                        p.traits.push(meta);
                        p.traits.len() - 1
                    }
                };
                p.opaque_fields.push((field, idx as u32));
            }
            p.total_actions = p.compute_total_actions();
        }
        p
    }

    /// Each state field whose type is the handler an operation runs on, with that handler's
    /// operations, in field order.
    fn op_carriers(&self) -> Vec<(u32, TraitMeta)> {
        let mut out = Vec::new();
        for (i, f) in self.state_fields().iter().enumerate() {
            let Type::Def(handler) = *self.ty(f.ty) else { continue };
            let mut name = None;
            let mut actions = Vec::new();
            for (a, action) in self.actions.iter().enumerate() {
                let Some(op) = &action.op else { continue };
                let receiver = action.locals.first().filter(|_| !op.constructs()).map(|l| l.ty);
                if receiver == Some(f.ty) {
                    name.get_or_insert_with(|| op.interface.clone());
                    actions.push((ActionId(a as u32), SelfMode::Move));
                }
            }
            if let Some(name) = name {
                let meta = TraitMeta {
                    name,
                    impl_type: handler,
                    actions,
                    fns: Vec::new(),
                    spec_fns: Vec::new(),
                };
                out.push((i as u32, meta));
            }
        }
        out
    }
}
