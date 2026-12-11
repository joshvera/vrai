//! What the front end makes beyond what a spec says: expressions, functions and actions, all
//! at one span. Whether an action steps from `x` to `y` is `enabled` of an action made here,
//! which takes the action's step and requires that it reach `y`: `steps_to` asks it, and
//! refinement (RFD0005) asks it of the spec it refines.

use spock_ir::{self as ir, ActionId, BinOp, ExprKind as K, FnId, LocalId, Step, Ty, UnOp};

use super::Lowerer;

/// Makes expressions at one span.
#[derive(Clone, Copy)]
pub(super) struct Make {
    pub(super) bool_ty: Ty,
    pub(super) at: ir::Span,
}

impl Make {
    pub(super) fn expr(&self, kind: K, ty: Ty) -> ir::Expr {
        ir::Expr { kind, ty, span: self.at }
    }

    pub(super) fn bool(&self, kind: K) -> ir::Expr {
        self.expr(kind, self.bool_ty)
    }

    pub(super) fn binary(&self, op: BinOp, a: ir::Expr, b: ir::Expr) -> ir::Expr {
        self.bool(K::Binary(op, Box::new(a), Box::new(b)))
    }

    pub(super) fn truth(&self, value: bool) -> ir::Expr {
        self.bool(K::Bool(value))
    }

    pub(super) fn not(&self, a: ir::Expr) -> ir::Expr {
        match a.kind {
            K::Bool(value) => self.truth(!value),
            _ => self.bool(K::Unary(UnOp::Not, Box::new(a))),
        }
    }

    /// The conjunction of `parts`, without those that are `true`.
    pub(super) fn all(&self, parts: impl IntoIterator<Item = ir::Expr>) -> ir::Expr {
        self.fold(BinOp::And, true, parts)
    }

    /// The disjunction of `parts`, without those that are `false`.
    pub(super) fn any(&self, parts: impl IntoIterator<Item = ir::Expr>) -> ir::Expr {
        self.fold(BinOp::Or, false, parts)
    }

    pub(super) fn implies(&self, a: ir::Expr, b: ir::Expr) -> ir::Expr {
        self.any([self.not(a), b])
    }

    /// `parts` joined by `op`, whose unit is `unit`; the other constant decides it.
    fn fold(&self, op: BinOp, unit: bool, parts: impl IntoIterator<Item = ir::Expr>) -> ir::Expr {
        let mut joined: Option<ir::Expr> = None;
        for part in parts {
            match part.kind {
                K::Bool(value) if value == unit => {}
                K::Bool(_) => return part,
                _ => {
                    joined = Some(match joined {
                        Some(so_far) => self.binary(op, so_far, part),
                        None => part,
                    });
                }
            }
        }
        joined.unwrap_or_else(|| self.truth(unit))
    }

    pub(super) fn let_in(&self, local: LocalId, value: ir::Expr, body: ir::Expr) -> ir::Expr {
        let ty = body.ty;
        self.expr(K::Let { local, value: Box::new(value), body: Box::new(body) }, ty)
    }

    /// Takes the steps of `action(args)` to `local`, a state of type `ty`, that satisfy
    /// `cond`.
    fn bind_if(
        &self,
        local: LocalId,
        ty: Ty,
        action: ActionId,
        args: Vec<ir::Expr>,
        cond: ir::Expr,
    ) -> Step {
        Step::Bind {
            local,
            action,
            args,
            then: Box::new(Step::If {
                cond,
                then: Box::new(Step::Yield(self.expr(K::Local(local), ty))),
                otherwise: Box::new(Step::Stop),
            }),
        }
    }
}

/// The locals of a function or action being made.
pub(super) struct Frame {
    locals: Vec<ir::Local>,
    at: ir::Span,
}

impl Frame {
    pub(super) fn new(make: Make) -> Frame {
        Frame { locals: Vec::new(), at: make.at }
    }

    pub(super) fn add(&mut self, name: &str, ty: Ty) -> LocalId {
        self.locals.push(ir::Local { name: name.to_owned(), ty, span: self.at });
        LocalId(self.locals.len() as u32 - 1)
    }

    pub(super) fn get(&self, id: LocalId) -> ir::Expr {
        ir::Expr { kind: K::Local(id), ty: self.locals[id.index()].ty, span: self.at }
    }
}

/// An action whose steps, of type `state`, take its `params`.
#[derive(Clone)]
pub(super) struct Taken {
    pub(super) action: ActionId,
    pub(super) params: Vec<Ty>,
    pub(super) state: Ty,
}

/// The model's constraints, which a step into the constrained model satisfies: the state
/// constraints of its successor, and the step constraints.
#[derive(Default)]
pub(super) struct Within {
    pub(super) states: Vec<FnId>,
    pub(super) steps: Vec<FnId>,
}

impl Within {
    pub(super) fn is_empty(&self) -> bool {
        self.states.is_empty() && self.steps.is_empty()
    }
}

impl Lowerer<'_> {
    /// An action `(args.., target)` that takes `action(args..)`'s step when it reaches
    /// `target`: `enabled` of it says whether the action steps to `target`. With `changes`,
    /// the step must also change what a fairness says (`Some(None)`: the state). Without,
    /// each action gets one.
    pub(super) fn action_to(
        &mut self,
        make: Make,
        taken: &Taken,
        changes: Option<Option<FnId>>,
    ) -> ActionId {
        if changes.is_none()
            && let Some(id) = self.steps_to.get(&taken.action)
        {
            return *id;
        }
        let mut frame = Frame::new(make);
        let args: Vec<LocalId> = taken.params.iter().map(|ty| frame.add("arg", *ty)).collect();
        let (target, step) = (frame.add("target", taken.state), frame.add("step", taken.state));
        let mut cond = make.binary(BinOp::Eq, frame.get(step), frame.get(target));
        if let Some(changes) = changes {
            let changed = self.changed(make, &frame, args[0], step, changes);
            cond = make.binary(BinOp::And, cond, changed);
        }
        let call = args.iter().map(|a| frame.get(*a)).collect();
        let body = make.bind_if(step, taken.state, taken.action, call, cond);
        let name = format!("{} (to a state)", self.program.actions[taken.action.index()].name);
        let id = self.add_action(name, taken.params.len() as u32 + 1, frame, body);
        if changes.is_none() {
            self.steps_to.insert(taken.action, id);
        }
        id
    }

    /// An action `(self, args..)` that takes `action(self, args..)`'s steps that change what
    /// `changes` says, or else the state: `enabled` of it is TLA+'s `ENABLED <<A>>_vars`.
    pub(super) fn action_moves(
        &mut self,
        make: Make,
        taken: &Taken,
        changes: Option<FnId>,
    ) -> ActionId {
        self.action_moves_within(make, taken, changes, &Within::default())
    }

    /// [`Self::action_moves`], of the steps into the constrained model alone: `enabled` of it
    /// is enabledness in the constrained system (F0017 §3, `Pipeline.Fair.onC`).
    pub(super) fn action_moves_within(
        &mut self,
        make: Make,
        taken: &Taken,
        changes: Option<FnId>,
        within: &Within,
    ) -> ActionId {
        let mut frame = Frame::new(make);
        let args: Vec<LocalId> = taken.params.iter().map(|ty| frame.add("arg", *ty)).collect();
        let step = frame.add("step", taken.state);
        let mut cond = self.changed(make, &frame, args[0], step, changes);
        let (from, to) = (frame.get(args[0]), frame.get(step));
        let states = within.states.iter().map(|c| make.bool(K::Call(*c, vec![to.clone()])));
        let steps =
            within.steps.iter().map(|c| make.bool(K::Call(*c, vec![from.clone(), to.clone()])));
        for holds in states.chain(steps) {
            cond = make.binary(BinOp::And, cond, holds);
        }
        let call = args.iter().map(|a| frame.get(*a)).collect();
        let body = make.bind_if(step, taken.state, taken.action, call, cond);
        let what = if within.is_empty() { "a change" } else { "a change into the model" };
        let name = format!("{} ({what})", self.program.actions[taken.action.index()].name);
        self.add_action(name, taken.params.len() as u32, frame, body)
    }

    /// An action `(self, args..)` that takes every step of `action(self, args..)`: `enabled`
    /// of it, run in full, errs where the action errs.
    pub(super) fn action_any(&mut self, make: Make, taken: &Taken) -> ActionId {
        let mut frame = Frame::new(make);
        let args: Vec<LocalId> = taken.params.iter().map(|ty| frame.add("arg", *ty)).collect();
        let step = frame.add("step", taken.state);
        let call = args.iter().map(|a| frame.get(*a)).collect();
        let body = make.bind_if(step, taken.state, taken.action, call, make.bool(K::Bool(true)));
        let name = format!("{} (any step)", self.program.actions[taken.action.index()].name);
        self.add_action(name, taken.params.len() as u32, frame, body)
    }

    /// An action `(self, args..)` that takes the steps of `moves(self, args..)` that `next_to`,
    /// an [`Self::action_to`] of the model's `next`, does not take: `enabled` of it says that
    /// `moves` is no sub-action of `next` (F0017 §7, VC 5).
    pub(super) fn action_outside(
        &mut self,
        make: Make,
        moves: &Taken,
        next_to: ActionId,
    ) -> ActionId {
        let mut frame = Frame::new(make);
        let args: Vec<LocalId> = moves.params.iter().map(|ty| frame.add("arg", *ty)).collect();
        let step = frame.add("step", moves.state);
        let of_next = make.bool(K::Enabled(next_to, vec![frame.get(args[0]), frame.get(step)]));
        let cond = make.bool(K::Unary(UnOp::Not, Box::new(of_next)));
        let call = args.iter().map(|a| frame.get(*a)).collect();
        let body = make.bind_if(step, moves.state, moves.action, call, cond);
        let name = format!("{} (outside next)", self.program.actions[moves.action.index()].name);
        self.add_action(name, moves.params.len() as u32, frame, body)
    }

    /// Whether the step from `from` to `to` changes `changes(..)`, or else the state.
    fn changed(
        &self,
        make: Make,
        frame: &Frame,
        from: LocalId,
        to: LocalId,
        changes: Option<FnId>,
    ) -> ir::Expr {
        let (before, after) = (frame.get(from), frame.get(to));
        match changes {
            Some(view) => {
                let ret = self.program.fns[view.index()].ret;
                let before = make.expr(K::Call(view, vec![before]), ret);
                let after = make.expr(K::Call(view, vec![after]), ret);
                make.binary(BinOp::Ne, before, after)
            }
            None => make.binary(BinOp::Ne, before, after),
        }
    }

    /// Adds a predicate: a function to `Bool` of its first `params` locals.
    pub(super) fn add_fn(
        &mut self,
        make: Make,
        name: String,
        params: u32,
        frame: Frame,
        body: ir::Expr,
    ) -> FnId {
        let id = FnId(self.program.fns.len() as u32);
        self.program.fns.push(ir::Function {
            name,
            params,
            locals: frame.locals,
            ret: make.bool_ty,
            body,
            recursive: false,
            span: make.at,
        });
        id
    }

    fn add_action(&mut self, name: String, params: u32, frame: Frame, body: Step) -> ActionId {
        let id = ActionId(self.program.actions.len() as u32);
        let span = frame.at;
        self.program.actions.push(ir::Action {
            name,
            params,
            locals: frame.locals,
            body,
            span,
            op: None,
        });
        id
    }
}
