//! Dependencies for spec isolation, ghost reads and init-only trait constructors.
//! Build after dispatcher finalization, before constant IDs are reordered.

use std::collections::{HashMap, hash_map::Entry};

use spock_ir::{ActionId, ConstId, Expr, ExprKind, FnId, TypeId};

use crate::lower::Lowerer;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Dependency {
    Function(FnId),
    Constant(ConstId),
    Arm(TypeId, u32),
    Action(ActionId),
}

impl Dependency {
    pub(super) fn reference(expr: &Expr) -> Option<Self> {
        match expr.kind {
            ExprKind::Const(id) => Some(Self::Constant(id)),
            ExprKind::Call(id, _) => Some(Self::Function(id)),
            ExprKind::Ctor(ty, index, _) => Some(Self::Arm(ty, index)),
            _ => None,
        }
    }
}

/// Users of each definition. The value of a closure carries its dependencies
/// through its constructor. The shared apply function must not merge siblings.
#[derive(Default)]
pub(super) struct Dependencies {
    users: HashMap<Dependency, Vec<Dependency>>,
}

impl Lowerer<'_> {
    pub(super) fn visit_definitions(&self, mut visit: impl FnMut(Dependency, &Expr)) {
        for (idx, constant) in self.program.consts.iter().enumerate() {
            if let Some(value) = &constant.value {
                visit(Dependency::Constant(ConstId(idx as u32)), value);
            }
        }
        for (idx, function) in self.program.fns.iter().enumerate() {
            let id = FnId(idx as u32);
            if let Some(dispatcher) = self.dispatcher_results.get(&id) {
                dispatcher.visit_arms(&function.body, |ty, index, body| {
                    visit(Dependency::Arm(ty, index), body);
                });
            } else {
                visit(Dependency::Function(id), &function.body);
            }
        }
    }
}

impl Dependencies {
    pub(super) fn new(lowerer: &Lowerer<'_>) -> Self {
        let mut graph = Self::default();
        lowerer.visit_definitions(|owner, value| {
            value.visit(&mut |e| graph.record(owner, e));
        });
        for (idx, action) in lowerer.program.actions.iter().enumerate() {
            let owner = Dependency::Action(ActionId(idx as u32));
            // Follow the existing Step::Bind action graph. An enabledness
            // query inspects its arguments but does not take an action step.
            let mut bound = Vec::new();
            action.body.visit(&mut |e| graph.record(owner, e), &mut |id| bound.push(id));
            for id in bound {
                graph.users.entry(Dependency::Action(id)).or_default().push(owner);
            }
        }
        graph
    }

    fn record(&mut self, owner: Dependency, expr: &Expr) {
        if let Some(target) = Dependency::reference(expr) {
            self.users.entry(target).or_default().push(owner);
        }
    }

    /// Keep the original witness for diagnostics. Queue each node at most
    /// once, including in recursive functions and invalid constant cycles.
    pub(super) fn propagate<T: Copy>(
        &self,
        sources: impl IntoIterator<Item = (Dependency, T)>,
    ) -> HashMap<Dependency, T> {
        let mut found = HashMap::new();
        let mut queue = std::collections::VecDeque::new();
        for (node, witness) in sources {
            if let Entry::Vacant(slot) = found.entry(node) {
                slot.insert(witness);
                queue.push_back((node, witness));
            }
        }
        while let Some((node, witness)) = queue.pop_front() {
            if let Some(users) = self.users.get(&node) {
                for &user in users {
                    if let Entry::Vacant(slot) = found.entry(user) {
                        slot.insert(witness);
                        queue.push_back((user, witness));
                    }
                }
            }
        }
        found
    }
}
