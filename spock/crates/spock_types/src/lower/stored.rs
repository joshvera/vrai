//! Recover the dispatcher arms reachable through stored values. A field
//! projection alone is not an invocation, and two fields can share a signature.
//! Track sets of construction sites, with separate slots for their children.
//! The finite sites (including recursive calls) only gain possible values.

use std::collections::{HashMap, HashSet};

use spock_ir::{Builtin, Domain, Expr, ExprKind as K, LocalId, PathStep, Pattern, Span, Step, Ty};

use crate::lower::{Lowerer, dependencies::Dependency as Def};

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Frame(Def, usize);

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Site {
    owner: Frame,
    span: Span,
    ty: Ty,
    tag: Option<Def>,
}

type Values = HashSet<Site>;

#[derive(Default)]
struct Flow {
    // Struct, tuple and payload indices stay distinct. Collections
    // join possible elements in slot 0 and map keys in slot 1.
    fields: HashMap<Site, HashMap<u32, Values>>,
    locals: HashMap<(Frame, LocalId), Values>,
    results: HashMap<Frame, Values>,
    active: HashMap<Def, HashSet<usize>>,
    calls: HashMap<(Frame, Def, Span), Frame>,
    parents: HashMap<Frame, Frame>,
    changed: bool,
}

impl Lowerer<'_> {
    pub(super) fn stored_calls(&self) -> HashSet<Def> {
        let model = &self.program.model;
        let init = Frame(Def::Action(model.init), 0);
        let next = Frame(Def::Action(model.next), 0);
        let mut flow = Flow::default();
        flow.run(self, init, Values::new());
        // Retain the stored objects, but calls made during initialization
        // must not contribute arguments or invocation edges to next.
        let initial = flow.results.remove(&init).unwrap_or_default();
        // Keep the frame IDs allocated to captured values so a later
        // invocation of the same factory cannot reuse an init site.
        let mut steps = Flow { fields: flow.fields, parents: flow.parents, ..Flow::default() };
        steps.run(self, next, initial);
        steps.active.into_keys().collect()
    }
}

impl Flow {
    fn run(&mut self, lower: &Lowerer<'_>, root: Frame, initial: Values) {
        self.active.entry(root.0).or_default().insert(root.1);
        self.bind(root, LocalId(0), initial);
        loop {
            self.changed = false;
            let active = self.active.clone();
            lower.visit_definitions(|def, body| {
                for &id in active.get(&def).into_iter().flatten() {
                    let owner = Frame(def, id);
                    let result = self.expr(lower, owner, body);
                    self.changed |= merge(self.results.entry(owner).or_default(), result);
                }
            });
            for (idx, action_def) in lower.program.actions.iter().enumerate() {
                let def = Def::Action(spock_ir::ActionId(idx as u32));
                for &id in active.get(&def).into_iter().flatten() {
                    let owner = Frame(def, id);
                    self.action(
                        lower,
                        owner,
                        action_def,
                        owner == root && def == Def::Action(lower.program.model.next),
                    );
                }
            }
            if !self.changed {
                break;
            }
        }
    }

    fn action(
        &mut self,
        lower: &Lowerer<'_>,
        owner: Frame,
        action_def: &spock_ir::Action,
        successor: bool,
    ) {
        for step in action_def.body.nodes() {
            match step {
                Step::Yield(value) | Step::Random { outcome: value, .. } => {
                    if let Step::Random { local, domain, .. } = step {
                        self.domain(lower, owner, *local, domain);
                    }
                    let result = self.expr(lower, owner, value);
                    if successor {
                        self.bind(owner, LocalId(0), result.clone());
                    }
                    self.changed |= merge(self.results.entry(owner).or_default(), result);
                }
                Step::Let { local, value, .. } => {
                    let values = self.expr(lower, owner, value);
                    self.bind(owner, *local, values);
                }
                Step::Bind { local, action, args, .. } => {
                    let values = self.args(lower, owner, args);
                    let callee = self.frame(
                        owner,
                        Def::Action(*action),
                        action_def.locals[local.index()].span,
                    );
                    let result = self.call(callee, &values);
                    self.bind(owner, *local, result);
                }
                Step::Match { scrutinee, arms } => {
                    let values = self.expr(lower, owner, scrutinee);
                    for (pat, _) in arms {
                        self.pattern(owner, pat, &values);
                    }
                }
                Step::OneOf { local, domain, .. } => self.domain(lower, owner, *local, domain),
                Step::If { cond, .. } => {
                    self.expr(lower, owner, cond);
                }
                Step::Any(_) | Step::Stop => {}
            }
        }
    }

    fn bind(&mut self, owner: Frame, local: LocalId, values: Values) {
        self.changed |= merge(self.locals.entry((owner, local)).or_default(), values);
    }

    /// Distinguish calls made at the same source location by different
    /// callers. A recursive edge feeds the active ancestor's fixed point
    /// instead of allocating an unbounded chain of invocation contexts.
    fn frame(&mut self, caller: Frame, target: Def, span: Span) -> Frame {
        let key = (caller, target, span);
        if let Some(&frame) = self.calls.get(&key) {
            return frame;
        }
        let mut ancestor = caller;
        loop {
            if ancestor.0 == target {
                self.calls.insert(key, ancestor);
                return ancestor;
            }
            let Some(&parent) = self.parents.get(&ancestor) else { break };
            ancestor = parent;
        }
        let frame = Frame(target, self.parents.len() + 1);
        self.parents.insert(frame, caller);
        self.calls.insert(key, frame);
        frame
    }

    fn call(&mut self, callee: Frame, args: &[Values]) -> Values {
        self.changed |= self.active.entry(callee.0).or_default().insert(callee.1);
        for (i, values) in args.iter().enumerate() {
            self.bind(callee, LocalId(i as u32), values.clone());
        }
        self.results.get(&callee).cloned().unwrap_or_default()
    }

    fn children(&self, sites: &Values) -> HashMap<u32, Values> {
        let mut fields = HashMap::<u32, Values>::new();
        for site in sites {
            if let Some(children) = self.fields.get(site) {
                for (&idx, values) in children {
                    fields.entry(idx).or_default().extend(values);
                }
            }
        }
        fields
    }

    fn field(&self, sites: &Values, index: u32) -> Values {
        sites.iter().filter_map(|s| self.fields.get(s)?.get(&index)).flatten().copied().collect()
    }

    fn store(&mut self, site: Site, index: u32, values: Values) {
        let slot = self.fields.entry(site).or_default().entry(index).or_default();
        self.changed |= merge(slot, values);
    }

    fn pattern(&mut self, owner: Frame, pat: &Pattern, values: &Values) {
        crate::grow_stack(|| match pat {
            Pattern::Bind(local) => self.bind(owner, *local, values.clone()),
            Pattern::Or(alts) => {
                for alt in alts {
                    self.pattern(owner, alt, values);
                }
            }
            Pattern::Ctor(tid, idx, parts) => {
                let matching = values
                    .iter()
                    .filter(|v| v.tag == Some(Def::Arm(*tid, *idx)))
                    .copied()
                    .collect();
                for (i, part) in parts.iter().enumerate() {
                    self.pattern(owner, part, &self.field(&matching, i as u32));
                }
            }
            Pattern::Tuple(parts) | Pattern::Struct(_, parts) => {
                for (i, part) in parts.iter().enumerate() {
                    self.pattern(owner, part, &self.field(values, i as u32));
                }
            }
            _ => {}
        })
    }

    fn domain(&mut self, lower: &Lowerer<'_>, owner: Frame, local: LocalId, domain: &Domain) {
        if let Some(e) = domain.expr() {
            let sites = self.expr(lower, owner, e);
            self.bind(owner, local, self.field(&sites, 0));
        }
    }

    fn args(&mut self, lower: &Lowerer<'_>, owner: Frame, args: &[Expr]) -> Vec<Values> {
        args.iter().map(|arg| self.expr(lower, owner, arg)).collect()
    }

    fn expr(&mut self, lower: &Lowerer<'_>, owner: Frame, e: &Expr) -> Values {
        crate::grow_stack(|| self.value(lower, owner, e))
    }

    fn value(&mut self, lower: &Lowerer<'_>, owner: Frame, e: &Expr) -> Values {
        let site = Site { owner, span: e.span, ty: e.ty, tag: Def::reference(e) };
        match &e.kind {
            K::Local(id) => self.locals.get(&(owner, *id)).cloned().unwrap_or_default(),
            K::Const(id) => self.call(Frame(Def::Constant(*id), 0), &[]),
            K::Call(id, args) => {
                let values = self.args(lower, owner, args);
                let Some(dispatcher) = lower.dispatcher_results.get(id) else {
                    // Scalar parameters carry no closure sites. Visit their argument
                    // expressions above, then share the body across all callers.
                    // A temporarily empty set of origins is not a scalar type.
                    let target = Def::Function(*id);
                    let callee = if args.iter().all(|arg| {
                        matches!(
                            lower.program.ty(arg.ty),
                            spock_ir::Type::Bool
                                | spock_ir::Type::Int
                                | spock_ir::Type::Nat
                                | spock_ir::Type::Range { .. }
                                | spock_ir::Type::BitVec(_)
                                | spock_ir::Type::Float(_)
                                | spock_ir::Type::Rational
                                | spock_ir::Type::Char
                                | spock_ir::Type::String
                        )
                    }) {
                        Frame(target, 0)
                    } else {
                        self.frame(owner, target, e.span)
                    };
                    return self.call(callee, &values);
                };
                let args = values;
                let mut results = Values::new();
                let body = &lower.program.fns[id.index()].body;
                dispatcher.visit_arms(body, |tid, index, pat, _| {
                    let arm = Def::Arm(tid, index);
                    let receivers: Values = args
                        .first()
                        .into_iter()
                        .flatten()
                        .filter(|s| s.tag == Some(arm))
                        .copied()
                        .collect();
                    if !receivers.is_empty() {
                        let callee = self.frame(owner, arm, e.span);
                        if let Some(pat) = pat {
                            self.pattern(callee, pat, &receivers);
                        }
                        results.extend(self.call(callee, &args));
                    }
                });
                results
            }
            K::Struct(_, items) | K::Tuple(items) | K::Ctor(_, _, items) => {
                for (i, values) in self.args(lower, owner, items).into_iter().enumerate() {
                    self.store(site, i as u32, values);
                }
                Values::from([site])
            }
            K::Field(base, i) | K::Component(base, i) => {
                let values = self.expr(lower, owner, base);
                self.field(&values, *i)
            }
            K::Let { local, value, body } => {
                let values = self.expr(lower, owner, value);
                self.bind(owner, *local, values);
                self.expr(lower, owner, body)
            }
            K::If { cond, then, otherwise } => {
                self.expr(lower, owner, cond);
                let mut result = self.expr(lower, owner, then);
                result.extend(self.expr(lower, owner, otherwise));
                result
            }
            K::Match { scrutinee, arms } => {
                let values = self.expr(lower, owner, scrutinee);
                let mut result = Values::new();
                for (pat, arm) in arms {
                    self.pattern(owner, pat, &values);
                    result.extend(self.expr(lower, owner, arm));
                }
                result
            }
            K::Update { base, updates } => {
                let sources = self.expr(lower, owner, base);
                let mut fields = self.children(&sources);
                for (path, value) in updates {
                    // Lowering flattens nested updates. Rebuild each changed
                    // container inside-out so the original retains its keys.
                    let mut trail = Vec::new();
                    for (pos, part) in path.iter().enumerate() {
                        let (index, indexed) = match part {
                            PathStep::Field(i) | PathStep::Component(i) => (*i, false),
                            PathStep::Index(key) => {
                                let keys = self.expr(lower, owner, key);
                                fields.entry(1).or_default().extend(keys);
                                (0, true)
                            }
                        };
                        let children = if pos + 1 < path.len() {
                            self.children(fields.entry(index).or_default())
                        } else {
                            HashMap::new()
                        };
                        trail.push((fields, index, indexed));
                        fields = children;
                    }
                    let mut changed = self.expr(lower, owner, value);
                    while let Some((mut parent, index, indexed)) = trail.pop() {
                        if indexed {
                            parent.entry(index).or_default().extend(changed);
                        } else {
                            parent.insert(index, changed);
                        }
                        fields = parent;
                        changed = Values::new();
                        if let Some((outer, slot, _)) = trail.last()
                            && let Some(sources) = outer.get(slot)
                        {
                            for source in sources {
                                let copy = Site { owner, span: value.span, ..*source };
                                for (&i, values) in &fields {
                                    self.store(copy, i, values.clone());
                                }
                                changed.insert(copy);
                            }
                        }
                    }
                }
                for (i, values) in fields {
                    self.store(site, i, values);
                }
                Values::from([site])
            }
            K::Index(base, key) => {
                let values = self.expr(lower, owner, base);
                self.expr(lower, owner, key);
                self.field(&values, 0)
            }
            K::Set(items) | K::Seq(items) => {
                let values = self.args(lower, owner, items).into_iter().flatten().collect();
                self.store(site, 0, values);
                Values::from([site])
            }
            K::Map(items) => {
                for (key, value) in items {
                    let keys = self.expr(lower, owner, key);
                    let values = self.expr(lower, owner, value);
                    self.store(site, 1, keys);
                    self.store(site, 0, values);
                }
                Values::from([site])
            }
            K::SetOf { binders, filter, value } | K::SeqOf { binders, filter, value } => {
                for (local, domain) in binders {
                    self.domain(lower, owner, *local, domain);
                }
                if let Some(f) = filter {
                    self.expr(lower, owner, f);
                }
                let values = self.expr(lower, owner, value);
                self.store(site, 0, values);
                Values::from([site])
            }
            K::MapOf { local, domain, value } => {
                self.domain(lower, owner, *local, domain);
                let keys = self.locals.get(&(owner, *local)).cloned().unwrap_or_default();
                self.store(site, 1, keys);
                let values = self.expr(lower, owner, value);
                self.store(site, 0, values);
                Values::from([site])
            }
            K::Choose { local, domain, body } => {
                self.domain(lower, owner, *local, domain);
                self.expr(lower, owner, body);
                self.locals.get(&(owner, *local)).cloned().unwrap_or_default()
            }
            K::Quant { binders, body, .. } | K::SumOf { binders, value: body } => {
                for (local, domain) in binders {
                    self.domain(lower, owner, *local, domain);
                }
                self.expr(lower, owner, body);
                Values::new()
            }
            K::Builtin(Builtin::Push, args) if let [seq, item] = args.as_slice() => {
                let mut values = self.expr(lower, owner, seq);
                let item = self.expr(lower, owner, item);
                self.store(site, 0, item);
                values.insert(site);
                values
            }
            K::Builtin(Builtin::Keys, args) => {
                let maps = self.args(lower, owner, args).into_iter().flatten().collect();
                self.store(site, 0, self.field(&maps, 1));
                Values::from([site])
            }
            K::Builtin(Builtin::Subsets, args) => {
                let sets = self.args(lower, owner, args).into_iter().flatten().collect();
                self.store(site, 0, sets);
                Values::from([site])
            }
            K::Builtin(Builtin::Elements, args) => {
                self.args(lower, owner, args).into_iter().flatten().collect()
            }
            K::Builtin(Builtin::Maps, args) if let [keys, values] = args.as_slice() => {
                let keys = self.expr(lower, owner, keys);
                let values = self.expr(lower, owner, values);
                if let spock_ir::Type::Set(ty) = lower.program.ty(e.ty) {
                    let map = Site { ty: *ty, ..site };
                    self.store(map, 1, self.field(&keys, 0));
                    self.store(map, 0, self.field(&values, 0));
                    self.store(site, 0, Values::from([map]));
                }
                Values::from([site])
            }
            K::Builtin(Builtin::Head | Builtin::UnionAll, args) => {
                let values = self.args(lower, owner, args).into_iter().flatten().collect();
                self.field(&values, 0)
            }
            _ => {
                let mut values = Values::new();
                e.children(&mut |child| {
                    let origins = self.expr(lower, owner, child);
                    if child.ty == e.ty {
                        values.extend(origins);
                    }
                });
                values
            }
        }
    }
}

fn merge(target: &mut Values, incoming: Values) -> bool {
    let len = target.len();
    target.extend(incoming);
    target.len() != len
}
