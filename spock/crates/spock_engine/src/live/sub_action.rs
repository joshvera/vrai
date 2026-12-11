//! The sub-action condition, read from the program: every step of each fair action is a step
//! of `next`. Then the fairness is machine closed (Lean `machineClosed_of_subAction`), and the
//! exact check on the graph ([`super::Closure`]) need not run.
//!
//! The test is syntactic and sufficient only. A fair action, seen through actions that only
//! call another (as a lambda `|s: State| s.act(p)` lowers), must be called in tail position
//! by `next`, through `any` arms and `any x: T` or `any x in C` over whole types or constant
//! sets only, with the same arguments: `self`, and for each binder `all p: T` (or `in C`) of
//! the fairness, a variable of `next`'s ranging over all of `T` (`C`). No `if`, `match`, `let` or `require` may stand between.

use spock_ir::{ActionId, ConstId, Domain, Expr, ExprKind, Fairness, LocalId, Program, Step, Ty};

/// An argument, as far as the test can tell: the state, or a variable, by an id, that ranges
/// over all of a domain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arg {
    State,
    Var(u32, Over),
}

/// A domain the test can compare: a whole type, or a constant set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Over {
    Type(Ty),
    Const(ConstId),
}

impl Over {
    fn of(domain: &Domain) -> Option<Over> {
        match domain {
            Domain::Type(ty) => Some(Over::Type(*ty)),
            Domain::Set(Expr { kind: ExprKind::Const(c), .. }) => Some(Over::Const(*c)),
            _ => None,
        }
    }
}

/// How many calls the test follows into other actions, against recursion.
const DEPTH: usize = 16;

/// Whether every fairness of `program`'s model satisfies the sub-action condition syntactically
/// and no constraint drops a step of `next` from the graph.
pub(crate) fn all_sub_actions(program: &Program) -> bool {
    let model = &program.model;
    model.constraints.is_empty()
        && model.step_constraints.is_empty()
        && model.fairness.iter().all(|f| sub_action(program, f))
}

fn sub_action(program: &Program, fairness: &Fairness) -> bool {
    // The fairness's binders, each a variable over all of its type.
    let mut binders = vec![None; fairness.locals.len()];
    for (k, (local, domain)) in fairness.binders.iter().enumerate() {
        let Some(over) = Over::of(domain) else { return false };
        binders[local.index()] = Some(Arg::Var(k as u32, over));
    }
    let mut args = vec![Arg::State];
    for arg in &fairness.args {
        match arg_of(arg, &binders) {
            Some(a) => args.push(a),
            None => return false,
        }
    }
    let mut fresh = fairness.binders.len() as u32;
    covered(program, (fairness.action, args), &mut fresh, DEPTH)
}

/// Whether every step of `action` applied to `args` that changes the state is a step of
/// `next`: it is a call `next` makes, or each of its own branches is such a call, or a
/// stutter.
fn covered(
    program: &Program,
    (action, args): (ActionId, Vec<Arg>),
    fresh: &mut u32,
    depth: usize,
) -> bool {
    let (action, args) = unwrap(program, action, args);
    let (next_action, next_args) = unwrap(program, program.model.next, vec![Arg::State]);
    if same((action, &args), (next_action, &next_args)) {
        return true;
    }
    let next = &program.actions[next_action.index()];
    let mut env = vec![None; next.locals.len()];
    for (i, arg) in next_args.iter().enumerate().take(next.params as usize) {
        env[i] = Some(*arg);
    }
    if calls(program, &next.body, &mut env, fresh, (action, &args), DEPTH) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let a = &program.actions[action.index()];
    let mut env = vec![None; a.locals.len()];
    for (i, arg) in args.iter().enumerate().take(a.params as usize) {
        env[i] = Some(*arg);
    }
    branches(program, &a.body, &mut env, fresh, depth - 1)
}

/// Whether every branch of `step`, in the fair action, is covered ([`covered`]).
fn branches(
    program: &Program,
    step: &Step,
    env: &mut Vec<Option<Arg>>,
    fresh: &mut u32,
    depth: usize,
) -> bool {
    match step {
        Step::Any(arms) => arms.iter().all(|arm| branches(program, arm, env, fresh, depth)),
        Step::OneOf { local, domain, then } => {
            let Some(over) = Over::of(domain) else { return false };
            let saved = env[local.index()];
            env[local.index()] = Some(Arg::Var(*fresh, over));
            *fresh += 1;
            let all = branches(program, then, env, fresh, depth);
            env[local.index()] = saved;
            all
        }
        // A stutter, which no fairness counts.
        Step::Yield(e) => arg_of(e, env) == Some(Arg::State),
        Step::Stop => true,
        Step::Bind { local, action, args, then } if yields(then, *local) => {
            let Some(args) = args.iter().map(|e| arg_of(e, env)).collect::<Option<Vec<_>>>() else {
                return false;
            };
            covered(program, (*action, args), fresh, depth)
        }
        _ => false,
    }
}

/// A local's value, if the test knows it.
fn arg_of(e: &Expr, env: &[Option<Arg>]) -> Option<Arg> {
    match e.kind {
        ExprKind::Local(LocalId(i)) => env.get(i as usize).copied().flatten(),
        _ => None,
    }
}

/// `action` applied to `args`, seen through actions whose body only calls another and yields
/// its successor.
fn unwrap(program: &Program, mut action: ActionId, mut args: Vec<Arg>) -> (ActionId, Vec<Arg>) {
    for _ in 0..DEPTH {
        let a = &program.actions[action.index()];
        let Step::Bind { local, action: inner, args: inner_args, then } = &a.body else { break };
        if !yields(then, *local) {
            break;
        }
        let mut env: Vec<Option<Arg>> = vec![None; a.locals.len()];
        for (i, arg) in args.iter().enumerate().take(a.params as usize) {
            env[i] = Some(*arg);
        }
        let Some(next) = inner_args.iter().map(|e| arg_of(e, &env)).collect::<Option<Vec<_>>>()
        else {
            break;
        };
        (action, args) = (*inner, next);
    }
    (action, args)
}

/// Whether `then` yields exactly the successor bound to `local`.
fn yields(then: &Step, local: LocalId) -> bool {
    matches!(then, Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == local)
}

/// Whether `step` takes every step of `want`, the action and its arguments.
fn calls(
    program: &Program,
    step: &Step,
    env: &mut Vec<Option<Arg>>,
    fresh: &mut u32,
    want: (ActionId, &[Arg]),
    depth: usize,
) -> bool {
    match step {
        Step::Any(arms) => arms.iter().any(|arm| calls(program, arm, env, fresh, want, depth)),
        Step::OneOf { local, domain, then } => {
            let Some(over) = Over::of(domain) else { return false };
            let saved = env[local.index()];
            env[local.index()] = Some(Arg::Var(*fresh, over));
            *fresh += 1;
            let found = calls(program, then, env, fresh, want, depth);
            env[local.index()] = saved;
            found
        }
        Step::Bind { local, action, args, then } if yields(then, *local) => {
            let Some(args) = args.iter().map(|e| arg_of(e, env)).collect::<Option<Vec<_>>>() else {
                return false;
            };
            let (action, args) = unwrap(program, *action, args);
            if same(want, (action, &args)) {
                return true;
            }
            if depth == 0 {
                return false;
            }
            // Into the called action, with its parameters bound to the arguments.
            let callee = &program.actions[action.index()];
            let mut inner = vec![None; callee.locals.len()];
            for (i, arg) in args.iter().enumerate().take(callee.params as usize) {
                inner[i] = Some(*arg);
            }
            calls(program, &callee.body, &mut inner, fresh, want, depth - 1)
        }
        _ => false,
    }
}

/// Whether a call takes the same steps as the fair action: the same action, on the state,
/// with each of the fairness's variables where `next` has a variable over the same type, and
/// the two sides' variables in one-to-one correspondence.
fn same(want: (ActionId, &[Arg]), got: (ActionId, &[Arg])) -> bool {
    if want.0 != got.0 || want.1.len() != got.1.len() {
        return false;
    }
    let mut pairs: Vec<(u32, u32)> = Vec::new();
    for (w, g) in want.1.iter().zip(got.1) {
        match (w, g) {
            (Arg::State, Arg::State) => {}
            (Arg::Var(x, tx), Arg::Var(y, ty)) if tx == ty => {
                for &(a, b) in &pairs {
                    if (a == *x) != (b == *y) {
                        return false;
                    }
                }
                pairs.push((*x, *y));
            }
            _ => return false,
        }
    }
    true
}
