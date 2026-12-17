//! F0017, #163. Lower only the extra queries. The proof checks the original
//! properties independently, so a failed response cannot stop this search.
use super::*;
use spock_ir::{BranchFormula, PastFormula};

pub(crate) struct Trigger {
    pub property: usize,
    pub path: String,
    pub initial: bool,
    pub binders: Vec<(LocalId, FnId)>,
    pub predicate: Option<FnId>,
}

pub(crate) fn nonvacuity(program: &Program, random: bool) -> Result<Lowered<'_>, Error> {
    let m = &program.model;
    if m.assumptions_only || random || m.view.is_some() || !m.symmetry.is_empty() {
        return Err(Error::new("nonvacuity requires a concrete, unquotiented transition system"));
    }
    let mut lowered = program.clone();
    // Deadlock is a separate obligation. Implicit stuttering remains available.
    lowered.model.deadlock = false;
    let mut live = Live { exhaustive_from: Some(program.actions.len()), ..Live::default() };
    for clause in &m.fairness {
        live.fairness.push(fair_predicates(&mut lowered, clause, None, &mut live.fns, true));
    }
    for (property, p) in m.properties.iter().enumerate() {
        let mut template =
            Template { program: &mut lowered, property: p, fns: &mut live.fns, atoms: Vec::new() };
        let mut stack = vec![(&p.formula, String::from("root"), true, Vec::new())];
        while let Some((part, path, initial, binders)) = stack.pop() {
            let mut antecedent = None;
            match part {
                Temporal::And(parts) => {
                    for (i, child) in parts.iter().enumerate().rev() {
                        stack.push((child, format!("{path}.and[{i}]"), initial, binders.clone()));
                    }
                    continue;
                }
                Temporal::All(x, domain, body) => {
                    let mut next = binders;
                    next.push((*x, template.domain(domain)));
                    stack.push((body, format!("{path}.all"), initial, next));
                    continue;
                }
                Temporal::Always(body) => {
                    stack.push((body, format!("{path}.always"), false, binders));
                    continue;
                }
                Temporal::Implies(p, _) | Temporal::LeadsTo(p, _) => {
                    if level(p) == Level::State {
                        antecedent = Some(p.as_ref());
                    }
                }
                _ if !contains_trigger(part) => continue,
                _ => {}
            }
            let predicate = antecedent.map(|a| {
                let f = function(template.program, p, &[], a, 1);
                template.program.fns[f.index()].params += p.locals.len() as u32;
                template.fns.push((f, 1, p.locals.len()));
                f
            });
            let initial = initial && matches!(part, Temporal::Implies(..));
            live.triggers.push(Trigger {
                property,
                path: path.clone(),
                initial,
                binders,
                predicate,
            });
            // A nested occurrence under a response or another trigger does
            // not inherit the outer position rule.
            if let Temporal::Implies(a, b) | Temporal::LeadsTo(a, b) = part
                && (contains_trigger(a) || contains_trigger(b))
            {
                live.triggers.push(Trigger {
                    property,
                    path: format!("{path}.nested"),
                    initial: false,
                    binders: Vec::new(),
                    predicate: None,
                });
            }
        }
    }
    Ok(Lowered {
        program: Cow::Owned(lowered),
        initial: Vec::new(),
        unchecked: Vec::new(),
        live,
        branch: branch::Properties::default(),
        past: past::Properties::default(),
        probability: Vec::new(),
        cert: None,
        probe: None,
    })
}

fn contains_trigger(t: &Temporal) -> bool {
    match t {
        Temporal::Implies(..) | Temporal::LeadsTo(..) => true,
        Temporal::And(ps) | Temporal::Or(ps) => ps.iter().any(contains_trigger),
        Temporal::Always(p)
        | Temporal::Eventually(p)
        | Temporal::Not(p)
        | Temporal::All(_, _, p)
        | Temporal::Any(_, _, p) => contains_trigger(p),
        // These closed subtrees have their own implication nodes. Detect them
        // so the caller emits Unsupported instead of silently dropping them.
        Temporal::Past(p) => p.nodes().any(|(node, _)| matches!(node, PastFormula::Implies(..))),
        Temporal::Branch(p) => branch_contains_trigger(p),
        Temporal::State(..) | Temporal::Step(..) | Temporal::Probability(..) => false,
    }
}

fn branch_contains_trigger(p: &BranchFormula) -> bool {
    use BranchFormula::*;
    match p {
        // Bounded leads_to lowers to an implication under a path quantifier.
        Implies(..) => true,
        Not(q) | Paths(_, q) => branch_contains_trigger(q),
        And(a, b) | Or(a, b) => branch_contains_trigger(a) || branch_contains_trigger(b),
        State(_) => false,
    }
}
