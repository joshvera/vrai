//! NV0 for the constrained system (F0017). After checking the assumptions,
//! rule out an admitted valuation for which every init branch is empty.

use std::time::Instant;

use rustc_hash::FxHashSet;

use crate::{
    decode::format_sexp,
    encode::{Branch, Encoded, Skolem, smt_and, smt_or},
    prove::{
        Cti, Failure, ObligationKind, ProveOptions, ProveOutcome, ProveReport, UnknownObligation,
        attach_transcript_on_err, replace_ident,
    },
    solver::{CheckSat, Session},
    source::Source,
};

/// Like the constant checks, successful prerequisites don't count as
/// induction obligations (in particular, a model may have none).
pub(super) fn check(
    enc: &Encoded<'_>,
    assumptions: &str,
    options: &ProveOptions,
    started: Instant,
) -> Option<ProveReport> {
    let outcome = match run(enc, assumptions, options) {
        Ok(ProveOutcome::Proved) => return None,
        Ok(outcome) => outcome,
        Err(message) => ProveOutcome::Error { message, span: None },
    };
    let failed = usize::from(matches!(outcome, ProveOutcome::Failed { .. }));
    let unknowns = match &outcome {
        ProveOutcome::Unknown { unknowns } => unknowns.clone(),
        _ => Vec::new(),
    };
    Some(ProveReport {
        obligations: failed + unknowns.len(),
        proved: 0,
        failed,
        unknown: unknowns.len(),
        unknowns,
        proved_total_maps: Vec::new(),
        liveness: None,
        elapsed: started.elapsed(),
        outcome,
    })
}

fn run(
    enc: &Encoded<'_>,
    assumptions: &str,
    options: &ProveOptions,
) -> Result<ProveOutcome, String> {
    let query = |body: &str| {
        let mut session = Session::start(options.solver, options.timeout, options.dump_smt)?;
        // For concrete models the task is satisfiability. Model-based
        // instantiation lets cvc5 construct map choices with quantified
        // domain guards (e.g. ewd840), in the same single query.
        if options.solver == crate::Solver::Cvc5 && !body.is_empty() && !enc.has_abstract_model() {
            session.send("(set-option :mbqi true)\n")?;
        }
        let result = session
            .send(&enc.preamble)
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat());
        let answer = attach_transcript_on_err(result, &session)?;
        Ok::<_, String>((answer, session))
    };
    if !assumptions.is_empty() {
        let (answer, session) = query("")?;
        match answer {
            CheckSat::Sat => {}
            CheckSat::Unsat => {
                return Ok(failed(
                    &session,
                    ObligationKind::Vacuity,
                    "assumptions",
                    "assumptions are contradictory (vacuous proof)".to_owned(),
                ));
            }
            CheckSat::Unknown(reason) => {
                return Ok(unknown(&session, ObligationKind::Vacuity, reason));
            }
        }
    }

    let kind = ObligationKind::InitNonEmpty;
    let branches = &enc.init_branches;
    // A fixed branch can supply a witness without quantifying any choices.
    // A counterexample to just these branches still needs checking against
    // the rest. When all branches are fixed the full query is already free.
    if enc.has_abstract_model() && enc.constraints.iter().all(|c| c.skolems.is_empty()) {
        let fixed: Vec<_> = branches.iter().filter(|b| b.skolems.is_empty()).collect();
        if !fixed.is_empty() && fixed.len() < branches.len() {
            let (answer, session) = query(&init_query(enc, fixed))?;
            match answer {
                CheckSat::Unsat => return Ok(ProveOutcome::Proved),
                CheckSat::Unknown(reason) => return Ok(unknown(&session, kind, reason)),
                CheckSat::Sat => {}
            }
        }
    }
    let (answer, mut session) = query(&init_query(enc, branches))?;
    match answer {
        CheckSat::Unknown(reason) => Ok(unknown(&session, kind, reason)),
        CheckSat::Sat if enc.has_abstract_model() => {
            let label = failure_label(enc, &mut session)?;
            Ok(failed(&session, kind, "init", label))
        }
        CheckSat::Unsat if !enc.has_abstract_model() => {
            Ok(failed(&session, kind, "init", "no initial state".to_owned()))
        }
        _ => Ok(ProveOutcome::Proved),
    }
}

fn failed(session: &Session, kind: ObligationKind, target: &str, label: String) -> ProveOutcome {
    ProveOutcome::Failed {
        failures: vec![Failure {
            kind,
            label,
            action: None,
            target: target.to_owned(),
            cti: Cti { pre: None, post: None },
            smt: session.transcript().map(str::to_owned),
        }],
    }
}

fn unknown(session: &Session, kind: ObligationKind, reason: String) -> ProveOutcome {
    let label = if kind == ObligationKind::Vacuity {
        "assumptions satisfiability check"
    } else {
        "nonvacuity"
    };
    ProveOutcome::Unknown {
        unknowns: vec![UnknownObligation {
            kind,
            label: label.to_owned(),
            reason,
            smt: session.transcript().map(str::to_owned),
        }],
    }
}

/// In a closed model look for any witness. Otherwise look for a valuation
/// admitting none. Bind the state to the branch term so fixed branches need
/// no quantifier. Each branch's auxiliary axioms stay inside its disjunct.
fn init_query<'a>(enc: &Encoded<'_>, branches: impl IntoIterator<Item = &'a Branch>) -> String {
    let concrete = !enc.has_abstract_model();
    let mut out = Source::default();
    let mut declared = FxHashSet::default();
    let mut terms = Vec::new();
    let mut conditions = Vec::new();
    if enc.state_typeok {
        conditions.push(format!("(typeok_{} s_cur)", enc.state_ty.0));
    }
    for pred in &enc.constraints {
        conditions.extend(pred.axioms.iter().cloned());
        conditions.push(pred.smt.clone());
    }
    let state_ok = smt_and(&conditions);
    for branch in branches {
        let mut parts = branch.axioms.clone();
        parts.push(branch.guard.clone());
        parts.push(format!("(let ((s_cur {})) {state_ok})", branch.next));
        let mut witness = smt_and(&parts);
        let mut binders = Vec::new();
        for sk in branch.skolems.iter().chain(enc.constraints.iter().flat_map(|c| &c.skolems)) {
            let first = declared.insert(&sk.name);
            if concrete {
                if first {
                    sk.declare(&mut out);
                }
            } else if sk.args.is_empty() {
                binders.push(format!("({} {})", sk.name, sk.ret));
            } else {
                binders.push(bind_function(sk, first, &mut out, &mut witness));
            }
        }
        if concrete {
            terms.push(witness);
        } else if binders.is_empty() {
            terms.push(format!("(not {witness})"));
        } else {
            if let Some(instance) = simple_instance(enc, branch, &witness) {
                terms.push(instance);
            }
            terms.push(format!("(forall ({}) (not {witness}))", binders.join(" ")));
        }
    }
    let formula = if concrete { smt_or(&terms) } else { smt_and(&terms) };
    writeln!(out, "(assert {formula})");
    out.into_string()
}

/// Help Z3 instantiate the universal over arrays in case 3. If no choice
/// works, then in particular no choice in this simpler family works. Keep
/// the full universal alongside this consequence in the same query: a
/// nonconstant map might be the only witness.
fn simple_instance(enc: &Encoded<'_>, branch: &Branch, witness: &str) -> Option<String> {
    let mut parameters = Vec::new();
    let mut lets = String::new();
    let mut depth = 0;
    for sk in branch.skolems.iter().chain(enc.constraints.iter().flat_map(|c| &c.skolems)) {
        // A function Skolem needs the separate array translation below,
        // including in any terms referring to it.
        if !sk.args.is_empty() {
            return None;
        }
        if let Some(instance) = enc.init_instances.get(&sk.name) {
            parameters.extend(instance.parameter.iter().cloned());
            // A later choice can depend on earlier locals.
            lets.push_str(&format!("(let (({} {})) ", sk.name, instance.term));
            depth += 1;
        } else {
            parameters.push(format!("({} {})", sk.name, sk.ret));
        }
    }
    if depth == 0 {
        return None;
    }
    let body = format!("{lets}(not {witness}){}", ")".repeat(depth));
    Some(if parameters.is_empty() {
        body
    } else {
        format!("(forall ({}) {body})", parameters.join(" "))
    })
}

/// A Skolem nested under quantifiers is a function of their variables.
/// SMT-LIB can quantify an array with the same applications via select.
fn bind_function(sk: &Skolem, first: bool, out: &mut Source, witness: &mut String) -> String {
    let sort = sk.args.iter().rev().fold(sk.ret.clone(), |s, arg| format!("(Array {arg} {s})"));
    let name = &sk.name;
    if first {
        let mut params = format!("(f {sort})");
        let mut body = "f".to_owned();
        for (i, ty) in sk.args.iter().enumerate() {
            params.push_str(&format!(" (x{i} {ty})"));
            body = format!("(select {body} x{i})");
        }
        writeln!(out, "(define-fun {name} ({params}) {} {body})", sk.ret);
    }
    *witness = replace_ident(witness, name, &format!("{name} nv_{name}"));
    format!("(nv_{name} {sort})")
}

fn failure_label(enc: &Encoded<'_>, session: &mut Session) -> Result<String, String> {
    let (names, terms): (Vec<_>, Vec<_>) = enc
        .program
        .consts
        .iter()
        .enumerate()
        .filter(|(_, c)| c.value.is_none())
        .map(|(i, c)| (&c.name, format!("c_{i}")))
        .unzip();
    if names.is_empty() {
        return Ok("no initial state".to_owned());
    }
    let values = session.get_values(&terms)?;
    let bindings: Vec<_> = names
        .into_iter()
        .zip(values)
        .map(|(name, value)| format!("{name} = {}", format_sexp(&value)))
        .collect();
    Ok(format!("no initial state when {}", bindings.join(", ")))
}

#[test]
fn syntactic_witnesses_agree_with_the_solver_across_specs() {
    use crate::{encode::encode_for, epr::init_trivially_nonempty, prove::assumptions_smt};
    let options = ProveOptions::default();
    let mut models = 0;
    let mut witnesses = 0;
    let mut refused = 0;
    for file in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs")).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "spock") {
            continue;
        }
        let source = std::fs::read_to_string(&path).unwrap();
        let path = path.to_str().unwrap();
        // Corpus files declare each model at the start of a line.
        for line in source.lines().map(str::trim_start).filter_map(|l| l.strip_prefix("model ")) {
            let name = line.split_whitespace().next().unwrap();
            let program = spock_types::load_abstract(path, &source, Some(name)).unwrap();
            models += 1;
            if init_trivially_nonempty(&program) {
                match encode_for(&program, options.solver) {
                    Ok(enc) => {
                        witnesses += 1;
                        let result = run(&enc, &assumptions_smt(&enc), &options).unwrap();
                        assert_eq!(result, ProveOutcome::Proved, "{path} {name}");
                    }
                    Err(err) => {
                        // Some models use recursion or other constructs SMT
                        // cannot encode. They must not escape via EPR either.
                        refused += 1;
                        let report = crate::prove(&program, &options);
                        assert!(
                            matches!(report.outcome, ProveOutcome::Error { .. }),
                            "{path} {name}: {err:?}, {report:?}"
                        );
                    }
                }
            }
        }
    }
    eprintln!(
        "checked {witnesses} syntactic witnesses and {refused} refusals across {models} models"
    );
    assert!(models >= 220 && witnesses > 0);
}
