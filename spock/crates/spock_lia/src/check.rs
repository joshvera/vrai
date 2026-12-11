//! Re-checks a certificate the way the Lean checker does (`formal/Lia/Lia/Check.lean`).

use std::collections::{HashMap, HashSet};

use crate::{
    problem::{Atom, Def, Lit, Problem},
    solver::{Cert, Step},
};

fn constraint(atom: &Atom, positive: bool) -> (Vec<(u32, i128)>, i128) {
    if positive {
        (atom.lin.clone(), atom.k)
    } else {
        (atom.lin.iter().map(|&(x, c)| (x, -c)).collect(), -atom.k - 1)
    }
}

pub fn check(p: &Problem, cert: &Cert) -> Result<(), String> {
    let n = p.defs.len();
    let atom = |v: u32| -> Option<&Atom> {
        let v = v as usize;
        if v < n {
            match &p.defs[v] {
                Def::Atom(a) => Some(&p.atoms[*a as usize]),
                _ => None,
            }
        } else {
            cert.extra_atoms.get(v - n)
        }
    };
    let mut db: HashMap<u64, Vec<Lit>> = HashMap::new();
    for (i, c) in p.clauses().into_iter().enumerate() {
        db.insert(i as u64 + 1, c);
    }
    for s in &cert.steps {
        match s {
            Step::Theory { id, lits, mults } => {
                let mut sum: HashMap<u32, i128> = HashMap::new();
                let mut k = 0i128;
                for (l, &m) in lits.iter().zip(mults) {
                    let a = atom(l.var()).ok_or("theory literal is not an atom")?;
                    // the constraint of not l
                    let (lin, kk) = constraint(a, l.neg());
                    for (x, c) in lin {
                        *sum.entry(x).or_insert(0) += m as i128 * c;
                    }
                    k += m as i128 * kk;
                }
                if sum.values().any(|&c| c != 0) || k >= 0 {
                    return Err(format!("theory step {id}: not a Farkas refutation"));
                }
                db.insert(*id, lits.clone());
            }
            Step::Rup { id, lits, hints } => {
                let mut tru: HashSet<Lit> = lits.iter().map(|l| l.not()).collect();
                let mut done = false;
                for h in hints {
                    let c = db.get(h).ok_or(format!("step {id}: unknown hint {h}"))?;
                    let mut unassigned = None;
                    let mut count = 0;
                    let mut sat = false;
                    for &l in c {
                        if tru.contains(&l) {
                            sat = true;
                            break;
                        }
                        if !tru.contains(&l.not()) {
                            count += 1;
                            unassigned = Some(l);
                        }
                    }
                    if sat {
                        return Err(format!("step {id}: hint {h} satisfied"));
                    }
                    match count {
                        0 => {
                            done = true;
                            break;
                        }
                        1 => {
                            tru.insert(unassigned.unwrap());
                        }
                        _ => return Err(format!("step {id}: hint {h} not unit")),
                    }
                }
                if !done {
                    return Err(format!("step {id}: no conflict"));
                }
                if lits.is_empty() {
                    return Ok(());
                }
                db.insert(*id, lits.clone());
            }
        }
    }
    Err("no empty clause".into())
}
