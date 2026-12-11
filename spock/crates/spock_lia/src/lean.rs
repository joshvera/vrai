//! Writes a problem and its certificate as the integer stream `formal/Lia` decodes.

use std::fmt::Write;

use crate::{
    problem::{Atom, Def, Problem},
    solver::{Cert, Step},
};

fn atom(out: &mut Vec<i128>, a: &Atom) {
    out.push(a.lin.len() as i128);
    for &(x, c) in &a.lin {
        out.push(x as i128);
        out.push(c);
    }
    out.push(a.k);
}

/// What an input clause id names: clause `j` of the gate defining `v`, or root `i`'s unit clause
/// (numbered as `Problem::clauses`).
#[derive(Clone, Copy)]
enum Input {
    Gate(u32, u32),
    Root(u32),
}

fn inputs(p: &Problem) -> Vec<Input> {
    let mut out = Vec::new();
    for (v, d) in p.defs.iter().enumerate() {
        if let Def::And(args) = d {
            out.extend((0..=args.len()).map(|j| Input::Gate(v as u32, j as u32)));
        }
    }
    out.extend((0..p.roots.len()).map(|i| Input::Root(i as u32)));
    out
}

/// The certificate over the slice of `p` it uses: definitions of the gates and atoms its steps
/// name, and the roots it cites. Dropping a definition or root only weakens the problem, so a
/// refutation of the slice refutes `p`.
///
/// Stream: `n`, kept definitions (`v` then `0` | `1` atom | `2` arity args), kept roots (`i` lit),
/// extra atoms, steps (`0` id lits hints | `1` id lits mults), each list prefixed by its length;
/// a hint is `0 id` (derived clause), `1 v j` (gate clause) or `2 i` (root).
pub fn stream(p: &Problem, c: &Cert) -> Vec<i128> {
    let ins = inputs(p);
    let n = p.defs.len();
    let mut keep = vec![false; n];
    let mut roots = Vec::new();
    for s in &c.steps {
        match s {
            Step::Rup { hints, .. } => {
                for &h in hints {
                    match ins.get((h as usize).wrapping_sub(1)) {
                        Some(Input::Gate(v, _)) => keep[*v as usize] = true,
                        Some(Input::Root(i)) => roots.push(*i),
                        None => {}
                    }
                }
            }
            Step::Theory { lits, .. } => {
                for l in lits {
                    if (l.var() as usize) < n {
                        keep[l.var() as usize] = true;
                    }
                }
            }
        }
    }
    roots.sort_unstable();
    roots.dedup();
    let mut o = vec![n as i128, keep.iter().filter(|&&k| k).count() as i128];
    for (v, d) in p.defs.iter().enumerate().filter(|&(v, _)| keep[v]) {
        o.push(v as i128);
        match d {
            Def::Free => o.push(0),
            Def::Atom(a) => {
                o.push(1);
                atom(&mut o, &p.atoms[*a as usize]);
            }
            Def::And(args) => {
                o.push(2);
                o.push(args.len() as i128);
                o.extend(args.iter().map(|l| l.0 as i128));
            }
        }
    }
    o.push(roots.len() as i128);
    for &i in &roots {
        o.extend([i as i128, p.roots[i as usize].0 as i128]);
    }
    o.push(c.extra_atoms.len() as i128);
    for a in &c.extra_atoms {
        atom(&mut o, a);
    }
    o.push(c.steps.len() as i128);
    for s in &c.steps {
        match s {
            Step::Rup { id, lits, hints } => {
                o.extend([0, *id as i128, lits.len() as i128]);
                o.extend(lits.iter().map(|l| l.0 as i128));
                o.push(hints.len() as i128);
                for &h in hints {
                    match ins.get((h as usize).wrapping_sub(1)) {
                        Some(Input::Gate(v, j)) => o.extend([1, *v as i128, *j as i128]),
                        Some(Input::Root(i)) => o.extend([2, *i as i128]),
                        None => o.extend([0, h as i128]),
                    }
                }
            }
            Step::Theory { id, lits, mults } => {
                o.extend([1, *id as i128, lits.len() as i128]);
                o.extend(lits.iter().map(|l| l.0 as i128));
                o.extend(mults.iter().map(|&m| m as i128));
            }
        }
    }
    o
}

pub fn text(p: &Problem, c: &Cert) -> String {
    let mut s = String::new();
    for (i, x) in stream(p, c).into_iter().enumerate() {
        if i > 0 {
            s.push(if i % 32 == 0 { '\n' } else { ' ' });
        }
        write!(s, "{x}").unwrap();
    }
    s.push('\n');
    s
}

/// The problem as QF_LIA SMT-LIB (for debugging against z3).
pub fn smt(p: &Problem) -> String {
    let mut s = String::from("(set-logic QF_LIA)\n");
    for i in 0..p.n_int {
        writeln!(s, "(declare-const x{i} Int)").unwrap();
    }
    let lit = |l: crate::problem::Lit| {
        if l.neg() { format!("(not b{})", l.var()) } else { format!("b{}", l.var()) }
    };
    for (v, d) in p.defs.iter().enumerate() {
        match d {
            Def::Free => writeln!(s, "(declare-const b{v} Bool)").unwrap(),
            Def::Atom(a) => {
                let a = &p.atoms[*a as usize];

                let terms: Vec<String> = a
                    .lin
                    .iter()
                    .map(|(x, c)| {
                        if *c < 0 {
                            format!("(* (- {}) x{x})", -c)
                        } else {
                            format!("(* {c} x{x})")
                        }
                    })
                    .collect();
                let k = if a.k < 0 { format!("(- {})", -a.k) } else { a.k.to_string() };
                writeln!(s, "(define-fun b{v} () Bool (<= (+ 0 {}) {k}))", terms.join(" "))
                    .unwrap();
            }
            Def::And(args) => {
                let xs: Vec<String> = args.iter().map(|&l| lit(l)).collect();
                writeln!(s, "(define-fun b{v} () Bool (and true {}))", xs.join(" ")).unwrap();
            }
        }
    }
    for &r in &p.roots {
        writeln!(s, "(assert {})", lit(r)).unwrap();
    }
    writeln!(s, "(check-sat)").unwrap();
    s
}
