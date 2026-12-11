//! `spock-lia <transcript.smt2>...`: solves every query of recorded `spock prove` SMT-LIB
//! transcripts with the in-house procedure, re-checks each certificate, compares with the
//! recorded z3 answers (`<transcript>.out`), and with `--lean DIR` writes each certificate as a
//! Lean data file.

use std::{path::PathBuf, time::Instant};

use spock_lia::{
    check,
    front::Front,
    lean, sexp,
    solver::{self, Answer, Limits},
};

fn main() {
    let mut files = vec![];
    let mut lean_dir: Option<PathBuf> = None;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--lean" {
            lean_dir = Some(args.next().expect("--lean DIR").into());
        } else {
            files.push(a);
        }
    }
    println!(
        "file\tquery\tz3\tlia\tfront_ms\tsolve_ms\tvars\tints\tsteps\tbranches\tconflicts\tnote"
    );
    for f in files {
        let text = std::fs::read_to_string(&f).expect("read");
        let z3: Vec<String> = std::fs::read_to_string(format!("{f}.out"))
            .unwrap_or_default()
            .lines()
            .map(str::trim)
            .filter(|l| matches!(*l, "sat" | "unsat" | "unknown") || l.starts_with("timeout"))
            .map(String::from)
            .collect();
        let cmds = match sexp::parse_all(&text) {
            Ok(c) => c,
            Err(e) => {
                println!("{f}\t-\t-\terror\t0\t0\t0\t0\t0\t0\t0\tparse: {e}");
                continue;
            }
        };
        let mut queries: Vec<Vec<sexp::S>> = vec![vec![]];
        for c in cmds {
            let head = c.head().unwrap_or("");
            if head == "reset" {
                queries.push(vec![]);
            } else {
                let done = head == "check-sat";
                queries.last_mut().unwrap().push(c);
                if done {
                    queries.push(vec![]);
                }
            }
        }
        let queries: Vec<_> = queries
            .into_iter()
            .filter(|q| q.iter().any(|c| c.head() == Some("check-sat")))
            .collect();
        for (qi, q) in queries.iter().enumerate() {
            let z = z3.get(qi).cloned().unwrap_or_else(|| "?".into());
            let t0 = Instant::now();
            let tr = Front::translate(q);
            let front_ms = t0.elapsed().as_secs_f64() * 1e3;
            let (p, approx) = match tr {
                Ok(x) => x,
                Err(e) => {
                    println!("{f}\t{qi}\t{z}\tunsupported\t{front_ms:.1}\t0\t0\t0\t0\t0\t0\t{e}");
                    continue;
                }
            };
            if let Ok(d) = std::env::var("LIA_DUMP") {
                std::fs::write(format!("{d}/{qi}.smt2"), lean::smt(&p)).unwrap();
            }
            let t1 = Instant::now();
            let (mut ans, st) = solver::solve(&p, &Limits::default());
            let raw_steps = if let Answer::Unsat(c) = &ans { c.steps.len() } else { 0 };
            if let Answer::Unsat(c) = &mut ans {
                solver::trim(c);
            }
            let solve_ms = t1.elapsed().as_secs_f64() * 1e3;
            let note = approx.iter().copied().collect::<Vec<_>>().join("; ");
            let (verdict, steps, note) = match &ans {
                Answer::Unsat(c) => match check::check(&p, c) {
                    Ok(()) => {
                        if let Some(d) = &lean_dir {
                            let name = PathBuf::from(&f)
                                .file_stem()
                                .unwrap()
                                .to_string_lossy()
                                .to_string();
                            std::fs::write(d.join(format!("{name}-{qi}.txt")), lean::text(&p, c))
                                .unwrap();
                        }
                        ("unsat", c.steps.len(), format!("raw_steps={raw_steps} {note}"))
                    }
                    Err(e) => ("BADCERT", c.steps.len(), e),
                },
                Answer::Sat => ("sat", 0, note),
                Answer::Unknown(r) => ("unknown", 0, r.clone()),
            };
            println!(
                "{f}\t{qi}\t{z}\t{verdict}\t{front_ms:.1}\t{solve_ms:.1}\t{}\t{}\t{steps}\t{}\t{}\t{note}",
                p.defs.len(),
                p.n_int,
                st.branches,
                st.conflicts
            );
        }
    }
}
