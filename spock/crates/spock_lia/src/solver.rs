//! CDCL(LIA): CDCL over the problem's Tseitin clauses, the simplex as theory, branch and bound
//! by splitting on fresh atoms `x <= k`, and an LRAT-style certificate whose theory steps carry
//! Farkas multipliers.

use std::{collections::HashMap, time::Instant};

use crate::{
    problem::{Atom, Def, Lit, Problem},
    rat::Rat,
    simplex::{Farkas, Simplex},
};

#[derive(Debug, Clone)]
pub enum Step {
    /// A clause implied by unit propagation over the listed clauses (in order).
    Rup { id: u64, lits: Vec<Lit>, hints: Vec<u64> },
    /// A clause whose literals' negations' constraints sum, with these multipliers, to `0 <= c < 0`.
    Theory { id: u64, lits: Vec<Lit>, mults: Vec<u128> },
}

#[derive(Debug, Clone, Default)]
pub struct Cert {
    /// Atoms for branch-and-bound splits, variables `defs.len()..`.
    pub extra_atoms: Vec<Atom>,
    pub steps: Vec<Step>,
}

#[derive(Debug)]
pub enum Answer {
    Unsat(Cert),
    Sat,
    Unknown(String),
}

#[derive(Debug, Default, Clone)]
pub struct Stats {
    pub decisions: u64,
    pub conflicts: u64,
    pub theory_conflicts: u64,
    pub branches: u64,
    pub pivots: u64,
    pub row_props: u64,
}

pub struct Limits {
    pub max_branches: usize,
    pub max_conflicts: u64,
    pub timeout_ms: u128,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            max_branches: 5000,
            max_conflicts: 1_000_000,
            timeout_ms: std::env::var("LIA_TIMEOUT_MS")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(10_000),
        }
    }
}

struct Clause {
    lits: Vec<Lit>,
    id: u64,
}

const UNDEF: u8 = 2;

struct Solver<'a> {
    p: &'a Problem,
    nv: usize,
    clauses: Vec<Clause>,
    watches: Vec<Vec<usize>>,
    val: Vec<u8>, // per var: 0 false, 1 true, 2 undef
    level: Vec<u32>,
    reason: Vec<Option<usize>>,
    unit_id: Vec<u64>, // level-0 unit clause id per var (0 = none)
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    thead: usize,
    activity: Vec<f64>,
    inc: f64,
    heap: Heap,
    phase: Vec<bool>,
    next_id: u64,
    cert: Cert,
    atom_of: Vec<Option<(usize, Atom)>>, // per var: simplex var and atom
    atom_index: HashMap<Atom, u32>,
    sx: Simplex,
    stats: Stats,
    epoch: u32,
    seen_epoch: Vec<u32>,
    atoms_on: Vec<Vec<(u32, i128)>>,
    restarts: u64,
    restart_left: u64,
    vsids: bool,
    row_prop: bool,
}

fn luby(i: u64) -> u64 {
    // 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 ...
    let (mut size, mut seq) = (1u64, 0u32);
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    let mut x = i;
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1 << seq
}

impl Solver<'_> {
    fn value(&self, l: Lit) -> u8 {
        let v = self.val[l.var() as usize];
        if v == UNDEF { UNDEF } else { v ^ l.neg() as u8 }
    }

    fn new_var(&mut self) -> usize {
        let v = self.nv;
        self.nv += 1;
        self.watches.push(vec![]);
        self.watches.push(vec![]);
        self.val.push(UNDEF);
        self.level.push(0);
        self.reason.push(None);
        self.unit_id.push(0);
        self.activity.push(0.0);
        self.phase.push(false);
        self.atom_of.push(None);
        self.seen_epoch.push(0);
        self.heap.grow(v + 1);
        self.heap.insert(v, &self.activity);
        v
    }

    fn add_clause(&mut self, lits: Vec<Lit>, id: u64) -> usize {
        let ci = self.clauses.len();
        if lits.len() >= 2 {
            self.watches[lits[0].not().0 as usize].push(ci);
            self.watches[lits[1].not().0 as usize].push(ci);
        }
        self.clauses.push(Clause { lits, id });
        ci
    }

    fn assign(&mut self, l: Lit, reason: Option<usize>) {
        let v = l.var() as usize;
        self.val[v] = !l.neg() as u8;
        self.level[v] = self.trail_lim.len() as u32;
        self.reason[v] = reason;
        self.trail.push(l);
        if self.trail_lim.is_empty() {
            self.log_unit(l);
        }
    }

    /// A level-0 literal gets its own unit clause so later derivations can cite it.
    fn log_unit(&mut self, l: Lit) {
        let v = l.var() as usize;
        let Some(r) = self.reason[v] else { return };
        let c = &self.clauses[r];
        if c.lits.len() == 1 {
            self.unit_id[v] = c.id;
            return;
        }
        let mut hints: Vec<u64> =
            c.lits.iter().filter(|&&x| x != l).map(|x| self.unit_id[x.var() as usize]).collect();
        hints.push(c.id);
        let id = self.fresh_id();
        self.cert.steps.push(Step::Rup { id, lits: vec![l], hints });
        self.unit_id[v] = id;
    }

    fn fresh_id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    /// Unit propagation; returns a conflicting clause.
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let l = self.trail[self.qhead];
            self.qhead += 1;
            // clauses watching l (i.e. containing not l) may become unit
            let mut ws = std::mem::take(&mut self.watches[l.0 as usize]);
            let mut i = 0;
            let mut conflict = None;
            while i < ws.len() {
                let ci = ws[i];
                let fl = l.not();
                {
                    let c = &mut self.clauses[ci].lits;
                    if c[0] == fl {
                        c.swap(0, 1);
                    }
                }
                let first = self.clauses[ci].lits[0];
                if self.value(first) == 1 {
                    i += 1;
                    continue;
                }
                let mut moved = false;
                let n = self.clauses[ci].lits.len();
                for k in 2..n {
                    let x = self.clauses[ci].lits[k];
                    if self.value(x) != 0 {
                        self.clauses[ci].lits.swap(1, k);
                        let nw = self.clauses[ci].lits[1].not().0 as usize;
                        self.watches[nw].push(ci);
                        ws.swap_remove(i);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                if self.value(first) == 0 {
                    conflict = Some(ci);
                    break;
                }
                self.assign(first, Some(ci));
                i += 1;
            }
            let rest = std::mem::take(&mut self.watches[l.0 as usize]);
            ws.extend(rest);
            self.watches[l.0 as usize] = ws;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    /// Asserts newly assigned atom literals to the simplex, propagates atoms on the same
    /// variable that the new bound decides, and checks once nothing is left to propagate.
    fn theory(&mut self) -> Result<(), Farkas> {
        while self.thead < self.trail.len() {
            let l = self.trail[self.thead];
            self.thead += 1;
            if let Some((x, a)) = self.atom_of[l.var() as usize].clone() {
                if l.neg() {
                    self.sx.assert_lower(x, Rat::int(a.k + 1), l)?;
                } else {
                    self.sx.assert_upper(x, Rat::int(a.k), l)?;
                }
                // x <= a.k (l positive) decides every x <= k with k >= a.k;
                // x >= a.k + 1 (l negative) refutes every x <= k with k <= a.k.
                let n = self.atoms_on[x].len();
                for i in 0..n {
                    let (v, k) = self.atoms_on[x][i];
                    if self.val[v as usize] != UNDEF {
                        continue;
                    }
                    let implied = if !l.neg() && k >= a.k {
                        Lit::new(v, false)
                    } else if l.neg() && k <= a.k {
                        Lit::new(v, true)
                    } else {
                        continue;
                    };
                    let id = self.fresh_id();
                    self.cert.steps.push(Step::Theory {
                        id,
                        lits: vec![implied, l.not()],
                        mults: vec![1, 1],
                    });
                    let ci = self.add_clause(vec![implied, l.not()], id);
                    self.assign(implied, Some(ci));
                }
            }
        }
        if self.qhead < self.trail.len() {
            return Ok(());
        }
        self.sx.check()?;
        if self.row_prop {
            self.row_propagate();
        }
        Ok(())
    }

    /// Bound propagation along tableau rows: atoms decided by the bounds a row implies.
    fn row_propagate(&mut self) {
        let atoms_on = &self.atoms_on;
        let val = &self.val;
        let wanted = |z: usize| {
            atoms_on.get(z).is_some_and(|a| a.iter().any(|&(v, _)| val[v as usize] == UNDEF))
        };
        let cands = self.sx.implied(32, &wanted);
        for (r, z, upper, b) in cands {
            let n = self.atoms_on[z].len();
            for i in 0..n {
                let (v, k) = self.atoms_on[z][i];
                if self.val[v as usize] != UNDEF {
                    continue;
                }
                // upper z <= b decides z <= k for k >= b; lower z >= b refutes z <= k for k < b.
                let implied = if upper && k >= b {
                    Lit::new(v, false)
                } else if !upper && k < b {
                    Lit::new(v, true)
                } else {
                    continue;
                };
                let (cz, f) = self.sx.explain(r, z, upper);
                let mut agg: Vec<(Lit, Rat)> = vec![(implied.not(), cz)];
                for (l, m) in f {
                    match agg.iter_mut().find(|(x, _)| *x == l) {
                        Some(e) => e.1 = e.1.add(m),
                        None => agg.push((l, m)),
                    }
                }
                let lcm =
                    agg.iter().fold(1i128, |acc, (_, m)| acc / crate::problem::gcd(acc, m.d) * m.d);
                let lits: Vec<Lit> = agg.iter().map(|(l, _)| l.not()).collect();
                let mults: Vec<u128> =
                    agg.iter().map(|(_, m)| (m.n * (lcm / m.d)) as u128).collect();
                let id = self.fresh_id();
                self.cert.steps.push(Step::Theory { id, lits: lits.clone(), mults });
                let ci = self.add_clause(lits, id);
                self.assign(implied, Some(ci));
                self.stats.row_props += 1;
            }
        }
    }

    /// Turns a Farkas explanation into a logged theory clause; returns its index.
    fn theory_clause(&mut self, f: Farkas) -> usize {
        let mut agg: Vec<(Lit, Rat)> = vec![];
        for (l, m) in f {
            if m.is_zero() {
                continue;
            }
            match agg.iter_mut().find(|(x, _)| *x == l) {
                Some(e) => e.1 = e.1.add(m),
                None => agg.push((l, m)),
            }
        }
        let lcm = agg.iter().fold(1i128, |acc, (_, m)| acc / crate::problem::gcd(acc, m.d) * m.d);
        let lits: Vec<Lit> = agg.iter().map(|(l, _)| l.not()).collect();
        let mults: Vec<u128> = agg.iter().map(|(_, m)| (m.n * (lcm / m.d)) as u128).collect();
        let id = self.fresh_id();
        self.cert.steps.push(Step::Theory { id, lits: lits.clone(), mults });
        self.stats.theory_conflicts += 1;
        self.add_clause(lits, id)
    }

    fn cancel_until(&mut self, lvl: usize) {
        if self.trail_lim.len() <= lvl {
            return;
        }
        let lim = self.trail_lim[lvl];
        while self.trail.len() > lim {
            let l = self.trail.pop().unwrap();
            let v = l.var() as usize;
            self.phase[v] = !l.neg();
            self.val[v] = UNDEF;
            self.reason[v] = None;
            if !self.heap.contains(v) {
                self.heap.insert(v, &self.activity);
            }
        }
        self.trail_lim.truncate(lvl);
        self.qhead = self.qhead.min(lim);
        self.thead = self.thead.min(lim);
        self.sx.pop_to(lvl);
    }

    fn bump(&mut self, v: usize) {
        self.activity[v] += self.inc;
        if self.activity[v] > 1e100 {
            for a in &mut self.activity {
                *a *= 1e-100;
            }
            self.inc *= 1e-100;
        }
        self.heap.decrease(v, &self.activity);
    }

    /// 1UIP analysis. Returns (learned clause with the UIP first, hints, backjump level), or
    /// None after logging the empty clause.
    fn analyze(&mut self, confl: usize) -> Option<(Vec<Lit>, Vec<u64>, usize)> {
        let max_lvl = self.clauses[confl]
            .lits
            .iter()
            .map(|l| self.level[l.var() as usize])
            .max()
            .unwrap_or(0) as usize;
        if max_lvl == 0 {
            let c = &self.clauses[confl];
            let mut hints: Vec<u64> =
                c.lits.iter().map(|l| self.unit_id[l.var() as usize]).collect();
            hints.push(c.id);
            let id = self.fresh_id();
            self.cert.steps.push(Step::Rup { id, lits: vec![], hints });
            return None;
        }
        if max_lvl < self.trail_lim.len() {
            self.cancel_until(max_lvl);
        }
        let cur = self.trail_lim.len() as u32;
        let mut seen = vec![false; self.nv];
        let mut learned: Vec<Lit> = vec![Lit(0)];
        let mut zero_units: Vec<u64> = vec![];
        let mut chain: Vec<(usize, u64)> = vec![]; // (trail position, clause id)
        let mut pending = 0;
        let mut ci = confl;
        let mut idx = self.trail.len();
        let conflict_id = self.clauses[confl].id;
        loop {
            let lits = self.clauses[ci].lits.clone();
            for &q in &lits {
                let v = q.var() as usize;
                if seen[v] || self.value(q) == 1 {
                    continue;
                }
                seen[v] = true;
                self.bump(v);
                if self.level[v] == 0 {
                    zero_units.push(self.unit_id[v]);
                } else if self.level[v] == cur {
                    pending += 1;
                } else {
                    learned.push(q);
                }
            }
            // next literal on the trail to resolve
            loop {
                idx -= 1;
                if seen[self.trail[idx].var() as usize] {
                    break;
                }
            }
            let p = self.trail[idx];
            pending -= 1;
            if pending == 0 {
                learned[0] = p.not();
                break;
            }
            ci = self.reason[p.var() as usize].expect("reason");
            chain.push((idx, self.clauses[ci].id));
        }
        chain.sort();
        let mut hints = zero_units;
        hints.extend(chain.into_iter().map(|(_, id)| id));
        hints.push(conflict_id);
        let bt = if learned.len() == 1 {
            0
        } else {
            let mut mi = 1;
            for i in 2..learned.len() {
                if self.level[learned[i].var() as usize] > self.level[learned[mi].var() as usize] {
                    mi = i;
                }
            }
            learned.swap(1, mi);
            self.level[learned[1].var() as usize] as usize
        };
        self.inc *= 1.05;
        Some((learned, hints, bt))
    }

    fn register(&mut self, v: usize, x: usize, a: &Atom) {
        if self.atoms_on.len() <= x {
            self.atoms_on.resize(x + 1, vec![]);
        }
        self.atoms_on[x].push((v as u32, a.k));
    }

    fn atom_var(&mut self, a: Atom) -> u32 {
        if let Some(&v) = self.atom_index.get(&a) {
            return v;
        }
        let v = self.new_var();
        let x = self.sx.var_of(&a);
        self.register(v, x, &a);
        self.atom_of[v] = Some((x, a.clone()));
        self.atom_index.insert(a.clone(), v as u32);
        self.cert.extra_atoms.push(a);
        v as u32
    }

    /// The next decision: walks from the root through gates whose value needs justifying
    /// (a true AND needs every argument, a false AND one false argument) and returns an
    /// unassigned literal to set, or None when the root is justified.
    fn pick(&mut self) -> Option<Lit> {
        self.epoch += 1;
        let ep = self.epoch;
        let mut stack: Vec<Lit> = self.p.roots.clone();
        stack.reverse();
        while let Some(l) = stack.pop() {
            let v = l.var() as usize;
            if self.seen_epoch[v] == ep {
                continue;
            }
            self.seen_epoch[v] = ep;
            if self.val[v] == UNDEF {
                return Some(Lit::new(v as u32, !self.phase[v]));
            }
            if v >= self.p.defs.len() {
                continue;
            }
            let Def::And(args) = &self.p.defs[v] else { continue };
            if self.val[v] == 1 {
                stack.extend(args.iter().copied());
            } else {
                // some argument must be false
                if let Some(&a) = args.iter().find(|&&a| self.value(a) == 0) {
                    stack.push(a);
                } else {
                    let best = args
                        .iter()
                        .filter(|a| self.value(**a) == UNDEF)
                        .max_by(|a, b| {
                            self.activity[a.var() as usize]
                                .total_cmp(&self.activity[b.var() as usize])
                        })
                        .copied();
                    return best.map(Lit::not);
                }
            }
        }
        // branch-and-bound atoms are decided once created
        (self.p.defs.len()..self.nv)
            .find(|&v| self.val[v] == UNDEF)
            .map(|v| Lit::new(v as u32, !self.phase[v]))
    }

    fn pick_vsids(&mut self) -> Option<Lit> {
        while let Some(v) = self.heap.pop(&self.activity) {
            if self.val[v] == UNDEF {
                return Some(Lit::new(v as u32, !self.phase[v]));
            }
        }
        None
    }

    fn run(&mut self, lim: &Limits, start: Instant) -> Answer {
        // input clauses
        for (i, c) in self.p.clauses().into_iter().enumerate() {
            let id = i as u64 + 1;
            self.next_id = id;
            match c.len() {
                0 => unreachable!(),
                1 => {
                    let ci = self.add_clause(c.clone(), id);
                    match self.value(c[0]) {
                        UNDEF => self.assign(c[0], Some(ci)),
                        1 => {}
                        _ => {
                            self.analyze(ci);
                            return Answer::Unsat(std::mem::take(&mut self.cert));
                        }
                    }
                }
                _ => {
                    self.add_clause(c, id);
                }
            }
        }
        let mut tp = 0f64;
        let mut tt = 0f64;
        let prof = std::env::var("LIA_PROF").is_ok();
        loop {
            if prof && self.stats.conflicts % 1000 == 999 {
                eprintln!(
                    "rowprops {} conflicts {} theory_conflicts {} decisions {} prop {tp:.0}ms theory {tt:.0}ms pivots {}",
                    self.stats.row_props,
                    self.stats.conflicts,
                    self.stats.theory_conflicts,
                    self.stats.decisions,
                    self.sx.pivots
                );
            }
            let t0 = Instant::now();
            let pr = self.propagate();
            tp += t0.elapsed().as_secs_f64() * 1e3;
            let t0 = Instant::now();
            let confl = match pr {
                Some(c) => Some(c),
                None => match {
                    let r = self.theory();
                    tt += t0.elapsed().as_secs_f64() * 1e3;
                    r
                } {
                    Ok(()) => None,
                    Err(f) => Some(self.theory_clause(f)),
                },
            };
            if confl.is_none() && (self.qhead < self.trail.len() || self.thead < self.trail.len()) {
                continue;
            }
            if let Some(c) = confl {
                self.stats.conflicts += 1;
                if self.stats.conflicts > lim.max_conflicts
                    || start.elapsed().as_millis() > lim.timeout_ms
                {
                    return Answer::Unknown("limit".into());
                }
                self.restart_left = self.restart_left.saturating_sub(1);
                match self.analyze(c) {
                    None => return Answer::Unsat(std::mem::take(&mut self.cert)),
                    Some((learned, hints, bt)) => {
                        let id = self.fresh_id();
                        self.cert.steps.push(Step::Rup { id, lits: learned.clone(), hints });
                        self.cancel_until(bt);
                        let uip = learned[0];
                        let ci = self.add_clause(learned, id);
                        self.assign(uip, Some(ci));
                    }
                }
                continue;
            }
            if self.restart_left == 0 {
                self.restarts += 1;
                self.restart_left = 100 * luby(self.restarts);
                self.cancel_until(0);
                continue;
            }
            // decide, only on what the root still needs (justification)
            let choice = if self.vsids { self.pick_vsids() } else { self.pick() };
            match choice {
                Some(l) => {
                    self.stats.decisions += 1;
                    self.trail_lim.push(self.trail.len());
                    self.sx.push();
                    self.assign(l, None);
                }
                None => {
                    let Some((x, k)) = self.sx.fractional() else { return Answer::Sat };
                    self.stats.branches += 1;
                    if self.cert.extra_atoms.len() >= lim.max_branches
                        || start.elapsed().as_millis() > lim.timeout_ms
                    {
                        return Answer::Unknown("branch limit".into());
                    }
                    let v = self.atom_var(Atom { lin: vec![(x as u32, 1)], k });
                    self.activity[v as usize] = self.inc * 10.0;
                    self.heap.decrease(v as usize, &self.activity);
                }
            }
        }
    }
}

/// Drops the steps the final empty clause does not depend on.
pub fn trim(cert: &mut Cert) {
    let mut need: std::collections::HashSet<u64> = std::collections::HashSet::new();
    let mut keep = vec![false; cert.steps.len()];
    for (i, s) in cert.steps.iter().enumerate().rev() {
        let (id, hints) = match s {
            Step::Rup { id, lits, hints } => {
                (if lits.is_empty() { u64::MAX } else { *id }, Some(hints))
            }
            Step::Theory { id, .. } => (*id, None),
        };
        if id == u64::MAX || need.contains(&id) {
            keep[i] = true;
            if let Some(h) = hints {
                need.extend(h.iter().copied());
            }
            if id == u64::MAX {
                // only the first empty clause from the end matters
            }
        }
    }
    let mut i = 0;
    cert.steps.retain(|_| {
        i += 1;
        keep[i - 1]
    });
}

pub fn solve(p: &Problem, lim: &Limits) -> (Answer, Stats) {
    let start = Instant::now();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut s = Solver {
            p,
            nv: 0,
            clauses: vec![],
            watches: vec![],
            val: vec![],
            level: vec![],
            reason: vec![],
            unit_id: vec![],
            trail: vec![],
            trail_lim: vec![],
            qhead: 0,
            thead: 0,
            activity: vec![],
            inc: 1.0,
            heap: Heap::default(),
            phase: vec![],
            next_id: 0,
            cert: Cert::default(),
            atom_of: vec![],
            atom_index: HashMap::new(),
            sx: Simplex::new(p.n_int as usize),
            stats: Stats::default(),
            epoch: 0,
            seen_epoch: vec![],
            atoms_on: vec![],
            restarts: 0,
            restart_left: 100,
            vsids: std::env::var("LIA_PICK").is_ok_and(|v| v == "vsids"),
            row_prop: std::env::var("LIA_ROWPROP").map_or(true, |v| v != "0"),
        };
        for _ in 0..p.defs.len() {
            s.new_var();
        }
        for (v, d) in p.defs.iter().enumerate() {
            if let Def::Atom(a) = d {
                let a = p.atoms[*a as usize].clone();
                let x = s.sx.var_of(&a);
                s.register(v, x, &a);
                s.atom_of[v] = Some((x, a.clone()));
                s.atom_index.insert(a, v as u32);
            }
        }
        let ans = s.run(lim, start);
        s.stats.pivots = s.sx.pivots;
        (ans, s.stats)
    }));
    match r {
        Ok(x) => x,
        Err(e) => {
            let msg = e
                .downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| e.downcast_ref::<String>().cloned())
                .unwrap_or_default();
            (Answer::Unknown(format!("panic: {msg}")), Stats::default())
        }
    }
}

/// Max-heap of variables by activity.
#[derive(Default)]
struct Heap {
    heap: Vec<usize>,
    pos: Vec<usize>, // usize::MAX = absent
}

impl Heap {
    fn grow(&mut self, n: usize) {
        self.pos.resize(n, usize::MAX);
    }
    fn contains(&self, v: usize) -> bool {
        self.pos[v] != usize::MAX
    }
    fn insert(&mut self, v: usize, act: &[f64]) {
        if self.contains(v) {
            return;
        }
        self.pos[v] = self.heap.len();
        self.heap.push(v);
        self.up(self.heap.len() - 1, act);
    }
    fn decrease(&mut self, v: usize, act: &[f64]) {
        if self.contains(v) {
            self.up(self.pos[v], act);
        }
    }
    fn pop(&mut self, act: &[f64]) -> Option<usize> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        let last = self.heap.pop().unwrap();
        self.pos[top] = usize::MAX;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.down(0, act);
        }
        Some(top)
    }
    fn up(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        while i > 0 {
            let p = (i - 1) / 2;
            if act[self.heap[p]] >= act[v] {
                break;
            }
            self.heap[i] = self.heap[p];
            self.pos[self.heap[i]] = i;
            i = p;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }
    fn down(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        loop {
            let l = 2 * i + 1;
            if l >= self.heap.len() {
                break;
            }
            let r = l + 1;
            let c =
                if r < self.heap.len() && act[self.heap[r]] > act[self.heap[l]] { r } else { l };
            if act[self.heap[c]] <= act[v] {
                break;
            }
            self.heap[i] = self.heap[c];
            self.pos[self.heap[i]] = i;
            i = c;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }
}
