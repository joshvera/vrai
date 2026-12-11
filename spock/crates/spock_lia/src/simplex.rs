//! Incremental bounded simplex (Dutertre and de Moura, CAV 2006) with Farkas explanations.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::{
    problem::{Atom, Lit},
    rat::Rat,
};

#[derive(Debug, Clone, Copy)]
struct Bound {
    val: Rat,
    lit: Lit,
}

/// A conflict: reason literals (all currently true) with nonnegative multipliers.
pub type Farkas = Vec<(Lit, Rat)>;

pub struct Simplex {
    pub n_int: usize,
    rows: Vec<BTreeMap<usize, Rat>>,
    row_var: Vec<usize>,
    row_of: Vec<Option<usize>>,
    cols: Vec<BTreeSet<usize>>,
    beta: Vec<Rat>,
    lo: Vec<Option<Bound>>,
    hi: Vec<Option<Bound>>,
    trail: Vec<(usize, Option<Bound>, Option<Bound>)>,
    marks: Vec<usize>,
    slack_of: HashMap<Vec<(u32, i128)>, usize>,
    /// Basic variables that may violate a bound (every violated one is here).
    dirty: BTreeSet<usize>,
    changed: Vec<usize>,
    pub pivots: u64,
}

impl Simplex {
    pub fn new(n_int: usize) -> Simplex {
        Simplex {
            n_int,
            rows: vec![],
            row_var: vec![],
            row_of: vec![None; n_int],
            cols: vec![BTreeSet::new(); n_int],
            beta: vec![Rat::ZERO; n_int],
            lo: vec![None; n_int],
            hi: vec![None; n_int],
            trail: vec![],
            marks: vec![],
            slack_of: HashMap::new(),
            dirty: BTreeSet::new(),
            changed: vec![],
            pivots: 0,
        }
    }

    fn new_var(&mut self) -> usize {
        self.row_of.push(None);
        self.cols.push(BTreeSet::new());
        self.beta.push(Rat::ZERO);
        self.lo.push(None);
        self.hi.push(None);
        self.row_of.len() - 1
    }

    /// The simplex variable whose bounds an atom's literals set.
    pub fn var_of(&mut self, a: &Atom) -> usize {
        if a.lin.len() == 1 && a.lin[0].1 == 1 {
            return a.lin[0].0 as usize;
        }
        if let Some(&s) = self.slack_of.get(&a.lin) {
            return s;
        }
        let s = self.new_var();
        // s = sum c x, expressed over the current nonbasic variables.
        let mut row: BTreeMap<usize, Rat> = BTreeMap::new();
        let mut val = Rat::ZERO;
        for &(x, c) in &a.lin {
            let x = x as usize;
            let c = Rat::int(c);
            val = val.add(c.mul(self.beta[x]));
            match self.row_of[x] {
                None => add_to(&mut row, x, c),
                Some(r) => {
                    for (&y, &d) in &self.rows[r] {
                        add_to(&mut row, y, c.mul(d));
                    }
                }
            }
        }
        let r = self.rows.len();
        for &y in row.keys() {
            self.cols[y].insert(r);
        }
        self.rows.push(row);
        self.row_var.push(s);
        self.row_of[s] = Some(r);
        self.beta[s] = val;
        self.slack_of.insert(a.lin.clone(), s);
        s
    }

    pub fn push(&mut self) {
        self.marks.push(self.trail.len());
    }

    pub fn clear_changed(&mut self) {
        self.changed.clear();
    }

    pub fn pop_to(&mut self, level: usize) {
        while self.marks.len() > level {
            let m = self.marks.pop().unwrap();
            while self.trail.len() > m {
                let (x, l, h) = self.trail.pop().unwrap();
                self.lo[x] = l;
                self.hi[x] = h;
            }
        }
    }

    fn save(&mut self, x: usize) {
        self.trail.push((x, self.lo[x], self.hi[x]));
        self.changed.push(x);
    }

    /// Bounds the rows imply after the bounds asserted since the last call: (row, var, upper?,
    /// integer bound). Rows longer than `max_len` are skipped.
    pub fn implied(
        &mut self,
        max_len: usize,
        wanted: &dyn Fn(usize) -> bool,
    ) -> Vec<(usize, usize, bool, i128)> {
        let mut rows: BTreeSet<usize> = BTreeSet::new();
        for y in std::mem::take(&mut self.changed) {
            match self.row_of[y] {
                Some(r) => {
                    rows.insert(r);
                }
                None => rows.extend(self.cols[y].iter().copied()),
            }
        }
        let mut out = vec![];
        for r in rows {
            if self.rows[r].len() + 1 > max_len {
                continue;
            }
            let xi = self.row_var[r];
            let mut terms: Vec<(usize, Rat)> = vec![(xi, Rat::ONE.neg())];
            terms.extend(self.rows[r].iter().map(|(&y, &c)| (y, c)));
            if !terms.iter().any(|&(z, _)| wanted(z)) {
                continue;
            }
            // t = +1: lower bounds of c_w w; t = -1: upper bounds of c_w w.
            for t in [1i8, -1] {
                let mut sum = Rat::ZERO;
                let mut missing = 0;
                let mut miss_var = usize::MAX;
                let part = |s: &Simplex, w: usize, c: Rat| -> Option<Rat> {
                    let use_lo = (c.n > 0) == (t == 1);
                    let b = if use_lo { s.lo[w] } else { s.hi[w] };
                    b.map(|b| c.mul(b.val))
                };
                for &(w, c) in &terms {
                    match part(self, w, c) {
                        Some(v) => sum = sum.add(v),
                        None => {
                            missing += 1;
                            miss_var = w;
                        }
                    }
                }
                if missing > 1 {
                    continue;
                }
                for &(z, cz) in &terms {
                    if missing == 1 && z != miss_var {
                        continue;
                    }
                    if !wanted(z) {
                        continue;
                    }
                    let others =
                        if missing == 1 { sum } else { sum.sub(part(self, z, cz).unwrap()) };
                    // t = 1: sum_{w != z} c_w w >= others, so c_z z <= -others.
                    // t = -1: sum_{w != z} c_w w <= others, so c_z z >= -others.
                    let v = others.neg().div(cz);
                    let upper = (t == 1) == (cz.n > 0);
                    let ib = if upper { v.floor() } else { -(v.neg().floor()) };
                    out.push((r, z, upper, ib));
                }
            }
        }
        out
    }

    /// The bound literals (with multipliers |c_w|) behind an implied bound, and |c_z|.
    pub fn explain(&self, r: usize, z: usize, upper: bool) -> (Rat, Farkas) {
        let xi = self.row_var[r];
        let mut terms: Vec<(usize, Rat)> = vec![(xi, Rat::ONE.neg())];
        terms.extend(self.rows[r].iter().map(|(&y, &c)| (y, c)));
        let cz = terms.iter().find(|t| t.0 == z).unwrap().1;
        let t1 = upper == (cz.n > 0);
        let mut f = vec![];
        for &(w, c) in &terms {
            if w == z {
                continue;
            }
            let use_lo = (c.n > 0) == t1;
            let b = if use_lo { self.lo[w] } else { self.hi[w] }.unwrap();
            f.push((b.lit, if c.n > 0 { c } else { c.neg() }));
        }
        (if cz.n > 0 { cz } else { cz.neg() }, f)
    }

    fn update(&mut self, x: usize, v: Rat) {
        let delta = v.sub(self.beta[x]);
        let rs: Vec<usize> = self.cols[x].iter().copied().collect();
        for r in rs {
            let a = self.rows[r][&x];
            let b = self.row_var[r];
            self.beta[b] = self.beta[b].add(a.mul(delta));
            self.dirty.insert(b);
        }
        self.beta[x] = v;
    }

    pub fn assert_upper(&mut self, x: usize, c: Rat, lit: Lit) -> Result<(), Farkas> {
        if self.hi[x].is_some_and(|h| h.val <= c) {
            return Ok(());
        }
        if let Some(l) = self.lo[x] {
            if l.val > c {
                return Err(vec![(lit, Rat::ONE), (l.lit, Rat::ONE)]);
            }
        }
        self.save(x);
        self.hi[x] = Some(Bound { val: c, lit });
        if self.row_of[x].is_none() {
            if self.beta[x] > c {
                self.update(x, c);
            }
        } else {
            self.dirty.insert(x);
        }
        Ok(())
    }

    pub fn assert_lower(&mut self, x: usize, c: Rat, lit: Lit) -> Result<(), Farkas> {
        if self.lo[x].is_some_and(|l| l.val >= c) {
            return Ok(());
        }
        if let Some(h) = self.hi[x] {
            if h.val < c {
                return Err(vec![(lit, Rat::ONE), (h.lit, Rat::ONE)]);
            }
        }
        self.save(x);
        self.lo[x] = Some(Bound { val: c, lit });
        if self.row_of[x].is_none() {
            if self.beta[x] < c {
                self.update(x, c);
            }
        } else {
            self.dirty.insert(x);
        }
        Ok(())
    }

    fn pivot(&mut self, r: usize, xj: usize) {
        self.pivots += 1;
        let xi = self.row_var[r];
        let mut row = std::mem::take(&mut self.rows[r]);
        let a = row.remove(&xj).unwrap();
        for &y in row.keys() {
            self.cols[y].remove(&r);
        }
        self.cols[xj].remove(&r);
        // xi = a xj + rest  =>  xj = (1/a) xi - (1/a) rest
        let inv = Rat::ONE.div(a);
        let mut new: BTreeMap<usize, Rat> = BTreeMap::new();
        new.insert(xi, inv);
        for (y, c) in row {
            new.insert(y, c.mul(inv).neg());
        }
        let others: Vec<usize> = self.cols[xj].iter().copied().collect();
        for k in others {
            let b = self.rows[k].remove(&xj).unwrap();
            self.cols[xj].remove(&k);
            for (&y, &c) in &new {
                let before = self.rows[k].contains_key(&y);
                add_to(&mut self.rows[k], y, b.mul(c));
                let after = self.rows[k].contains_key(&y);
                if !before && after {
                    self.cols[y].insert(k);
                } else if before && !after {
                    self.cols[y].remove(&k);
                }
            }
        }
        for &y in new.keys() {
            self.cols[y].insert(r);
        }
        self.rows[r] = new;
        self.row_var[r] = xj;
        self.row_of[xj] = Some(r);
        self.row_of[xi] = None;
    }

    fn pivot_and_update(&mut self, r: usize, xj: usize, v: Rat) {
        let xi = self.row_var[r];
        let a = self.rows[r][&xj];
        let theta = v.sub(self.beta[xi]).div(a);
        self.beta[xi] = v;
        self.beta[xj] = self.beta[xj].add(theta);
        let rs: Vec<usize> = self.cols[xj].iter().copied().filter(|&k| k != r).collect();
        for k in rs {
            let b = self.rows[k][&xj];
            let bv = self.row_var[k];
            self.beta[bv] = self.beta[bv].add(b.mul(theta));
            self.dirty.insert(bv);
        }
        self.pivot(r, xj);
        self.dirty.remove(&xi);
        self.dirty.insert(xj);
    }

    /// Restores feasibility or explains why there is none.
    pub fn check(&mut self) -> Result<(), Farkas> {
        loop {
            let mut viol: Option<(usize, usize, bool)> = None;
            while let Some(&x) = self.dirty.first() {
                let Some(r) = self.row_of[x] else {
                    self.dirty.pop_first();
                    continue;
                };
                let b = self.beta[x];
                let low = self.lo[x].is_some_and(|l| b < l.val);
                let high = self.hi[x].is_some_and(|h| b > h.val);
                if low || high {
                    viol = Some((r, x, low));
                    break;
                }
                self.dirty.pop_first();
            }
            let Some((r, xi, low)) = viol else { return Ok(()) };
            let mut pick: Option<usize> = None;
            for (&xj, &a) in &self.rows[r] {
                let pos = a.n > 0;
                let can_up = self.hi[xj].is_none_or(|h| self.beta[xj] < h.val);
                let can_down = self.lo[xj].is_none_or(|l| self.beta[xj] > l.val);
                let ok = if low {
                    (pos && can_up) || (!pos && can_down)
                } else {
                    (pos && can_down) || (!pos && can_up)
                };
                if ok {
                    pick = Some(xj);
                    break;
                }
            }
            match pick {
                Some(xj) => {
                    let v = if low { self.lo[xi].unwrap().val } else { self.hi[xi].unwrap().val };
                    self.pivot_and_update(r, xj, v);
                }
                None => {
                    let mut f: Farkas = vec![];
                    if low {
                        f.push((self.lo[xi].unwrap().lit, Rat::ONE));
                        for (&xj, &a) in &self.rows[r] {
                            if a.n > 0 {
                                f.push((self.hi[xj].unwrap().lit, a));
                            } else {
                                f.push((self.lo[xj].unwrap().lit, a.neg()));
                            }
                        }
                    } else {
                        f.push((self.hi[xi].unwrap().lit, Rat::ONE));
                        for (&xj, &a) in &self.rows[r] {
                            if a.n > 0 {
                                f.push((self.lo[xj].unwrap().lit, a));
                            } else {
                                f.push((self.hi[xj].unwrap().lit, a.neg()));
                            }
                        }
                    }
                    return Err(f);
                }
            }
        }
    }

    /// An integer variable with a fractional value, and its floor.
    pub fn fractional(&self) -> Option<(usize, i128)> {
        (0..self.n_int).find(|&x| !self.beta[x].is_int()).map(|x| (x, self.beta[x].floor()))
    }
}

fn add_to(row: &mut BTreeMap<usize, Rat>, y: usize, c: Rat) {
    let e = row.entry(y).or_insert(Rat::ZERO);
    *e = e.add(c);
    if e.is_zero() {
        row.remove(&y);
    }
}
