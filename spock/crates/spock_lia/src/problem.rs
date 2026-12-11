//! The problem a certificate is about: Boolean variables defined as atoms (linear integer
//! constraints), free Booleans, or AND gates over literals, and a root literal. The Lean checker
//! (`formal/Lia`) reads the same shape and derives the same Tseitin clauses in the same order.

use std::collections::{BTreeMap, HashMap};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Lit(pub u32);

impl Lit {
    pub fn new(var: u32, neg: bool) -> Lit {
        Lit(var * 2 + neg as u32)
    }
    pub fn var(self) -> u32 {
        self.0 / 2
    }
    pub fn neg(self) -> bool {
        self.0 & 1 == 1
    }
    pub fn not(self) -> Lit {
        Lit(self.0 ^ 1)
    }
}

/// `sum c * x <= k` over integer variables, gcd-normalised with a positive leading coefficient.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Atom {
    pub lin: Vec<(u32, i128)>,
    pub k: i128,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Def {
    Free,
    Atom(u32),
    And(Vec<Lit>),
}

#[derive(Debug, Clone, Default)]
pub struct Problem {
    pub n_int: u32,
    pub defs: Vec<Def>,
    pub atoms: Vec<Atom>,
    /// Literals asserted true (unit clauses, after the gate clauses).
    pub roots: Vec<Lit>,
}

impl Problem {
    /// The input clauses, in the order the Lean checker numbers them (from 1).
    pub fn clauses(&self) -> Vec<Vec<Lit>> {
        let mut out = Vec::new();
        for (v, d) in self.defs.iter().enumerate() {
            if let Def::And(args) = d {
                let g = Lit::new(v as u32, false);
                for &a in args {
                    out.push(vec![g.not(), a]);
                }
                let mut c = vec![g];
                c.extend(args.iter().map(|a| a.not()));
                out.push(c);
            }
        }
        for &r in &self.roots {
            out.push(vec![r]);
        }
        out
    }
}

/// A linear integer term `sum c * x + c0`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
pub struct Lin {
    pub terms: BTreeMap<u32, i128>,
    pub c: i128,
}

impl Lin {
    pub fn konst(c: i128) -> Lin {
        Lin { terms: BTreeMap::new(), c }
    }
    pub fn var(x: u32) -> Lin {
        let mut terms = BTreeMap::new();
        terms.insert(x, 1);
        Lin { terms, c: 0 }
    }
    pub fn as_const(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.c)
    }
    pub fn add(&self, o: &Lin, sign: i128) -> Lin {
        let mut r = self.clone();
        for (&x, &c) in &o.terms {
            let e = r.terms.entry(x).or_insert(0);
            *e += sign * c;
            if *e == 0 {
                r.terms.remove(&x);
            }
        }
        r.c += sign * o.c;
        r
    }
    pub fn scale(&self, k: i128) -> Lin {
        if k == 0 {
            return Lin::konst(0);
        }
        Lin { terms: self.terms.iter().map(|(&x, &c)| (x, c * k)).collect(), c: self.c * k }
    }
}

pub fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Hash-consing builder for [`Problem`].
#[derive(Default)]
pub struct Builder {
    pub p: Problem,
    ands: HashMap<Vec<Lit>, Lit>,
    atoms: HashMap<Atom, Lit>,
}

impl Builder {
    pub fn new() -> Builder {
        let mut b = Builder::default();
        b.p.defs.push(Def::And(vec![])); // var 0 = true
        b
    }
    pub fn tt(&self) -> Lit {
        Lit::new(0, false)
    }
    pub fn ff(&self) -> Lit {
        Lit::new(0, true)
    }
    pub fn fresh_bool(&mut self) -> Lit {
        self.p.defs.push(Def::Free);
        Lit::new(self.p.defs.len() as u32 - 1, false)
    }
    pub fn fresh_int(&mut self) -> u32 {
        self.p.n_int += 1;
        self.p.n_int - 1
    }
    pub fn and(&mut self, xs: impl IntoIterator<Item = Lit>) -> Lit {
        let mut v: Vec<Lit> = Vec::new();
        for x in xs {
            if x == self.tt() {
                continue;
            }
            if x == self.ff() {
                return self.ff();
            }
            v.push(x);
        }
        v.sort();
        v.dedup();
        if v.windows(2).any(|w| w[0].var() == w[1].var()) {
            return self.ff();
        }
        match v.len() {
            0 => return self.tt(),
            1 => return v[0],
            _ => {}
        }
        // bounded arity keeps every gate clause short for the checker
        const MAX_ARITY: usize = 8;
        if v.len() > MAX_ARITY {
            let parts: Vec<Lit> = v.chunks(MAX_ARITY).map(|c| self.and(c.to_vec())).collect();
            return self.and(parts);
        }
        if let Some(&l) = self.ands.get(&v) {
            return l;
        }
        self.p.defs.push(Def::And(v.clone()));
        let l = Lit::new(self.p.defs.len() as u32 - 1, false);
        self.ands.insert(v, l);
        l
    }
    pub fn or(&mut self, xs: impl IntoIterator<Item = Lit>) -> Lit {
        let n: Vec<Lit> = xs.into_iter().map(Lit::not).collect();
        self.and(n).not()
    }
    pub fn implies(&mut self, a: Lit, b: Lit) -> Lit {
        self.or([a.not(), b])
    }
    pub fn ite(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        if c == self.tt() || a == b {
            return a;
        }
        if c == self.ff() {
            return b;
        }
        let x = self.and([c, a]);
        let y = self.and([c.not(), b]);
        self.or([x, y])
    }
    pub fn iff(&mut self, a: Lit, b: Lit) -> Lit {
        self.ite(a, b, b.not())
    }
    /// `l <= 0`.
    pub fn le0(&mut self, l: &Lin) -> Lit {
        if l.terms.is_empty() {
            return if l.c <= 0 { self.tt() } else { self.ff() };
        }
        let g = l.terms.values().fold(0, |g, &c| gcd(g, c));
        let k = (-l.c).div_euclid(g);
        let mut lin: Vec<(u32, i128)> = l.terms.iter().map(|(&x, &c)| (x, c / g)).collect();
        // sum lin <= k; flip so that the leading coefficient is positive.
        if lin[0].1 < 0 {
            for t in &mut lin {
                t.1 = -t.1;
            }
            // -sum <= k  <=>  not (sum <= -k - 1)
            return self.atom(Atom { lin, k: -k - 1 }).not();
        }
        self.atom(Atom { lin, k })
    }
    fn atom(&mut self, a: Atom) -> Lit {
        if let Some(&l) = self.atoms.get(&a) {
            return l;
        }
        self.p.atoms.push(a.clone());
        self.p.defs.push(Def::Atom(self.p.atoms.len() as u32 - 1));
        let l = Lit::new(self.p.defs.len() as u32 - 1, false);
        self.atoms.insert(a, l);
        l
    }
    pub fn le(&mut self, a: &Lin, b: &Lin) -> Lit {
        self.le0(&a.add(b, -1))
    }
    pub fn eq(&mut self, a: &Lin, b: &Lin) -> Lit {
        let d = a.add(b, -1);
        let x = self.le0(&d);
        let y = self.le0(&d.scale(-1));
        self.and([x, y])
    }
}
