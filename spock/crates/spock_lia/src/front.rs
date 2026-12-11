//! SMT-LIB2 (the subset `spock prove` emits) to a [`Problem`] over linear integer atoms.
//!
//! The translation is a sound relaxation for UNSAT: every model of the input maps to a model of
//! the output, so an UNSAT output proves the input UNSAT, and a SAT output means "unknown".
//! Arrays are finite maps over the literal keys the query mentions plus a default (the value at
//! one generic point outside those keys); universal hypotheses over `Int` are instantiated at
//! those keys; existentials (and negated universals) are Skolemized; selector values of other
//! constructors and reads at symbolic keys outside the map are fresh. Array disequality on maps
//! that are not known to be constant outside their keys is refused.

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet, HashMap},
    rc::Rc,
};

use crate::{
    problem::{Builder, Lin, Lit, Problem},
    sexp::S,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Int,
    Bool,
    Arr(Rc<Sort>, Rc<Sort>),
    Dt(usize),
}

struct Ctor {
    fields: Vec<(String, Sort)>,
}

struct Dt {
    ctors: Vec<Ctor>,
}

#[derive(Clone)]
enum Val {
    B(Lit),
    I(Lin),
    D { dt: usize, tag: Lin, fields: Rc<Vec<Vec<Val>>> },
    A { key: Rc<Sort>, val: Rc<Sort>, node: Rc<Arr> },
}

/// An array: a finite map over literal keys with a default (`exact` if the array is known to
/// be the default outside the keys), with symbolic stores and ites on top.
enum Arr {
    Base { entries: BTreeMap<i64, Val>, default: Val, exact: Cell<bool> },
    Store(Rc<Arr>, Val, Val),
    Ite(Lit, Rc<Arr>, Rc<Arr>),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Pol {
    Pos,
    Neg,
    Both,
}

impl Pol {
    fn flip(self) -> Pol {
        match self {
            Pol::Pos => Pol::Neg,
            Pol::Neg => Pol::Pos,
            Pol::Both => Pol::Both,
        }
    }
}

enum Bind {
    V(Val),
    T(Rc<Thunk>),
}

struct Thunk {
    e: S,
    env: Env,
    cache: RefCell<HashMap<Pol, Val>>,
}

type Env = Option<Rc<EnvNode>>;

struct EnvNode {
    name: Rc<str>,
    bind: Bind,
    next: Env,
}

fn bind(env: &Env, name: Rc<str>, b: Bind) -> Env {
    Some(Rc::new(EnvNode { name, bind: b, next: env.clone() }))
}

struct FunDef {
    params: Vec<Rc<str>>,
    body: S,
}

type R<T> = Result<T, String>;

struct Pending {
    b: Lit,
    forall: bool,
    bs: Vec<(Rc<str>, Sort)>,
    body: S,
    env: Env,
    pol: Pol,
    done: BTreeSet<Vec<Lin>>,
}

pub struct Front {
    pub b: Builder,
    dts: Vec<Dt>,
    dt_by_name: HashMap<String, usize>,
    ctor: HashMap<String, (usize, usize)>,
    sel: HashMap<String, (usize, usize, usize)>,
    funs: HashMap<String, Rc<FunDef>>,
    consts: HashMap<String, Val>,
    keys: BTreeSet<i64>,
    defs: Vec<Lit>,
    asserts: Vec<Lit>,
    divmemo: HashMap<(Lin, i128), (Lin, Lin)>,
    selmemo: HashMap<(usize, usize, Lin), (Rc<Arr>, Val)>,
    pub approx: BTreeSet<&'static str>,
    depth: u32,
    pending: Vec<Pending>,
    used: std::collections::HashSet<String>,
    symkeys: Vec<Lin>,
    symkey_set: BTreeSet<Vec<(u32, i128)>>,
}

fn int_lit(e: &S) -> Option<i128> {
    match e {
        S::Atom(a) => a.parse().ok(),
        S::List(l) if l.len() == 2 && l[0].atom() == Some("-") => int_lit(&l[1]).map(|v| -v),
        _ => None,
    }
}

fn collect_keys(e: &S, keys: &mut BTreeSet<i64>) {
    if let S::List(l) = e {
        if matches!(l.first().and_then(S::atom), Some("select" | "store")) && l.len() >= 3 {
            if let Some(k) = int_lit(&l[2]) {
                keys.insert(k as i64);
            }
        }
        for x in l.iter() {
            collect_keys(x, keys);
        }
    }
}

impl Front {
    /// Translates one query (commands up to its first `check-sat`).
    pub fn translate(cmds: &[S]) -> R<(Problem, BTreeSet<&'static str>)> {
        let mut f = Front {
            b: Builder::new(),
            dts: vec![],
            dt_by_name: HashMap::new(),
            ctor: HashMap::new(),
            sel: HashMap::new(),
            funs: HashMap::new(),
            consts: HashMap::new(),
            keys: BTreeSet::new(),
            defs: vec![],
            asserts: vec![],
            divmemo: HashMap::new(),
            selmemo: HashMap::new(),
            approx: BTreeSet::new(),
            depth: 0,
            pending: vec![],
            used: Default::default(),
            symkeys: vec![],
            symkey_set: BTreeSet::new(),
        };
        for c in cmds {
            collect_keys(c, &mut f.keys);
        }
        for c in cmds {
            let l = c.list().ok_or("command is not a list")?;
            let head = l.first().and_then(S::atom).ok_or("command without head")?;
            match head {
                "set-option" | "set-logic" | "set-info" | "get-model" | "get-value" | "echo"
                | "reset" | "exit" | "get-info" => {}
                "declare-datatypes" => f.declare_datatypes(&l[1], &l[2])?,
                "declare-const" => {
                    let s = f.sort(&l[2])?;
                    let v = f.fresh(&s)?;
                    f.consts.insert(l[1].atom().ok_or("bad const")?.into(), v);
                }
                "declare-fun" => {
                    if !l[2].list().is_some_and(|a| a.is_empty()) {
                        return Err("declare-fun with arguments".into());
                    }
                    let s = f.sort(&l[3])?;
                    let v = f.fresh(&s)?;
                    f.consts.insert(l[1].atom().ok_or("bad fun")?.into(), v);
                }
                "define-fun" => {
                    let name = l[1].atom().ok_or("bad define-fun")?;
                    let params = l[2]
                        .list()
                        .ok_or("bad params")?
                        .iter()
                        .map(|p| {
                            p.list().and_then(|p| p[0].atom()).map(Rc::from).ok_or("bad param")
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    f.funs.insert(name.into(), Rc::new(FunDef { params, body: l[4].clone() }));
                }
                "assert" => {
                    f.harvest(&l[1], &None)?;
                    let v = f.ev(&l[1], &None, Pol::Pos)?;
                    let Val::B(x) = v else { return Err("assert of non-Bool".into()) };
                    f.asserts.push(x);
                }
                "check-sat" => {
                    f.instantiate()?;
                    let all: Vec<Lit> = f
                        .asserts
                        .iter()
                        .chain(f.defs.iter())
                        .copied()
                        .filter(|&l| l != f.b.tt())
                        .collect();
                    f.b.p.roots = all;
                    return Ok((std::mem::take(&mut f.b.p), f.approx));
                }
                other => return Err(format!("unsupported command {other}")),
            }
        }
        Err("no check-sat".into())
    }

    fn declare_datatypes(&mut self, names: &S, bodies: &S) -> R<()> {
        let names = names.list().ok_or("bad datatypes")?;
        let bodies = bodies.list().ok_or("bad datatypes")?;
        let base = self.dts.len();
        for (i, n) in names.iter().enumerate() {
            let name = n.list().and_then(|n| n[0].atom()).ok_or("bad datatype name")?;
            self.dt_by_name.insert(name.into(), base + i);
            self.dts.push(Dt { ctors: vec![] });
        }
        for (i, body) in bodies.iter().enumerate() {
            let mut ctors = vec![];
            for (ci, c) in body.list().ok_or("bad ctors")?.iter().enumerate() {
                let (cname, fs) = match c {
                    S::Atom(a) => (a.to_string(), &[][..]),
                    S::List(l) => (l[0].atom().ok_or("bad ctor")?.to_string(), &l[1..]),
                };
                let mut fields = vec![];
                for (fi, fl) in fs.iter().enumerate() {
                    let fl = fl.list().ok_or("bad field")?;
                    let fname = fl[0].atom().ok_or("bad field")?.to_string();
                    let s = self.sort(&fl[1])?;
                    self.sel.insert(fname.clone(), (base + i, ci, fi));
                    fields.push((fname, s));
                }
                self.ctor.insert(cname.clone(), (base + i, ci));
                ctors.push(Ctor { fields });
            }
            self.dts[base + i].ctors = ctors;
        }
        Ok(())
    }

    fn sort(&self, s: &S) -> R<Sort> {
        match s {
            S::Atom(a) => match &**a {
                "Int" => Ok(Sort::Int),
                "Bool" => Ok(Sort::Bool),
                n => {
                    self.dt_by_name.get(n).map(|&d| Sort::Dt(d)).ok_or(format!("unknown sort {n}"))
                }
            },
            S::List(l) if l.len() == 3 && l[0].atom() == Some("Array") => {
                Ok(Sort::Arr(Rc::new(self.sort(&l[1])?), Rc::new(self.sort(&l[2])?)))
            }
            _ => Err(format!("unsupported sort {s}")),
        }
    }

    /// The literal keys of a key sort, or None if the sort is not finite-keyed.
    fn keys_of(&self, s: &Sort) -> R<Vec<i64>> {
        match s {
            Sort::Int => Ok(self.keys.iter().copied().collect()),
            Sort::Bool => Ok(vec![0, 1]),
            Sort::Dt(d) if self.dts[*d].ctors.iter().all(|c| c.fields.is_empty()) => {
                Ok((0..self.dts[*d].ctors.len() as i64).collect())
            }
            _ => Err("array key sort is not Int, Bool or an enumeration".into()),
        }
    }

    fn key_lit(&self, k: &Val) -> Option<i64> {
        match k {
            Val::I(l) => l.as_const().map(|c| c as i64),
            Val::B(b) => {
                if *b == self.b.tt() {
                    Some(1)
                } else if *b == self.b.ff() {
                    Some(0)
                } else {
                    None
                }
            }
            Val::D { tag, fields, .. } if fields.iter().all(|f| f.is_empty()) => {
                tag.as_const().map(|c| c as i64)
            }
            _ => None,
        }
    }

    fn key_eq(&mut self, k: &Val, d: i64) -> R<Lit> {
        Ok(match k {
            Val::I(l) => self.b.eq(l, &Lin::konst(d as i128)),
            Val::B(b) => {
                if d == 1 {
                    *b
                } else {
                    b.not()
                }
            }
            Val::D { tag, .. } => self.b.eq(tag, &Lin::konst(d as i128)),
            Val::A { .. } => return Err("array-valued key".into()),
        })
    }

    fn fresh(&mut self, s: &Sort) -> R<Val> {
        self.depth += 1;
        if self.depth > 16 {
            return Err("recursive datatype".into());
        }
        let v = match s {
            Sort::Int => Val::I(Lin::var(self.b.fresh_int())),
            Sort::Bool => Val::B(self.b.fresh_bool()),
            Sort::Dt(d) => {
                let n = self.dts[*d].ctors.len();
                let tag = if n == 1 {
                    Lin::konst(0)
                } else {
                    let t = Lin::var(self.b.fresh_int());
                    let lo = self.b.le(&Lin::konst(0), &t);
                    let hi = self.b.le(&t, &Lin::konst(n as i128 - 1));
                    self.defs.push(lo);
                    self.defs.push(hi);
                    t
                };
                let sorts: Vec<Vec<Sort>> = self.dts[*d]
                    .ctors
                    .iter()
                    .map(|c| c.fields.iter().map(|f| f.1.clone()).collect())
                    .collect();
                let mut fields = vec![];
                for cs in sorts {
                    let mut fv = vec![];
                    for s in cs {
                        fv.push(self.fresh(&s)?);
                    }
                    fields.push(fv);
                }
                Val::D { dt: *d, tag, fields: Rc::new(fields) }
            }
            Sort::Arr(k, v) => {
                let mut entries = BTreeMap::new();
                for key in self.keys_of(k)? {
                    entries.insert(key, self.fresh(v)?);
                }
                let default = self.fresh(v)?;
                let exact = !matches!(**k, Sort::Int);
                Val::A {
                    key: k.clone(),
                    val: v.clone(),
                    node: Rc::new(Arr::Base { entries, default, exact: Cell::new(exact) }),
                }
            }
        };
        self.depth -= 1;
        Ok(v)
    }

    fn ctor_val(&mut self, dt: usize, ci: usize, args: Vec<Val>) -> R<Val> {
        let sorts: Vec<Vec<Sort>> = self.dts[dt]
            .ctors
            .iter()
            .map(|c| c.fields.iter().map(|f| f.1.clone()).collect())
            .collect();
        let mut fields = vec![];
        let mut args = Some(args);
        for (i, cs) in sorts.into_iter().enumerate() {
            if i == ci {
                fields.push(args.take().unwrap());
            } else {
                let mut fv = vec![];
                for s in cs {
                    fv.push(self.fresh(&s)?);
                }
                fields.push(fv);
            }
        }
        Ok(Val::D { dt, tag: Lin::konst(ci as i128), fields: Rc::new(fields) })
    }

    fn ite(&mut self, c: Lit, a: &Val, b: &Val) -> R<Val> {
        if c == self.b.tt() {
            return Ok(a.clone());
        }
        if c == self.b.ff() {
            return Ok(b.clone());
        }
        Ok(match (a, b) {
            (Val::B(x), Val::B(y)) => Val::B(self.b.ite(c, *x, *y)),
            (Val::I(x), Val::I(y)) => {
                if x == y {
                    return Ok(a.clone());
                }
                let v = Lin::var(self.b.fresh_int());
                let ex = self.b.eq(&v, x);
                let ey = self.b.eq(&v, y);
                let d1 = self.b.implies(c, ex);
                let d2 = self.b.implies(c.not(), ey);
                self.defs.push(d1);
                self.defs.push(d2);
                Val::I(v)
            }
            (Val::D { dt, tag: t1, fields: f1 }, Val::D { tag: t2, fields: f2, .. }) => {
                let Val::I(tag) = self.ite(c, &Val::I(t1.clone()), &Val::I(t2.clone()))? else {
                    unreachable!()
                };
                let mut fields = vec![];
                for (x, y) in f1.iter().zip(f2.iter()) {
                    let mut fv = vec![];
                    for (p, q) in x.iter().zip(y.iter()) {
                        fv.push(self.ite(c, p, q)?);
                    }
                    fields.push(fv);
                }
                Val::D { dt: *dt, tag, fields: Rc::new(fields) }
            }
            (Val::A { key, val, node: n1 }, Val::A { node: n2, .. }) => {
                if Rc::ptr_eq(n1, n2) {
                    return Ok(a.clone());
                }
                Val::A {
                    key: key.clone(),
                    val: val.clone(),
                    node: Rc::new(Arr::Ite(c, n1.clone(), n2.clone())),
                }
            }
            _ => return Err("ite branches of different sorts".into()),
        })
    }

    fn eq(&mut self, x: &Val, y: &Val, pol: Pol) -> R<Lit> {
        Ok(match (x, y) {
            (Val::B(a), Val::B(b)) => self.b.iff(*a, *b),
            (Val::I(a), Val::I(b)) => self.b.eq(a, b),
            (Val::D { tag: t1, fields: f1, .. }, Val::D { tag: t2, fields: f2, .. }) => {
                let mut parts = vec![self.b.eq(t1, t2)];
                let n = f1.len();
                for (i, (a, b)) in f1.iter().zip(f2.iter()).enumerate() {
                    if a.is_empty() {
                        continue;
                    }
                    let mut fe = vec![];
                    for (p, q) in a.iter().zip(b.iter()) {
                        fe.push(self.eq(p, q, pol)?);
                    }
                    let all = self.b.and(fe);
                    if n == 1 {
                        parts.push(all);
                    } else {
                        let is = self.b.eq(t1, &Lin::konst(i as i128));
                        parts.push(self.b.implies(is, all));
                    }
                }
                self.b.and(parts)
            }
            (Val::A { key, node: n1, .. }, Val::A { node: n2, .. }) => {
                if Rc::ptr_eq(n1, n2) {
                    return Ok(self.b.tt());
                }
                let key = key.clone();
                match pol {
                    Pol::Neg => {
                        // a != b  <=>  exists k. a[k] != b[k]
                        let k = self.fresh(&key)?;
                        let x = self.select(x, &k)?;
                        let y = self.select(y, &k)?;
                        self.eq(&x, &y, pol)?
                    }
                    Pol::Pos | Pol::Both => {
                        if pol == Pol::Both && !(self.exact(n1) && self.exact(n2)) {
                            return Err("array equality under both polarities".into());
                        }
                        // instantiate forall k. a[k] = b[k] at the literal keys, the symbolic
                        // store keys, and (Int keys) one generic point: the defaults.
                        let mut parts = vec![];
                        for d in self.keys_of(&key)? {
                            let kv = self.key_val(&key, d);
                            let p = self.select(x, &kv)?;
                            let q = self.select(y, &kv)?;
                            parts.push(self.eq(&p, &q, pol)?);
                        }
                        let mut sk = vec![];
                        store_keys(n1, &mut sk);
                        store_keys(n2, &mut sk);
                        for kv in sk {
                            let p = self.select(x, &kv)?;
                            let q = self.select(y, &kv)?;
                            parts.push(self.eq(&p, &q, pol)?);
                        }
                        if matches!(*key, Sort::Int) {
                            let p = self.default(n1)?;
                            let q = self.default(n2)?;
                            parts.push(self.eq(&p, &q, pol)?);
                        }
                        self.b.and(parts)
                    }
                }
            }
            _ => return Err("= on different sorts".into()),
        })
    }

    /// Top-level conjuncts `x = y` where y is known constant outside its keys make x so too.
    fn harvest(&mut self, e: &S, env: &Env) -> R<()> {
        let S::List(l) = e else { return Ok(()) };
        let Some(head) = l[0].atom() else { return Ok(()) };
        match head {
            "and" => {
                for a in &l[1..] {
                    self.harvest(a, env)?;
                }
            }
            "!" => self.harvest(&l[1], env)?,
            "let" => {
                let mut e2 = env.clone();
                for b in l[1].list().ok_or("bad let")? {
                    let b = b.list().ok_or("bad let")?;
                    let t = Thunk {
                        e: b[1].clone(),
                        env: env.clone(),
                        cache: RefCell::new(HashMap::new()),
                    };
                    e2 = bind(&e2, Rc::from(b[0].atom().ok_or("bad let")?), Bind::T(Rc::new(t)));
                }
                self.harvest(&l[2], &e2)?;
            }
            "=" if l.len() == 3 => {
                // solve-eqs: a top-level `c = e` for a declared constant not yet read binds c to e
                for (c, e) in [(&l[1], &l[2]), (&l[2], &l[1])] {
                    if let Some(name) = c.atom() {
                        if self.consts.contains_key(name)
                            && !self.used.contains(name)
                            && self.lookup_env(name, env).is_none()
                        {
                            self.used.insert(name.to_string());
                            let v = self.ev(e, env, Pol::Both)?;
                            self.consts.insert(name.to_string(), v);
                            return Ok(());
                        }
                    }
                }
                let x = self.ev(&l[1], env, Pol::Both)?;
                let y = self.ev(&l[2], env, Pol::Both)?;
                self.mark(&x, &y);
                self.mark(&y, &x);
            }
            f => {
                if let Some(fd) = self.funs.get(f).cloned() {
                    let mut fenv: Env = None;
                    for (p, a) in fd.params.iter().zip(&l[1..]) {
                        let t = Thunk {
                            e: a.clone(),
                            env: env.clone(),
                            cache: RefCell::new(HashMap::new()),
                        };
                        fenv = bind(&fenv, p.clone(), Bind::T(Rc::new(t)));
                    }
                    self.harvest(&fd.body, &fenv)?;
                }
            }
        }
        Ok(())
    }

    fn mark(&self, x: &Val, y: &Val) {
        match (x, y) {
            (Val::A { node: n, .. }, Val::A { node: m, .. }) => {
                if let Arr::Base { exact, .. } = &**n {
                    if !exact.get() && self.exact(m) {
                        exact.set(true);
                    }
                }
            }
            (Val::D { tag: t1, fields: f1, .. }, Val::D { tag: t2, fields: f2, .. }) => {
                if let (Some(a), Some(b)) = (t1.as_const(), t2.as_const()) {
                    if a == b {
                        for (p, q) in f1[a as usize].iter().zip(f2[a as usize].iter()) {
                            self.mark(p, q);
                        }
                    }
                } else if f1.len() == 1 {
                    for (p, q) in f1[0].iter().zip(f2[0].iter()) {
                        self.mark(p, q);
                    }
                }
            }
            _ => {}
        }
    }

    fn exact(&self, n: &Arr) -> bool {
        match n {
            Arr::Base { exact, .. } => exact.get(),
            Arr::Store(a, _, _) => self.exact(a),
            Arr::Ite(_, a, b) => self.exact(a) && self.exact(b),
        }
    }

    fn default(&mut self, n: &Rc<Arr>) -> R<Val> {
        match &**n {
            Arr::Base { default, .. } => Ok(default.clone()),
            Arr::Store(a, _, _) => self.default(a),
            Arr::Ite(c, a, b) => {
                let x = self.default(a)?;
                let y = self.default(b)?;
                self.ite(*c, &x, &y)
            }
        }
    }

    fn key_val(&self, s: &Sort, d: i64) -> Val {
        match s {
            Sort::Bool => Val::B(if d == 1 { self.b.tt() } else { self.b.ff() }),
            Sort::Dt(dt) => {
                let n = self.dts[*dt].ctors.len();
                Val::D { dt: *dt, tag: Lin::konst(d as i128), fields: Rc::new(vec![vec![]; n]) }
            }
            _ => Val::I(Lin::konst(d as i128)),
        }
    }

    fn key_memo(&self, k: &Val) -> R<Lin> {
        Ok(match k {
            Val::I(l) => l.clone(),
            Val::D { tag, .. } => tag.clone(),
            Val::B(b) => {
                let mut l = Lin::konst(0);
                l.c = b.0 as i128 + (1 << 40);
                l
            }
            Val::A { .. } => return Err("array-valued key".into()),
        })
    }

    fn select(&mut self, a: &Val, k: &Val) -> R<Val> {
        let Val::A { val, node, .. } = a else { return Err("select on non-array".into()) };
        let val = val.clone();
        self.select_node(node, &val, k)
    }

    fn select_node(&mut self, n: &Rc<Arr>, val: &Rc<Sort>, k: &Val) -> R<Val> {
        let memo = (Rc::as_ptr(n) as usize, 0, self.key_memo(k)?);
        if let Some((_, v)) = self.selmemo.get(&memo) {
            return Ok(v.clone());
        }
        if let Val::I(l) = k {
            if l.as_const().is_none() {
                let sig: Vec<(u32, i128)> =
                    l.terms.iter().map(|(&x, &c)| (x, c)).chain([(u32::MAX, l.c)]).collect();
                if self.symkey_set.insert(sig) {
                    self.symkeys.push(l.clone());
                }
            }
        }
        let r = match &**n {
            Arr::Base { entries, default, exact } => {
                if let Some(d) = self.key_lit(k) {
                    entries.get(&d).unwrap_or(default).clone()
                } else {
                    let mut r = if exact.get() {
                        default.clone()
                    } else {
                        self.approx
                            .insert("read at a symbolic key outside the literal keys is fresh");
                        self.fresh(val)?
                    };
                    let es: Vec<(i64, Val)> =
                        entries.iter().map(|(k, v)| (*k, v.clone())).collect();
                    for (d, v) in es.into_iter().rev() {
                        let c = self.key_eq(k, d)?;
                        r = self.ite(c, &v, &r)?;
                    }
                    r
                }
            }
            Arr::Store(a, sk, sv) => {
                let c = self.eq(sk, k, Pol::Both)?;
                if c == self.b.tt() {
                    sv.clone()
                } else {
                    let old = self.select_node(a, val, k)?;
                    self.ite(c, sv, &old)?
                }
            }
            Arr::Ite(c, a, b) => {
                let x = self.select_node(a, val, k)?;
                let y = self.select_node(b, val, k)?;
                self.ite(*c, &x, &y)?
            }
        };
        self.selmemo.insert(memo, (n.clone(), r.clone()));
        Ok(r)
    }

    fn store(&mut self, a: &Val, k: &Val, v: &Val) -> R<Val> {
        let Val::A { key, val, node } = a else { return Err("store on non-array".into()) };
        let node = match (&**node, self.key_lit(k)) {
            (Arr::Base { entries, default, exact }, Some(d)) => {
                let mut e = entries.clone();
                e.insert(d, v.clone());
                Arr::Base { entries: e, default: default.clone(), exact: Cell::new(exact.get()) }
            }
            _ => Arr::Store(node.clone(), k.clone(), v.clone()),
        };
        Ok(Val::A { key: key.clone(), val: val.clone(), node: Rc::new(node) })
    }

    fn lookup_env(&self, name: &str, env: &Env) -> Option<()> {
        let mut cur = env.clone();
        while let Some(n) = cur {
            if &*n.name == name {
                return Some(());
            }
            cur = n.next.clone();
        }
        None
    }

    fn lookup(&mut self, name: &str, env: &Env, pol: Pol) -> R<Option<Val>> {
        let mut cur = env.clone();
        while let Some(n) = cur {
            if &*n.name == name {
                return Ok(Some(match &n.bind {
                    Bind::V(v) => v.clone(),
                    Bind::T(t) => {
                        if let Some(v) = t.cache.borrow().get(&pol) {
                            return Ok(Some(v.clone()));
                        }
                        let v = self.ev(&t.e, &t.env, pol)?;
                        t.cache.borrow_mut().insert(pol, v.clone());
                        v
                    }
                }));
            }
            cur = n.next.clone();
        }
        Ok(None)
    }

    fn bool(&mut self, e: &S, env: &Env, pol: Pol) -> R<Lit> {
        match self.ev(e, env, pol)? {
            Val::B(b) => Ok(b),
            _ => Err(format!("expected Bool: {e}")),
        }
    }

    fn int(&mut self, e: &S, env: &Env) -> R<Lin> {
        match self.ev(e, env, Pol::Both)? {
            Val::I(l) => Ok(l),
            _ => Err(format!("expected Int: {e}")),
        }
    }

    fn apply_fun(&mut self, f: Rc<FunDef>, args: &[S], env: &Env, pol: Pol) -> R<Val> {
        let mut fenv: Env = None;
        for (p, a) in f.params.iter().zip(args) {
            let t = Thunk { e: a.clone(), env: env.clone(), cache: RefCell::new(HashMap::new()) };
            fenv = bind(&fenv, p.clone(), Bind::T(Rc::new(t)));
        }
        self.ev(&f.body, &fenv, pol)
    }

    fn quant(&mut self, forall: bool, binders: &[S], body: &S, env: &Env, pol: Pol) -> R<Val> {
        let mut bs = vec![];
        for b in binders {
            let b = b.list().ok_or("bad binder")?;
            bs.push((Rc::<str>::from(b[0].atom().ok_or("bad binder")?), self.sort(&b[1])?));
        }
        // forall under Pos (or exists under Neg) is instantiated; the dual is Skolemized.
        let instantiate = match (forall, pol) {
            (true, Pol::Pos) | (false, Pol::Neg) => true,
            (true, Pol::Neg) | (false, Pol::Pos) => false,
            (_, Pol::Both) => {
                if bs.iter().all(|(_, s)| !matches!(s, Sort::Int) && self.keys_of(s).is_ok()) {
                    true
                } else {
                    // b <-> Q x. P(x), relaxed: the Skolemized direction and the instantiated
                    // direction as one-way definitions of a fresh b.
                    self.approx.insert("quantifier under both polarities defined one way each");
                    let b = self.b.fresh_bool();
                    let sk = self.quant(
                        forall,
                        binders,
                        body,
                        env,
                        if forall { Pol::Neg } else { Pol::Pos },
                    )?;
                    let inst = self.quant(
                        forall,
                        binders,
                        body,
                        env,
                        if forall { Pol::Pos } else { Pol::Neg },
                    )?;
                    let (Val::B(sk), Val::B(inst)) = (sk, inst) else { unreachable!() };
                    if forall {
                        // b -> instances; not b -> not P(sk)
                        let d1 = self.b.implies(b, inst);
                        let d2 = self.b.implies(b.not(), sk.not());
                        self.defs.extend([d1, d2]);
                    } else {
                        // b -> P(sk); instances -> b
                        let d1 = self.b.implies(b, sk);
                        let d2 = self.b.implies(inst, b);
                        self.defs.extend([d1, d2]);
                    }
                    return Ok(Val::B(b));
                }
            }
        };
        if !instantiate {
            let mut e = env.clone();
            for (n, s) in &bs {
                let v = self.fresh(s)?;
                e = bind(&e, n.clone(), Bind::V(v));
            }
            return self.ev(body, &e, pol);
        }
        if bs.iter().any(|(_, s)| matches!(s, Sort::Int)) && pol != Pol::Both {
            // Deferred: instantiated at check-sat over the literal keys and the symbolic keys
            // the query reads at. b stands for the quantified formula (one way only).
            self.approx
                .insert("universal Int hypotheses instantiated at the literal and symbolic keys");
            let b = self.b.fresh_bool();
            self.pending.push(Pending {
                b,
                forall,
                bs: bs.clone(),
                body: body.clone(),
                env: env.clone(),
                pol,
                done: BTreeSet::new(),
            });
            return Ok(Val::B(b));
        }
        let mut doms: Vec<Vec<Val>> = vec![];
        for (_, s) in &bs {
            let dom = match s {
                Sort::Int => {
                    self.approx.insert("universal Int hypotheses instantiated at the literal keys");
                    self.keys.iter().map(|&k| Val::I(Lin::konst(k as i128))).collect()
                }
                Sort::Bool => vec![Val::B(self.b.tt()), Val::B(self.b.ff())],
                Sort::Dt(d) if self.dts[*d].ctors.iter().all(|c| c.fields.is_empty()) => {
                    let d = *d;
                    let n = self.dts[d].ctors.len();
                    (0..n)
                        .map(|i| Val::D {
                            dt: d,
                            tag: Lin::konst(i as i128),
                            fields: Rc::new(vec![vec![]; n]),
                        })
                        .collect()
                }
                _ => {
                    if pol == Pol::Both {
                        return Err("quantifier over an infinite sort under both polarities".into());
                    }
                    self.approx.insert("universal hypotheses over non-enumerable sorts dropped");
                    return Ok(Val::B(if forall { self.b.tt() } else { self.b.ff() }));
                }
            };
            doms.push(dom);
        }
        let mut parts = vec![];
        let mut idx = vec![0usize; bs.len()];
        if doms.iter().any(|d| d.is_empty()) {
            return Ok(Val::B(if forall { self.b.tt() } else { self.b.ff() }));
        }
        loop {
            let mut e = env.clone();
            for (i, (n, _)) in bs.iter().enumerate() {
                e = bind(&e, n.clone(), Bind::V(doms[i][idx[i]].clone()));
            }
            parts.push(self.bool(body, &e, pol)?);
            let mut i = 0;
            loop {
                if i == idx.len() {
                    let r = if forall { self.b.and(parts) } else { self.b.or(parts) };
                    return Ok(Val::B(r));
                }
                idx[i] += 1;
                if idx[i] < doms[i].len() {
                    break;
                }
                idx[i] = 0;
                i += 1;
            }
        }
    }

    /// Instantiates the deferred quantifiers over the literal keys and the symbolic Int keys,
    /// for a few rounds (instances can read at new keys).
    fn instantiate(&mut self) -> R<()> {
        if std::env::var("LIA_DEBUG").is_ok() {
            eprintln!(
                "pending {} symkeys {:?} keys {:?}",
                self.pending.len(),
                self.symkeys,
                self.keys
            );
        }
        let mut dom: Vec<Lin> = self.keys.iter().map(|&k| Lin::konst(k as i128)).collect();
        dom.extend(self.symkeys.iter().take(64).cloned());
        for _round in 0..1 {
            let mut progress = false;
            let mut i = 0;
            while i < self.pending.len() {
                let (b, forall, bs, body, env, pol) = {
                    let p = &self.pending[i];
                    (p.b, p.forall, p.bs.clone(), p.body.clone(), p.env.clone(), p.pol)
                };
                // tuples over dom for Int binders, all values for finite ones
                let mut doms: Vec<Vec<Val>> = vec![];
                for (_, s) in &bs {
                    doms.push(match s {
                        Sort::Int => dom.iter().map(|l| Val::I(l.clone())).collect(),
                        Sort::Bool => vec![Val::B(self.b.tt()), Val::B(self.b.ff())],
                        Sort::Dt(d) if self.dts[*d].ctors.iter().all(|c| c.fields.is_empty()) => {
                            let n = self.dts[*d].ctors.len();
                            (0..n)
                                .map(|j| Val::D {
                                    dt: *d,
                                    tag: Lin::konst(j as i128),
                                    fields: Rc::new(vec![vec![]; n]),
                                })
                                .collect()
                        }
                        _ => vec![],
                    });
                }
                if doms.iter().any(|d| d.is_empty())
                    || doms.iter().map(|d| d.len()).product::<usize>() > 4096
                {
                    i += 1;
                    continue;
                }
                let mut idx = vec![0usize; bs.len()];
                'tuples: loop {
                    if self.b.p.defs.len() > 2_000_000 {
                        return Err("problem too large".into());
                    }
                    let key: Vec<Lin> = idx
                        .iter()
                        .enumerate()
                        .map(|(j, &k)| match &doms[j][k] {
                            Val::I(l) => l.clone(),
                            Val::B(x) => Lin::konst(x.0 as i128),
                            Val::D { tag, .. } => tag.clone(),
                            _ => Lin::konst(-1),
                        })
                        .collect();
                    if !self.pending[i].done.contains(&key) {
                        self.pending[i].done.insert(key);
                        progress = true;
                        let mut e = env.clone();
                        for (j, (n, _)) in bs.iter().enumerate() {
                            e = bind(&e, n.clone(), Bind::V(doms[j][idx[j]].clone()));
                        }
                        let inst = self.bool(&body, &e, pol)?;
                        let d =
                            if forall { self.b.implies(b, inst) } else { self.b.implies(inst, b) };
                        self.defs.push(d);
                    }
                    let mut j = 0;
                    loop {
                        if j == idx.len() {
                            break 'tuples;
                        }
                        idx[j] += 1;
                        if idx[j] < doms[j].len() {
                            break;
                        }
                        idx[j] = 0;
                        j += 1;
                    }
                }
                i += 1;
            }
            if !progress {
                break;
            }
        }
        Ok(())
    }

    fn divmod(&mut self, a: &Lin, b: i128) -> R<(Lin, Lin)> {
        if b == 0 {
            return Err("division by zero".into());
        }
        if let Some(x) = a.as_const() {
            return Ok((Lin::konst(x.div_euclid(b)), Lin::konst(x.rem_euclid(b))));
        }
        if let Some(r) = self.divmemo.get(&(a.clone(), b)) {
            return Ok(r.clone());
        }
        let q = Lin::var(self.b.fresh_int());
        let r = Lin::var(self.b.fresh_int());
        let e = self.b.eq(a, &q.scale(b).add(&r, 1));
        let lo = self.b.le(&Lin::konst(0), &r);
        let hi = self.b.le(&r, &Lin::konst(b.abs() - 1));
        self.defs.extend([e, lo, hi]);
        self.divmemo.insert((a.clone(), b), (q.clone(), r.clone()));
        Ok((q, r))
    }

    fn ev(&mut self, e: &S, env: &Env, pol: Pol) -> R<Val> {
        match e {
            S::Atom(a) => {
                if let Some(v) = self.lookup(a, env, pol)? {
                    return Ok(v);
                }
                if let Ok(n) = a.parse::<i128>() {
                    return Ok(Val::I(Lin::konst(n)));
                }
                match &**a {
                    "true" => return Ok(Val::B(self.b.tt())),
                    "false" => return Ok(Val::B(self.b.ff())),
                    _ => {}
                }
                if let Some(v) = self.consts.get(&**a) {
                    let v = v.clone();
                    if !self.used.contains(&**a) {
                        self.used.insert(a.to_string());
                    }
                    return Ok(v);
                }
                if let Some(f) = self.funs.get(&**a).cloned() {
                    return self.apply_fun(f, &[], env, pol);
                }
                if let Some(&(dt, ci)) = self.ctor.get(&**a) {
                    return self.ctor_val(dt, ci, vec![]);
                }
                Err(format!("unknown symbol {a}"))
            }
            S::List(l) => {
                let args = &l[1..];
                // ((as const (Array K V)) v) and ((_ is C) x)
                if let S::List(h) = &l[0] {
                    if h.len() == 3 && h[0].atom() == Some("as") && h[1].atom() == Some("const") {
                        let Sort::Arr(k, v) = self.sort(&h[2])? else {
                            return Err("as const non-array".into());
                        };
                        let d = self.ev(&args[0], env, Pol::Both)?;
                        return Ok(Val::A {
                            key: k,
                            val: v,
                            node: Rc::new(Arr::Base {
                                entries: BTreeMap::new(),
                                default: d,
                                exact: Cell::new(true),
                            }),
                        });
                    }
                    if h.len() == 3 && h[0].atom() == Some("_") && h[1].atom() == Some("is") {
                        let c = h[2].atom().ok_or("bad tester")?;
                        let &(_, ci) = self.ctor.get(c).ok_or(format!("unknown ctor {c}"))?;
                        let Val::D { tag, .. } = self.ev(&args[0], env, Pol::Both)? else {
                            return Err("tester on non-datatype".into());
                        };
                        return Ok(Val::B(self.b.eq(&tag, &Lin::konst(ci as i128))));
                    }
                    return Err(format!("unsupported head {}", l[0]));
                }
                let head = l[0].atom().unwrap();
                match head {
                    "let" => {
                        let mut e2 = env.clone();
                        for b in l[1].list().ok_or("bad let")? {
                            let b = b.list().ok_or("bad let")?;
                            let t = Thunk {
                                e: b[1].clone(),
                                env: env.clone(),
                                cache: RefCell::new(HashMap::new()),
                            };
                            e2 = bind(
                                &e2,
                                Rc::from(b[0].atom().ok_or("bad let")?),
                                Bind::T(Rc::new(t)),
                            );
                        }
                        self.ev(&l[2], &e2, pol)
                    }
                    "!" => self.ev(&l[1], env, pol),
                    "forall" | "exists" => self.quant(
                        head == "forall",
                        l[1].list().ok_or("bad quant")?,
                        &l[2],
                        env,
                        pol,
                    ),
                    "and" | "or" => {
                        let mut xs = vec![];
                        for a in args {
                            xs.push(self.bool(a, env, pol)?);
                        }
                        Ok(Val::B(if head == "and" { self.b.and(xs) } else { self.b.or(xs) }))
                    }
                    "not" => Ok(Val::B(self.bool(&args[0], env, pol.flip())?.not())),
                    "=>" => {
                        let mut r = self.bool(&args[args.len() - 1], env, pol)?;
                        for a in args[..args.len() - 1].iter().rev() {
                            let x = self.bool(a, env, pol.flip())?;
                            r = self.b.implies(x, r);
                        }
                        Ok(Val::B(r))
                    }
                    "xor" => {
                        let a = self.bool(&args[0], env, Pol::Both)?;
                        let b = self.bool(&args[1], env, Pol::Both)?;
                        Ok(Val::B(self.b.iff(a, b).not()))
                    }
                    "ite" => {
                        let c = self.bool(&args[0], env, Pol::Both)?;
                        if c == self.b.tt() {
                            return self.ev(&args[1], env, pol);
                        }
                        if c == self.b.ff() {
                            return self.ev(&args[2], env, pol);
                        }
                        let a = self.ev(&args[1], env, pol)?;
                        let b = self.ev(&args[2], env, pol)?;
                        self.ite(c, &a, &b)
                    }
                    "=" | "distinct" => {
                        let mut vs = vec![];
                        for a in args {
                            vs.push(self.ev(a, env, Pol::Both)?);
                        }
                        let mut parts = vec![];
                        if head == "=" {
                            for w in vs.windows(2) {
                                parts.push(self.eq(&w[0], &w[1], pol)?);
                            }
                            Ok(Val::B(self.b.and(parts)))
                        } else {
                            for i in 0..vs.len() {
                                for j in i + 1..vs.len() {
                                    let x = self.eq(&vs[i], &vs[j], pol.flip())?;
                                    parts.push(x.not());
                                }
                            }
                            Ok(Val::B(self.b.and(parts)))
                        }
                    }
                    "<=" | "<" | ">=" | ">" => {
                        let mut vs = vec![];
                        for a in args {
                            vs.push(self.int(a, env)?);
                        }
                        let mut parts = vec![];
                        for w in vs.windows(2) {
                            let (a, b) = (&w[0], &w[1]);
                            parts.push(match head {
                                "<=" => self.b.le(a, b),
                                "<" => self.b.le(&a.add(&Lin::konst(1), 1), b),
                                ">=" => self.b.le(b, a),
                                _ => self.b.le(&b.add(&Lin::konst(1), 1), a),
                            });
                        }
                        Ok(Val::B(self.b.and(parts)))
                    }
                    "+" => {
                        let mut r = Lin::konst(0);
                        for a in args {
                            r = r.add(&self.int(a, env)?, 1);
                        }
                        Ok(Val::I(r))
                    }
                    "-" => {
                        let first = self.int(&args[0], env)?;
                        if args.len() == 1 {
                            return Ok(Val::I(first.scale(-1)));
                        }
                        let mut r = first;
                        for a in &args[1..] {
                            r = r.add(&self.int(a, env)?, -1);
                        }
                        Ok(Val::I(r))
                    }
                    "*" => {
                        let mut r = Lin::konst(1);
                        for a in args {
                            let x = self.int(a, env)?;
                            r = if let Some(c) = x.as_const() {
                                r.scale(c)
                            } else if let Some(c) = r.as_const() {
                                x.scale(c)
                            } else {
                                return Err("nonlinear multiplication".into());
                            };
                        }
                        Ok(Val::I(r))
                    }
                    "div" | "mod" => {
                        let a = self.int(&args[0], env)?;
                        let b = self.int(&args[1], env)?;
                        let b = b.as_const().ok_or("division by a non-constant")?;
                        let (q, r) = self.divmod(&a, b)?;
                        Ok(Val::I(if head == "div" { q } else { r }))
                    }
                    "abs" => {
                        let a = self.int(&args[0], env)?;
                        let c = self.b.le(&Lin::konst(0), &a);
                        self.ite(c, &Val::I(a.clone()), &Val::I(a.scale(-1)))
                    }
                    "select" => {
                        let a = self.ev(&args[0], env, Pol::Both)?;
                        let k = self.ev(&args[1], env, Pol::Both)?;
                        self.select(&a, &k)
                    }
                    "store" => {
                        let a = self.ev(&args[0], env, Pol::Both)?;
                        let k = self.ev(&args[1], env, Pol::Both)?;
                        let v = self.ev(&args[2], env, Pol::Both)?;
                        self.store(&a, &k, &v)
                    }
                    _ => {
                        if let Some(f) = self.funs.get(head).cloned() {
                            return self.apply_fun(f, args, env, pol);
                        }
                        if let Some(&(dt, ci)) = self.ctor.get(head) {
                            let mut vs = vec![];
                            for a in args {
                                vs.push(self.ev(a, env, Pol::Both)?);
                            }
                            return self.ctor_val(dt, ci, vs);
                        }
                        if let Some(&(_, ci, fi)) = self.sel.get(head) {
                            let Val::D { fields, .. } = self.ev(&args[0], env, Pol::Both)? else {
                                return Err("selector on non-datatype".into());
                            };
                            return Ok(fields[ci][fi].clone());
                        }
                        Err(format!("unsupported function {head}"))
                    }
                }
            }
        }
    }
}

fn store_keys(n: &Arr, out: &mut Vec<Val>) {
    match n {
        Arr::Base { .. } => {}
        Arr::Store(a, k, _) => {
            out.push(k.clone());
            store_keys(a, out);
        }
        Arr::Ite(_, a, b) => {
            store_keys(a, out);
            store_keys(b, out);
        }
    }
}
