#!/usr/bin/env python3
"""Seeded generator of small, mostly well-typed spock programs (ci/fuzz).

The programs exercise the constructs the Lean translator, the Lean checker and spock must read
alike: expressions (match with nested constructor and tuple patterns, shadowing, qualified
constructors, guards, or-patterns), statements (let with destructuring patterns, `require let`,
`?`), quantifiers (all/exists over sets and ranges, nested set comprehensions) and records
(struct literals, spread updates, nested records, named-field variants).

Names come from one small pool that deliberately holds constructor names (Wrap, Pair, Leaf),
field names (a, b, n, r), outer locals (x, y) and quantifier names (k). Every collision of a
binder with a constructor, a field, a local or a quantified name is meant.

Every generated value is funnelled into the four fields of `State`, so a wrong value shows as a
different successor state, and invariants over the fields give the verdict comparison something
to decide. The generator knows spock's name rules (a let pattern binds every bare name, a match
arm reads a bare constructor name as the constructor); it is not an oracle. A program spock
rejects is data: the driver compares what each checker says.

usage: gen.py SEED [--without FEATURE...]      (prints the program)
Features: matchbinders (bare binder arms in a match), try, guards, or, quant, nested, spread, qualified, named, require, structpat (patterns
of the struct types R and O; the Lean checker has rejected them, which hides the rest of the program).
"""
import argparse
import random
import sys

FEATURES = ("try", "guards", "or", "quant", "nested", "spread", "qualified", "named", "require", "structpat", "matchbinders")

CTORS = ("Wrap", "Pair", "Leaf", "Solo")
FIELDS = ("a", "b", "n", "r")
LOCALS = ("x", "y", "z", "p", "q", "k")
POOL = (*LOCALS, *FIELDS, *CTORS)
# Names weighted toward the collisions the proofs have met.
WEIGHTED = (*LOCALS, "a", "b", "n", "r", "r", "n", "Wrap", "Wrap", "Pair", "Leaf", "Solo", "Solo", "k", "k")

PRELUDE = """type V = | Wrap(Int) | Pair(Int, Int) | Leaf
type S = | Solo(Int)
type W = | Tag { a: Int, b: Int } | Nil
type E = | Bad(Int)
struct R { a: Int, b: Int }
struct O { r: R, n: Int }
struct State { s0: Int, s1: Int, s2: Int, s3: Int }
fn clamp(x: Int) -> Int { if x < 0 { 0 } else if x > 3 { 3 } else { x } }"""
TRY_PRELUDE = "fn chk(x: Int) -> Result<Int, E> { if x > 2 { Err(Bad(x)) } else { Ok(x) } }"



class Gen:
    def __init__(self, seed, without=()):
        self.rng = random.Random(seed)
        self.on = {f: f not in without for f in FEATURES}
        self.env = {}
        self.guards_ok = True

    # -- small helpers -------------------------------------------------------------------
    def chance(self, p):
        return self.rng.random() < p

    def pick(self, xs):
        return self.rng.choice(xs)

    def lit(self):
        return str(self.pick((0, 1, 2, 3, 1, 2)))

    def name(self, avoid=(), in_match=False):
        """A binder name. In a match arm a constructor name is the constructor, so it
        is avoided there except on purpose (the checkers must agree on the rejection)."""
        for _ in range(20):
            # Often rebind a name already in scope: shadowing is where binders go wrong.
            n = self.pick(sorted(self.env)) if self.env and self.chance(0.4) else self.pick(WEIGHTED)
            if n in avoid:
                continue
            if in_match and n in CTORS and not self.chance(0.03):
                continue
            return n
        return "x"

    def with_env(self, binds):
        saved = dict(self.env)
        for n, t in binds:
            self.env[n] = t
        return saved

    def vars_of(self, ty):
        return [n for n, t in self.env.items() if t == ty]

    # -- expressions ---------------------------------------------------------------------
    def expr(self, ty, d):
        return getattr(self, "e_" + ty.lower())(d)

    def leaf_or(self, ty, d, options):
        vs = self.vars_of(ty)
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        return self.pick(options)(d)

    def e_int(self, d):
        if d <= 0:
            vs = self.vars_of("Int")
            return self.pick(vs) if vs and self.chance(0.6) else self.lit()
        forms = [self.int_var_or_lit, self.int_arith, self.int_arith, self.int_field,
                 self.int_match, self.int_match, self.int_if, self.int_len]
        if self.on["quant"]:
            forms.append(self.int_if_quant)
        return self.pick(forms)(d)

    def int_var_or_lit(self, d):
        vs = self.vars_of("Int")
        return self.pick(vs) if vs and self.chance(0.7) else self.lit()

    def int_arith(self, d):
        return f"({self.e_int(d - 1)} {self.pick(('+', '+', '-'))} {self.e_int(d - 1)})"

    def int_field(self, d):
        which = self.pick(("ra", "rb", "on", "ora", "orb"))
        if which in ("ra", "rb"):
            return f"{self.paren(self.e_r(d - 1))}.{which[1]}"
        if which == "on":
            return f"{self.paren(self.e_o(d - 1))}.n"
        return f"{self.paren(self.e_o(d - 1))}.r.{which[2]}"

    def int_if(self, d):
        return f"if {self.e_bool(d - 1)} {{ {self.e_int(d - 1)} }} else {{ {self.e_int(d - 1)} }}"

    def int_len(self, d):
        return f"{self.paren(self.e_set(d - 1))}.len()"

    def int_if_quant(self, d):
        return f"if {self.e_bool(d - 1)} {{ 1 }} else {{ 0 }}"

    def int_match(self, d):
        scrut = self.pick(("V", "V", "S", "S", "T2", "T2V", "R", "O", "W", "Opt", "Int"))
        return self.match(scrut, "Int", d)

    def paren(self, s):
        return s if s.isidentifier() else f"({s})"

    def match(self, scrut, result, d):
        """A match with a one-line arm each, ending in a catch-all unless an arm is irrefutable."""
        subject = self.paren(self.expr(scrut, d - 1))
        arms = []
        saved = dict(self.env)
        for _ in range(self.pick((1, 2, 2, 3))):
            binds = []
            pat = self.pattern(scrut, binds, 2, in_match=True)
            self.with_env(binds)
            guard = ""
            if self.on["guards"] and self.guards_ok and self.chance(0.3):
                guard = f" if {self.e_bool(d - 1)}"
            arms.append(f"{pat}{guard} => {self.expr(result, d - 1)}")
            self.env = dict(saved)
        arms.append(f"_ => {self.expr(result, d - 1)}")
        self.env = saved
        return f"match {subject} {{ " + ", ".join(arms) + " }"

    def e_bool(self, d):
        if d <= 0:
            return f"{self.e_int(0)} {self.pick(('<', '<=', '==', '!='))} {self.e_int(0)}"
        forms = [lambda d: f"{self.paren(self.e_int(d - 1))} {self.pick(('<', '<=', '==', '!=', '>'))} {self.paren(self.e_int(d - 1))}",
                 lambda d: f"!({self.e_bool(d - 1)})",
                 lambda d: f"({self.e_bool(d - 1)} {self.pick(('&&', '||'))} {self.e_bool(d - 1)})"]
        if self.on["quant"]:
            forms += [self.b_all, self.b_exists, self.b_member, self.b_all, self.b_exists]
        return self.pick(forms)(d)

    def domain(self, d):
        if self.chance(0.5):
            return f"{self.pick((0, 1))}..={self.pick((2, 3))}"
        return self.paren(self.e_set(d - 1))

    def quant(self, kw, d):
        k = self.name()
        dom = self.domain(d)
        saved = self.with_env([(k, "Int")])
        body = self.e_bool(d - 1)
        self.env = saved
        return f"{kw} {k} in {dom} {{ {body} }}"

    def b_all(self, d):
        return self.quant("all", d)

    def b_exists(self, d):
        return self.quant("exists", d)

    def b_member(self, d):
        return f"{self.paren(self.e_int(d - 1))} in {self.paren(self.e_set(d - 1))}"

    def e_set(self, d):
        vs = self.vars_of("Set")
        if vs and (d <= 0 or self.chance(0.3)):
            return self.pick(vs)
        if d <= 0 or not self.on["quant"]:
            return "{" + f"{self.lit()}, {self.e_int(max(d - 1, 0))}" + "}"
        forms = [self.set_lit, self.set_comp, self.set_comp]
        if self.on["nested"]:
            forms += [self.set_nested, self.set_nested, self.set_two]
        return self.pick(forms)(d)

    def set_lit(self, d):
        return "{" + f"{self.e_int(d - 1)}, {self.e_int(d - 1)}" + "}"

    def set_comp(self, d):
        k = self.name()
        dom = self.domain(d)
        saved = self.with_env([(k, "Int")])
        cond = f" if {self.e_bool(d - 1)}" if self.chance(0.6) else ""
        out = self.e_int(d - 1) if self.chance(0.5) else k
        self.env = saved
        return "{ " + f"{out} for {k} in {dom}{cond}" + " }"

    def set_nested(self, d):
        # An inner comprehension as the domain of the outer one, the names free to collide.
        k = self.name()
        inner = self.set_comp(d - 1)
        saved = self.with_env([(k, "Int")])
        cond = f" if {self.e_bool(d - 1)}" if self.chance(0.6) else ""
        out = k if self.chance(0.5) else self.e_int(d - 1)
        self.env = saved
        return "{ " + f"{out} for {k} in {inner}{cond}" + " }"

    def set_two(self, d):
        # Two generators; the second may read the first.
        k = self.name()
        j = self.name(avoid=(k,))
        dom1 = self.domain(d)
        saved = self.with_env([(k, "Int")])
        dom2 = self.domain(d)
        self.with_env([(j, "Int")])
        out = self.e_int(d - 1)
        self.env = saved
        return "{ " + f"{out} for {k} in {dom1}, {j} in {dom2}" + " }"

    def ctor_name(self, base):
        return f"V::{base}" if self.on["qualified"] and self.chance(0.4) else base

    def e_v(self, d):
        vs = self.vars_of("V")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        forms = [lambda d: f"{self.ctor_name('Wrap')}({self.e_int(d - 1)})",
                 lambda d: f"{self.ctor_name('Pair')}({self.e_int(d - 1)}, {self.e_int(d - 1)})",
                 lambda d: self.ctor_name("Leaf")]
        if d > 0:
            forms.append(lambda d: f"if {self.e_bool(d - 1)} {{ {self.e_v(d - 1)} }} else {{ {self.e_v(d - 1)} }}")
        return self.pick(forms)(d)

    def e_s(self, d):
        """The type with one constructor, so a bare constructor name in a let pattern is irrefutable."""
        vs = self.vars_of("S")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        return f"{'S::' if self.on['qualified'] and self.chance(0.4) else ''}Solo({self.e_int(d - 1)})"

    def e_r(self, d):
        vs = self.vars_of("R")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        if self.on["spread"] and vs and self.chance(0.5):
            return f"R {{ ..{self.pick(vs)}, {self.pick(('a', 'b'))}: {self.e_int(d - 1)} }}"
        return f"R {{ a: {self.e_int(d - 1)}, b: {self.e_int(d - 1)} }}"

    def e_o(self, d):
        vs = self.vars_of("O")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        if self.on["spread"] and vs and self.chance(0.5):
            if self.chance(0.5):
                return f"O {{ ..{self.pick(vs)}, n: {self.e_int(d - 1)} }}"
            return f"O {{ ..{self.pick(vs)}, r: {self.e_r(d - 1)} }}"
        return f"O {{ r: {self.e_r(d - 1)}, n: {self.e_int(d - 1)} }}"

    def e_w(self, d):
        vs = self.vars_of("W")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        if not self.on["named"] or self.chance(0.2):
            return "Nil"
        tag = "W::Tag" if self.on["qualified"] and self.chance(0.4) else "Tag"
        return f"{tag} {{ a: {self.e_int(d - 1)}, b: {self.e_int(d - 1)} }}"

    def e_t2(self, d):
        vs = self.vars_of("T2")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        return f"({self.e_int(d - 1)}, {self.e_int(d - 1)})"

    def e_t2v(self, d):
        vs = self.vars_of("T2V")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        return f"({self.e_v(d - 1)}, {self.e_int(d - 1)})"

    def e_opt(self, d):
        vs = self.vars_of("Opt")
        if vs and (d <= 0 or self.chance(0.35)):
            return self.pick(vs)
        if self.chance(0.5):
            return f"Some({self.e_int(d - 1)})"
        return f"if {self.e_bool(d - 1)} {{ Some({self.e_int(d - 1)}) }} else {{ None }}"

    # -- patterns ------------------------------------------------------------------------
    def bind(self, binds, ty, in_match, p_dup=0.04):
        if in_match and not self.on["matchbinders"]:
            return "_"
        taken = () if self.chance(p_dup) else tuple(n for n, _ in binds)
        n = self.name(avoid=taken, in_match=in_match)
        binds.append((n, ty))
        return n

    def pattern(self, ty, binds, d, in_match):
        """A pattern of type `ty`; appends what it binds. A let pattern (in_match false)
        binds every bare name, a match arm reads a constructor name as the constructor."""
        if ty == "Int":
            r = self.rng.random()
            if r < 0.3:
                return self.lit()
            if r < 0.4:
                return "_"
            if r < 0.5 and in_match and self.on["or"]:
                a, b = self.rng.sample((0, 1, 2, 3), 2)
                return f"{a} | {b}"
            return self.bind(binds, "Int", in_match)
        if ty == "V":
            return self.pat_v(binds, d, in_match)
        if ty == "S":
            r = self.rng.random()
            if r < 0.15:
                return "_"
            if r < 0.3:
                return self.bind(binds, "S", in_match)
            solo = "S::Solo" if in_match and self.on["qualified"] and self.chance(0.4) else "Solo"
            return f"{solo}({self.pattern('Int', binds, d - 1, in_match)})"
        if ty == "T2":
            return f"({self.pattern('Int', binds, d - 1, in_match)}, {self.pattern('Int', binds, d - 1, in_match)})"
        if ty == "T2V":
            return f"({self.pattern('V', binds, d - 1, in_match)}, {self.pattern('Int', binds, d - 1, in_match)})"
        if ty in ("R", "O") and not self.on["structpat"]:
            return "_" if self.chance(0.3) else self.bind(binds, ty, in_match)
        if ty == "R":
            return self.pat_r(binds, d, in_match)
        if ty == "O":
            return self.pat_o(binds, d, in_match)
        if ty == "W":
            return self.pat_w(binds, d, in_match)
        if ty == "Opt":
            r = self.rng.random()
            if r < 0.15:
                return "_"
            if r < 0.3:
                return "None"
            return f"Some({self.pattern('Int', binds, d - 1, in_match)})"
        if ty in ("Set", "Bool"):
            return self.bind(binds, ty, in_match)
        raise ValueError(ty)

    def pat_v(self, binds, d, in_match):
        r = self.rng.random()
        if r < 0.1:
            return "_"
        if r < 0.2 and d > 0:
            return self.bind(binds, "V", in_match)
        q = lambda c: self.ctor_name(c) if in_match else c  # qualified in arms only
        if r < 0.3 and in_match and self.on["or"] and d > 0:
            n = self.name(in_match=True)
            alts = [f"{q('Wrap')}({n})", f"{q('Pair')}({n}, _)", f"{q('Pair')}(_, {n})"]
            a, b = self.rng.sample(alts, 2)
            if self.chance(0.1):
                b = f"{q('Pair')}(_, _)"      # the alternatives disagree on their bindings
            binds.append((n, "Int"))
            return f"{a} | {b}"
        which = self.pick(("Wrap", "Pair", "Leaf"))
        if which == "Leaf":
            return q("Leaf")
        if which == "Wrap":
            return f"{q('Wrap')}({self.pattern('Int', binds, d - 1, in_match)})"
        return f"{q('Pair')}({self.pattern('Int', binds, d - 1, in_match)}, {self.pattern('Int', binds, d - 1, in_match)})"

    def field_pat(self, binds, field, ty, d, in_match):
        """`field: pattern`, or the shorthand `field` that binds the field's own name."""
        if self.chance(0.35) and (self.on["matchbinders"] or not in_match):
            binds.append((field, ty))
            return field
        return f"{field}: {self.pattern(ty, binds, d - 1, in_match)}"

    def pat_r(self, binds, d, in_match):
        if self.chance(0.1):
            return "_"
        parts = [self.field_pat(binds, "a", "Int", d, in_match)]
        if self.chance(0.05):
            parts.append(self.field_pat(binds, "a", "Int", d, in_match))   # a repeated field
        elif self.chance(0.7):
            parts.append(self.field_pat(binds, "b", "Int", d, in_match))
        else:
            parts.append("..")
        return "R { " + ", ".join(parts) + " }"

    def pat_o(self, binds, d, in_match):
        if self.chance(0.1):
            return "_"
        if self.chance(0.4):
            binds.append(("r", "R"))
            r = "r"
        else:
            r = f"r: {self.pat_r(binds, d - 1, in_match)}"
        parts = [r, self.field_pat(binds, "n", "Int", d, in_match)]
        if self.chance(0.2):
            parts = [parts[1], ".."]
        return "O { " + ", ".join(parts) + " }"

    def pat_w(self, binds, d, in_match):
        r = self.rng.random()
        if r < 0.15:
            return "Nil"
        if r < 0.25:
            return "_"
        tag = "W::Tag" if self.on["qualified"] and self.chance(0.4) else "Tag"
        parts = [self.field_pat(binds, "a", "Int", d, in_match)]
        second = "a" if self.chance(0.2) else "b"       # now and then a repeated field
        parts.append(self.field_pat(binds, second, "Int", d, in_match) if self.chance(0.7) else "..")
        return f"{tag} {{ " + ", ".join(parts) + " }"

    # -- statements ----------------------------------------------------------------------
    def stmt(self, d):
        """One `let` line (or a `require let` in an action); updates the environment."""
        r = self.rng.random()
        if r < 0.45:
            ty = self.pick(("Int", "Int", "V", "V", "S", "R", "O", "W", "Set", "Opt", "T2", "T2V"))
            e = self.expr(ty, d)
            n = self.name()
            self.env[n] = ty
            return f"    let {n} = {e};"
        # A destructuring let: spock binds a name or a tuple of names; the names are meant to
        # collide with constructors, fields, outer locals and quantified names.
        binds = []
        r = self.rng.random()
        if r < 0.45:
            pat = f"({self.bind(binds, 'Int', False)}, {self.bind(binds, 'Int', False)})"
            e = self.e_t2(d)
        elif r < 0.7:
            pat = f"({self.bind(binds, 'V', False)}, {self.bind(binds, 'Int', False)})"
            e = self.e_t2v(d)
        elif r < 0.85:
            pat = f"({self.bind(binds, 'S', False)}, {self.bind(binds, 'Int', False)})"
            e = f"({self.e_s(d - 1)}, {self.e_int(d - 1)})"
        else:
            pat = f"(({self.bind(binds, 'Int', False)}, {self.bind(binds, 'Int', False)}), {self.bind(binds, 'Int', False)})"
            e = f"({self.e_t2(d - 1)}, {self.e_int(d - 1)})"
        for n, t in binds:
            self.env[n] = t
        return f"    let {pat} = {e};"

    def collision_prologue(self, d):
        """A binder named like a constructor, bound by a let and bound again by a let
        pattern: the shape of #509. Later statements may read the name."""
        c = self.pick(CTORS)
        ty = "S" if c == "Solo" else "V"
        lines = [f"    let {c} = {self.expr(ty, d - 1)};"]
        self.env[c] = ty
        other = self.name(avoid=(c,))
        lines.append(f"    let ({c}, {other}) = ({self.expr(ty, d - 1)}, {self.e_int(d - 1)});")
        self.env[c], self.env[other] = ty, "Int"
        # read the rebound name at once: what it holds is what the checkers must agree on
        binds = []
        pat = self.pattern(ty, binds, 2, in_match=True)
        saved = self.with_env(binds)
        arm = self.e_int(1)
        self.env = saved
        u = self.name(avoid=(c, other))
        lines.append(f"    let {u} = match {c} {{ {pat} => {arm}, _ => {self.e_int(1)} }};")
        self.env[u] = "Int"
        return lines

    # -- program -------------------------------------------------------------------------
    def fn_body(self, d, params):
        """Return (lines, tail) of a function over `params` ((name, type) pairs)."""
        self.env = dict(params)
        self.guards_ok = True
        lines = self.collision_prologue(d) if self.chance(0.3) else []
        lines += [self.stmt(d) for _ in range(self.pick((1, 2, 3, 4)))]
        return lines, f"clamp({self.e_int(d)})"

    def try_fn(self, i, d):
        """A function returning Result, its body using `?`."""
        self.env = {"n": "Int"}
        self.guards_ok = True
        lines = []
        for _ in range(self.pick((1, 2))):
            lines.append(self.stmt(d))
        t = self.name()
        # chk's argument stays in range for most inputs, so both branches run.
        lines.append(f"    let {t} = chk({self.e_int(d - 1)})?;")
        self.env[t] = "Int"
        lines.append(self.stmt(d))
        tail = f"Ok(clamp({self.e_int(d)}))"
        return [f"fn t{i}(n: Int) -> Result<Int, E> {{", *lines, f"    {tail}", "}"]

    def program(self):
        out = [PRELUDE]
        use_try = self.on["try"] and self.chance(0.7)
        if use_try:
            out.append(TRY_PRELUDE)
        calls = []
        nfn = self.pick((1, 2, 2, 3))
        for i in range(nfn):
            ptys = [("n", "Int")]
            if self.chance(0.5):
                ptys.append((self.pick(("v", "w")), "V" if self.chance(0.6) else "R"))
                ptys[-1] = (ptys[-1][0], ptys[-1][1])
            lines, tail = self.fn_body(self.pick((2, 3)), ptys)
            sig = ", ".join(f"{n}: {t}" for n, t in ptys)
            out += [f"fn f{i}({sig}) -> Int {{", *lines, f"    {tail}", "}"]
            args = []
            for n, t in ptys:
                args.append("self.s0 + 1" if t == "Int" else self.const(t))
            calls.append(f"f{i}({', '.join(args)})")
        if use_try:
            out += self.try_fn(0, 2)
            calls.append("match t0(self.s1) { Ok(v) => v, Err(Bad(c)) => c }")
        out += ["impl State {",
                "    action init() -> State { State { s0: 0, s1: 0, s2: 0, s3: 0 } }",
                "    action next(self) -> State {"]
        self.env = {"x": "Int", "y": "Int"}
        self.guards_ok = False          # spock has no guards in action matches
        body = ["        let x = self.s0;", "        let y = self.s1;"]
        if self.chance(0.3):
            body += ["    " + l for l in self.collision_prologue(2)]
        for _ in range(self.pick((1, 2, 3))):
            body.append("    " + self.stmt(2))
        if self.on["require"] and self.chance(0.5):
            binds = []
            pat = f"Some({self.bind(binds, 'Int', False)})"
            body.append(f"        require let {pat} = {self.e_opt(2)};")
            for n, t in binds:
                self.env[n] = t
        fields = []
        for i in range(4):
            pieces = [f"clamp({self.e_int(2)})"] + [f"clamp({c})" for c in calls]
            fields.append(f"s{i}: {self.pick(pieces)}")
        out += body
        out += ["        State { " + ", ".join(fields) + " }", "    }"]
        invs = []
        for i in range(3):
            j = self.pick((0, 1, 2, 3))
            op = self.pick(("<=", "!=", "<"))
            invs.append(f"    fn i{i}(self) -> Bool {{ self.s{j} {op} {self.pick((0, 1, 2, 3))} }}")
        out += invs
        out += ["}", "model m { init = State::init; next = State::next; "
                     "invariants = [State::i0, State::i1, State::i2]; }"]
        return "\n".join(out) + "\n"

    def const(self, ty):
        self.env = {}
        return self.expr(ty, 1)


def generate(seed, without=()):
    return Gen(seed, without).program()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("seed", type=int)
    ap.add_argument("--without", nargs="*", default=[], choices=FEATURES)
    a = ap.parse_args()
    sys.stdout.write(generate(a.seed, a.without))


if __name__ == "__main__":
    main()
