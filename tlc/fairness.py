#!/usr/bin/env python3
"""Derive the fairness of a TLA+ refinement from its `Spec` formulas (F0016).

usage: [TLA_LIBRARY=DIR] fairness.py EXAMPLE.json EXAMPLES_CHECKOUT TLA2TOOLS_JAR
       prints the derived conditions of both sides (dump.py adds their instance counts).

The refinement an example certifies is the one TLC checks under its `reference_cfg`:
`SPECIFICATION S`, `PROPERTY P`, with `P == I!T` and `I == INSTANCE <abstract wrapper>` in
the concrete wrapper. This module reads SANY's semantic tree (tla2sany.xml.XMLExporter) of
each wrapper, unfolds `S` (concrete side) and `T` (abstract side) into

    Init /\\ [][Next]_v /\\ fairness conditions,

each condition `WF_v(A)` or `SF_v(A)`, possibly under `\\A x \\in D`, and writes the module
TLC dumps: `<wrapper>_L`, which EXTENDS the wrapper and defines, for condition k,

    FairAct_k(x) == A        FairDom_k_j == D_j        Fair_k(x) == FairNextL /\\ FairAct_k(x)

and `SpecL == FairInitL /\\ [][NextL]_FairVarsL`, `NextL` being `FairNextL` (the spec's
`Next`) and each `Fair_k` as a disjunct, so TLC labels the steps of each instance. The
definitions that copy source text (`FairAct_k`, `FairDom_k_j`, `FairInitL`, `FairNextL`,
`FairVarsL`) are then checked against the spec: SANY parses the written module, and each
body must be the same semantic tree as the part of `S` it was copied from.

Refused: a conjunct that is none of the above (`\\EE`, `[]<>`, a condition under a
definition with parameters or through an INSTANCE), a subscript that is not a tuple of all
the module's variables (tlccert reads `<A>_v` as a step that changes the state), an
unbounded or tuple quantifier, a domain that depends on an outer bound variable.

Also refused: a dump config whose CONSTANT assignments or overrides are not those of the
reference config (`check_constants`): TLC would dump the graph of another spec than the one
whose refinement it checks. An entry the abstract config leaves out is not detected here.

On the abstract side the theorem states fairness of `Next /\\ A`, which is the spec's
`WF_v(A)` only where `<A>_v` enabled implies `<Next /\\ A>_v` enabled: the written module
states that as the invariant `FairSubL`, and TLC checks it on the abstract graph.
"""
import json, os, re, shutil, subprocess, sys, tempfile
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field

VARIABLE_KIND = "3"  # tla2sany.semantic.ASTConstants.VariableDeclKind
CONJ, FORALL, BOX, SQUARE = ("$ConjList", "\\land"), "$BoundedForall", "[]", "$SquareAct"
STRENGTH = {"$WF": False, "$SF": True}
SUFFIX = "_L"
DOMAINS = "fairness-domains"


class Refused(Exception):
    pass


def java(jar, main, args, cwd):
    lib = os.environ.get("TLA_LIBRARY")
    return subprocess.run(["java", "-XX:+UseParallelGC", "-Xss16m"]
                          + ([f"-DTLA-Library={lib}"] if lib else [])
                          + ["-cp", jar, main] + args, cwd=cwd, capture_output=True, text=True)


class Tree:
    """SANY's semantic tree of one module and everything it imports."""

    def __init__(self, jar, work, module):
        include = [x for d in os.environ.get("TLA_LIBRARY", "").split(os.pathsep) if d for x in ("-I", d)]
        out = java(jar, "tla2sany.xml.XMLExporter", ["-o"] + include + [module + ".tla"], work)
        if out.returncode != 0 or not out.stdout.lstrip().startswith("<?xml"):
            said = [l for l in (out.stdout + out.stderr).splitlines() if l.strip() and not l.startswith("Picked up")]
            raise Refused(f"SANY rejects {module}: {' | '.join(said)[-1200:]}")
        root = ET.fromstring(out.stdout)
        self.work, self.module = work, module
        self.ctx = {e.find("UID").text: e[1] for e in root.find("context")}
        mod = next(d for d in self.ctx.values()
                   if d.tag == "ModuleNode" and d.findtext("uniquename") == module)
        refs = [self.ctx[r.find("UID").text] for r in mod if r.tag.endswith("Ref")]
        self.ops = {d.findtext("uniquename"): d for d in refs if d.tag == "UserDefinedOpKind"}
        self.variables = {u for u, d in self.ctx.items() if d in refs
                          and d.tag == "OpDeclNode" and d.findtext("kind") == VARIABLE_KIND}
        self.lines = {}

    def op(self, name):
        if name not in self.ops:
            raise Refused(f"{self.module}: no definition of {name}")
        return self.ops[name]

    def operator(self, n):
        """(uid, declaration) of an OpApplNode's operator; (None, None) for another node."""
        if n.tag != "OpApplNode":
            return None, None
        uid = n.find("operator")[0].find("UID").text
        return uid, self.ctx[uid]

    def builtin(self, n):
        _, d = self.operator(n)
        return d.findtext("uniquename") if d is not None and d.tag == "BuiltInKind" else None

    def operands(self, n):
        return list(n.find("operands"))

    def unfold(self, n):
        """The body of a definition without parameters that `n` names, else None."""
        _, d = self.operator(n)
        if d is None or d.tag != "UserDefinedOpKind" or d.findtext("arity") != "0":
            return None
        return d.find("body")[0]

    def text(self, n):
        """The source text of a node. Text over several lines keeps its columns, so that a
        conjunction or disjunction list in it still parses."""
        loc = n.find("location")
        name = loc.findtext("filename")
        if name not in self.lines:
            path = os.path.join(self.work, name + ".tla")
            if not os.path.exists(path):
                raise Refused(f"no source for module {name}")
            self.lines[name] = open(path).read().split("\n")
        lines = self.lines[name]
        l0, l1 = int(loc.findtext("line/begin")), int(loc.findtext("line/end"))
        c0, c1 = int(loc.findtext("column/begin")), int(loc.findtext("column/end"))
        if l0 == l1:
            return lines[l0 - 1][c0 - 1:c1]
        body = [" " * (c0 - 1) + lines[l0 - 1][c0 - 1:]] + lines[l0:l1 - 1] + [lines[l1 - 1][:c1]]
        return "\n" + "\n".join(body) + "\n"

    def shown(self, n):
        return " ".join(self.text(n).split())

    def same(self, a, b, params):
        """Are two nodes the same semantic tree? Locations are ignored; bound variables are
        matched up (`params`: a's to b's, extended on the way); two definitions are the
        same when their parameters and bodies are (a LET copied with its body)."""
        return self._same(a, b, params, set())

    def _same(self, a, b, params, assumed):
        if a.tag != b.tag:
            return False
        if a.tag.endswith("Ref"):
            return self._same_ref(a.find("UID").text, b.find("UID").text, params, assumed)
        ka, kb = ([c for c in n if c.tag != "location"] for n in (a, b))
        if not ka and not kb:
            return (a.text or "").strip() == (b.text or "").strip()
        return len(ka) == len(kb) and all(self._same(x, y, params, assumed) for x, y in zip(ka, kb))

    def _same_ref(self, u, v, params, assumed):
        du, dv = self.ctx[u], self.ctx[v]
        if du.tag != dv.tag:
            return False
        if du.tag == "FormalParamNode":
            if u in params or v in params.values():
                return params.get(u) == v
            params[u] = v
            return True
        if u == v or (u, v) in assumed:
            return True
        if du.tag != "UserDefinedOpKind":
            return False
        assumed.add((u, v))
        return all(self._same(du.find(part), dv.find(part), params, assumed)
                   for part in ("params", "body"))


@dataclass
class Binder:
    name: str
    uid: str
    domain: ET.Element


@dataclass
class Condition:
    strong: bool
    binders: list
    subscript: ET.Element
    action: ET.Element


@dataclass
class Spec:
    """`name` unfolded: its initial predicates, the one `[][next]_subscript`, its fairness."""
    name: str
    init: list = field(default_factory=list)
    next: ET.Element = None
    subscript: ET.Element = None
    fair: list = field(default_factory=list)


def derive(tree, name):
    spec = Spec(name)

    def walk(n, binders):
        level, op = int(n.findtext("level")), tree.builtin(n)
        if n.tag == "SubstInNode":
            raise Refused(f"{name}: a conjunct defined through an INSTANCE with substitutions")
        if level <= 1:
            if binders:
                raise Refused(f"{name}: a state predicate under a quantifier: {tree.shown(n)}")
            spec.init.append(n)
        elif op in CONJ:
            for c in tree.operands(n):
                walk(c, binders)
        elif op == FORALL:
            walk(tree.operands(n)[0], binders + bounds(n, binders))
        elif op in STRENGTH:
            v, a = tree.operands(n)
            spec.fair.append(Condition(STRENGTH[op], binders, v, a))
        elif op == BOX and tree.builtin(tree.operands(n)[0]) == SQUARE:
            if binders or spec.next is not None:
                raise Refused(f"{name}: more than one [][Next]_v, or one under a quantifier")
            spec.next, spec.subscript = tree.operands(tree.operands(n)[0])
        elif tree.unfold(n) is not None:
            walk(tree.unfold(n), binders)
        else:
            raise Refused(f"{name}: a conjunct that is not an initial predicate, [][Next]_v, "
                          f"WF_v(A), SF_v(A) or \\A x \\in S of those: {tree.shown(n)}")

    def bounds(n, outer):
        out = []
        for b in n.find("boundSymbols"):
            if b.tag != "bound" or b.find("tuple") is not None:
                raise Refused(f"{name}: an unbounded or tuple quantifier: {tree.shown(n)}")
            domain = b[-1]
            bound = {x.uid for x in outer + out}
            if any(r.find("UID").text in bound for r in domain.iter("FormalParamNodeRef")):
                raise Refused(f"{name}: a domain that depends on a bound variable: {tree.shown(n)}")
            for r in b.findall("FormalParamNodeRef"):
                uid = r.find("UID").text
                out.append(Binder(tree.ctx[uid].findtext("uniquename"), uid, domain))
        return out

    walk(tree.op(name).find("body")[0], [])
    if spec.next is None or not spec.init:
        raise Refused(f"{name}: no initial predicate or no [][Next]_v")
    for what, v in [("[][Next]_v", spec.subscript)] + [
            (("SF_v" if c.strong else "WF_v") + f"({tree.shown(c.action)})", c.subscript)
            for c in spec.fair]:
        all_variables(tree, name, what, v)
    return spec


def all_variables(tree, name, what, v):
    """The subscript must be a tuple (of tuples) of variables, with every variable of the
    module in it: tlccert reads <A>_v as a step of A that changes the state."""
    seen = set()

    def leaves(n):
        uid, d = tree.operator(n)
        if tree.builtin(n) == "$Tuple":
            for c in tree.operands(n):
                leaves(c)
        elif d is not None and d.tag == "OpDeclNode" and uid in tree.variables:
            seen.add(uid)
        elif tree.unfold(n) is not None:
            leaves(tree.unfold(n))
        else:
            raise Refused(f"{name}: the subscript of {what} is not a tuple of variables: {tree.shown(v)}")

    leaves(v)
    missing = sorted(tree.ctx[u].findtext("uniquename") for u in tree.variables - seen)
    if missing:
        raise Refused(f"{name}: the subscript of {what} is {tree.shown(v)}, without the "
                      f"variables {', '.join(missing)}: it is not read as all variables")


def formula(tree, c):
    """A condition as EXAMPLE.json declares it: its source text on one line."""
    groups = []
    for b in c.binders:
        if groups and groups[-1][1] is b.domain:
            groups[-1][0].append(b.name)
        else:
            groups.append(([b.name], b.domain))
    bound = ", ".join(f"{', '.join(names)} \\in {tree.shown(d)}" for names, d in groups)
    body = f"{'SF' if c.strong else 'WF'}_{tree.shown(c.subscript)}({tree.shown(c.action)})"
    return f"\\A {bound} : {body}" if bound else body


def render(tree, spec, modes):
    """A formula for `spec` with condition k dropped (modes[k] == "drop") or at another
    strength ("weak", "strong"): what tla_mutants.py checks in place of the spec."""
    def p(n):
        return f"({tree.text(n)})"
    parts = [p(i) for i in spec.init] + [f"[][{p(spec.next)}]_{p(spec.subscript)}"]
    for k, c in enumerate(spec.fair):
        mode = modes.get(k, "keep")
        if mode == "drop":
            continue
        strong = c.strong if mode == "keep" else mode == "strong"
        bound = "".join(f"\\A {b.name} \\in {p(b.domain)} : " for b in c.binders)
        parts.append(f"({bound}{'SF' if strong else 'WF'}_{p(c.subscript)}{p(c.action)})")
    return " /\\ ".join(parts)


def module_text(tree, spec, module, abstract):
    def p(n):
        return f"({tree.text(n)})"
    out = [f"---- MODULE {module} ----",
           f"\\* Written by tlc/fairness.py from {spec.name}: do not edit.",
           f"EXTENDS {tree.module}, FiniteSets, TLC",
           "FairInitL == " + " /\\ ".join(p(i) for i in spec.init),
           f"FairNextL == {p(spec.next)}",
           f"FairVarsL == {p(spec.subscript)}"]
    steps, sub, sizes = [], [], []
    for k, c in enumerate(spec.fair):
        args = f"({', '.join(b.name for b in c.binders)})" if c.binders else ""
        doms = [f"FairDom_{k}_{j}" for j in range(len(c.binders))]
        bound = ", ".join(f"{b.name} \\in {d}" for b, d in zip(c.binders, doms))
        out += [f"{d} == {p(b.domain)}" for b, d in zip(c.binders, doms)]
        out += [f"FairAct_{k}{args} == {p(c.action)}",
                f"Fair_{k}{args} == FairNextL /\\ FairAct_{k}{args}"]
        steps.append(f"(\\E {bound} : Fair_{k}{args})" if bound else f"Fair_{k}")
        sub.append((f"\\A {bound} : " if bound else "")
                   + f"((ENABLED <<FairAct_{k}{args}>>_FairVarsL) => (ENABLED <<Fair_{k}{args}>>_FairVarsL))")
        sizes.append(f'PrintT(<<"{DOMAINS}", {k}' + "".join(f", Cardinality({d})" for d in doms) + ">>)")
    out += ["NextL == " + " \\/ ".join(steps + ["FairNextL"]),
            "SpecL == FairInitL /\\ [][NextL]_FairVarsL"]
    out += [f"ASSUME {s}" for s in sizes]
    if abstract:
        out.append("FairSubL == " + " /\\ ".join(f"({s})" for s in sub or ["TRUE"]))
    return "\n".join(out + ["====", ""])


def check_copy(tree, spec):
    """The written module's definitions against the spec they were copied from: `tree` is
    the written module's, `spec` the same formula derived in it."""
    def body(name):
        return tree.op(name).find("body")[0]

    def differs(name, node):
        raise Refused(f"{tree.module}: {name} is not the spec's {tree.shown(node)}: the copied "
                      f"text means something else here")

    def conjuncts(n):
        if tree.builtin(n) in CONJ:
            return [x for c in tree.operands(n) for x in conjuncts(c)]
        return [n]

    init = conjuncts(body("FairInitL")) if len(spec.init) > 1 else [body("FairInitL")]
    if len(init) != len(spec.init) or not all(tree.same(a, b, {}) for a, b in zip(spec.init, init)):
        differs("FairInitL", spec.init[0])
    for name, node in (("FairNextL", spec.next), ("FairVarsL", spec.subscript)):
        if not tree.same(node, body(name), {}):
            differs(name, node)
    for k, c in enumerate(spec.fair):
        act = tree.op(f"FairAct_{k}")
        mine = [r.find("UID").text for r in act.find("params").iter("FormalParamNodeRef")] \
            if act.find("params") is not None else []
        params = dict(zip((b.uid for b in c.binders), mine))
        if len(mine) != len(c.binders) or not tree.same(c.action, act.find("body")[0], params):
            differs(f"FairAct_{k}", c.action)
        for j, b in enumerate(c.binders):
            if not tree.same(b.domain, body(f"FairDom_{k}_{j}"), {}):
                differs(f"FairDom_{k}_{j}", b.domain)


def cfg_names(path, keyword):
    """The names a config gives after `keyword` (SPECIFICATION, PROPERTY, ...)."""
    keywords = ("CONSTANT", "CONSTANTS", "SPECIFICATION", "PROPERTY", "PROPERTIES", "INVARIANT",
                "INVARIANTS", "INIT", "NEXT", "ALIAS", "CONSTRAINT", "CONSTRAINTS", "SYMMETRY",
                "VIEW", "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS", "CHECK_DEADLOCK", "POSTCONDITION")
    text = re.sub(r"\\\*.*", "", re.sub(r"\(\*.*?\*\)", "", open(path).read(), flags=re.S))
    out, current = {}, None
    for tok in text.split():
        if tok in keywords:
            current = CFG_PLURAL.get(tok, tok)
        elif current:
            out.setdefault(current, []).append(tok)
    return out.get(keyword, [])


CFG_PLURAL = {"CONSTANTS": "CONSTANT", "PROPERTIES": "PROPERTY", "INVARIANTS": "INVARIANT",
              "CONSTRAINTS": "CONSTRAINT", "ACTION_CONSTRAINTS": "ACTION_CONSTRAINT"}
CFG_ENTRY = re.compile(r"([A-Za-z_]\w*)\s*(<-\s*\[\s*\w+\s*\]|<-|=)")


def cfg_constants(path):
    """A config's CONSTANT(S) entries, sorted: (name, `=` or `<-` or `<-[Module]`, value),
    each without spaces. They are what TLC evaluates the spec under: the values of the
    declared constants and the operators replaced by others."""
    text = " ".join(cfg_names(path, "CONSTANT"))
    found = list(CFG_ENTRY.finditer(text))
    if text[:found[0].start() if found else None].strip():
        raise Refused(f"{os.path.basename(path)}: a CONSTANT section that does not read as "
                      f"assignments and overrides: {text[:80]}")
    ends = [m.start() for m in found[1:]] + [len(text)]
    return sorted((m.group(1), "".join(m.group(2).split()), "".join(text[m.end():end].split()))
                  for m, end in zip(found, ends))


def check_constants(work, ex):
    """The dump configs give the constants of the reference config. TLC checks the
    refinement under the reference config and dumps each side under its own: a constant or
    an override (`Op <- Other`) that differs would make the dumped graph that of another
    spec than the one checked. The concrete config's entries must be the reference
    config's; the abstract wrapper declares fewer constants, so each of its config's
    entries must be one of them."""
    def entries(cfg):
        return cfg_constants(os.path.join(work, cfg + ".cfg"))
    def show(es):
        return ", ".join(f"{n} {op} {v}" for n, op, v in es)
    ref = entries(ex["reference_cfg"])
    conc_cfg, abs_cfg = ex.get("concrete_cfg", ex["concrete"]), ex.get("abstract_cfg", ex["abstract"])
    conc = entries(conc_cfg)
    if conc != ref:
        differ = [e for e in conc if e not in ref] + [e for e in ref if e not in conc]
        raise Refused(f"{conc_cfg}.cfg: its constants differ from the reference config's "
                      f"({ex['reference_cfg']}.cfg): {show(differ)}")
    extra = [e for e in entries(abs_cfg) if e not in ref]
    if extra:
        raise Refused(f"{abs_cfg}.cfg: its constants are not the reference config's "
                      f"({ex['reference_cfg']}.cfg): {show(extra)}")


def reference_formulas(tree, ex, work):
    """(S, T): the concrete spec and, in the abstract wrapper, the formula it must refine,
    from the reference config TLC checks."""
    if "reference_cfg" not in ex:
        raise Refused("no reference_cfg: the refinement TLC checks defines the fairness")
    cfg = os.path.join(work, ex["reference_cfg"] + ".cfg")
    specs, props = cfg_names(cfg, "SPECIFICATION"), cfg_names(cfg, "PROPERTY")
    if len(specs) != 1 or len(props) != 1 or cfg_names(cfg, "INIT") or cfg_names(cfg, "NEXT"):
        raise Refused(f"{ex['reference_cfg']}.cfg: need one SPECIFICATION and one PROPERTY, "
                      f"found {specs} and {props}")
    prop = tree.op(props[0]).find("body")[0]
    _, inst = tree.operator(prop)
    subst = inst.find("body")[0] if inst is not None and inst.tag == "UserDefinedOpKind" else None
    if subst is None or subst.tag != "SubstInNode" or tree.operands(prop):
        raise Refused(f"{props[0]} must be I!T for an INSTANCE I of the abstract wrapper")
    to = tree.ctx[subst.find("instTo")[0].find("UID").text].findtext("uniquename")
    if to != ex["abstract"]:
        raise Refused(f"{props[0]} is a formula of {to}, not of the abstract wrapper {ex['abstract']}")
    original = tree.ctx[inst.find("originalOperator")[0].find("UID").text]
    return specs[0], original.findtext("uniquename")


@dataclass
class Side:
    module: str       # the written module TLC dumps
    cfg: str          # its config
    conditions: list  # per condition: {"op", "strong", "fairness"}; dump.py adds "instances"
    tree: Tree        # the wrapper's tree and the spec derived in it (tla_mutants.py renders
    spec: Spec        # changed formulas from them)


def prepare_side(jar, work, tree, cfg, name, abstract):
    wrapper = tree.module
    spec = derive(tree, name)
    module = wrapper + SUFFIX
    open(os.path.join(work, module + ".tla"), "w").write(module_text(tree, spec, module, abstract))
    written = Tree(jar, work, module)
    check_copy(written, derive(written, name))
    path = os.path.join(work, cfg + ".cfg")
    given = [k for k in ("SPECIFICATION", "INIT", "NEXT", "PROPERTY", "INVARIANT") if cfg_names(path, k)]
    if given:
        raise Refused(f"{cfg}.cfg gives {', '.join(given)}: the dumped spec is derived from "
                      f"the reference config, and a dump config gives constants and the ALIAS")
    gen_cfg = cfg + SUFFIX
    open(os.path.join(work, gen_cfg + ".cfg"), "w").write(
        open(path).read().rstrip("\n") + "\nSPECIFICATION SpecL\n"
        + ("INVARIANT FairSubL\n" if abstract else ""))
    conds = [{"op": f"Fair_{k}", "strong": c.strong, "fairness": formula(tree, c)}
             for k, c in enumerate(spec.fair)]
    return Side(module, gen_cfg, conds, tree, spec)


def prepare(jar, work, ex):
    """Derive both sides' fairness in `work` (the sources and wrappers copied there) and
    write the modules to dump. Returns {"concrete": Side, "abstract": Side}."""
    conc = Tree(jar, work, ex["concrete"])
    s, t = reference_formulas(conc, ex, work)
    check_constants(work, ex)
    abstract = Tree(jar, work, ex["abstract"])
    return {"concrete": prepare_side(jar, work, conc, ex.get("concrete_cfg", ex["concrete"]), s, False),
            "abstract": prepare_side(jar, work, abstract, ex.get("abstract_cfg", ex["abstract"]), t, True)}


def instance_counts(stdout, n):
    """Per condition, the number of its instances: the product of its domains' sizes, as
    TLC printed them from the written module's ASSUMEs."""
    out = {}
    for m in re.finditer(rf'<<"{DOMAINS}", (\d+)((?:, \d+)*)>>', stdout):
        size = 1
        for d in re.findall(r"\d+", m.group(2)):
            size *= int(d)
        out[int(m.group(1))] = size
    if sorted(out) != list(range(n)):
        raise Refused(f"TLC printed the domains of conditions {sorted(out)}, expected {n}")
    return [out[k] for k in range(n)]


def stage(ex, ex_dir, examples, work):
    """Copy an example's sources and wrappers into `work`."""
    for src in ex["sources"]:
        sd = os.path.join(examples, src)
        for f in os.listdir(sd):
            if f.endswith(".tla"):
                shutil.copy(os.path.join(sd, f), work)
    for f in os.listdir(ex_dir):
        if f.endswith((".tla", ".cfg")):
            shutil.copy(os.path.join(ex_dir, f), work)


def main():
    ex_path, examples, jar = sys.argv[1:4]
    ex = json.load(open(ex_path))
    work = tempfile.mkdtemp(prefix="tlcfair-")
    try:
        stage(ex, os.path.dirname(os.path.abspath(ex_path)), examples, work)
        sides = prepare(os.path.abspath(jar), work, ex)
    except Refused as e:
        sys.exit(f"fairness refused: {e}")
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(json.dumps({key: [c["fairness"] for c in sides[side].conditions]
                      for key, side in (("helpers", "concrete"), ("spec", "abstract"))}, indent=2))


if __name__ == "__main__":
    main()
