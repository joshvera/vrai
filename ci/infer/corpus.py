#!/usr/bin/env python3
"""L0 of `spock prove --infer`: the corpus table and list U, measured on a spock binary.

usage: corpus.py table SPOCK SPECS OUT.tsv [--jobs N] [--only REGEX]
       corpus.py lift  SPOCK SPECS WORK OUT.tsv [--jobs N] [--only REGEX]

`table` writes one row per model of every `SPECS/*.spock` file, the columns of the L1 plan's
`plan.md` §3.3 and those `liveness-and-lean.md` §9 needs for list V (see COLUMNS and the README).
`lift` builds list U as rev 9 of the plan defines it: per model and per integer constant the
model's own block binds, a variant with that one binding removed and `low <= c <= cap` assumed,
written under WORK. Step-one symbolic checking also tests the cap for evaluation errors.
Each variant is then classed by the IR test, proved, given NV0, and bound
again at small values for an explicit check (a variant false at one of them is U-R).

Only the standard library and the `z3` on PATH are used. NV0 is emulated outside the binary, as
the spikes did (`l1-build.md` §4): a stand-in solver makes `spock prove --dump-smt` print the
encoder's script for each `init` branch, and z3 answers the case's query on that text.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

import pins

LADDER = [("2^62", 2**62), ("2^62-1", 2**62 - 1), ("2^61", 2**61), ("isqrt(2^63)", 3037000499), ("2^20", 2**20)]
MARK = "spock_tt"              # NV0's marker conjunct: `self == self`, the only `inductive` of the dump
TRIAGE_VALUES = 4              # U-R: the lifted constant is bound again to low, low + 1, 2, 3

FAKE_Z3 = r'''#!/usr/bin/env python3
# stand-in solver: `unknown` to every query about a state, `unsat` to the checks on bound constants
import sys
if "--version" in sys.argv:
    print("VERSION"); sys.exit(0)
state = False
for line in sys.stdin:
    if "(reset)" in line: state = False
    if "(declare-const s_" in line or "(declare-fun s_" in line: state = True
    if "(check-sat" in line: print("unknown" if state else "unsat", flush=True)
    elif "(get-info :reason-unknown)" in line: print('(:reason-unknown "stand-in")', flush=True)
    elif "(exit)" in line: break
'''


class Spock:
    """the binary under test, the corpus root, and a scratch directory with the stand-in solver"""

    def __init__(self, binary, specs, work):
        self.binary, self.specs, self.work = binary, specs, work
        self.fake = os.path.join(work, "fake")
        os.makedirs(self.fake, exist_ok=True)
        z = os.path.join(self.fake, "z3")
        tmp = f"{z}.{os.getpid()}"
        with open(tmp, "w") as f:
            f.write(FAKE_Z3.replace("VERSION", pins.Z3_VERSION))
        os.chmod(tmp, 0o755)
        os.replace(tmp, z)

    def run(self, args, timeout, env=None):
        try:
            p = subprocess.run([self.binary, *args, "--root", self.specs], capture_output=True, text=True,
                               timeout=timeout, env=env)
        except subprocess.TimeoutExpired:
            return None, None, "timeout"
        line = next((l for l in p.stdout.splitlines() if l.startswith("{")), None)
        return (json.loads(line) if line else None), p.returncode, p.stderr

    def prove(self, path, model, graded=True):
        args = ["prove", path, "--model", model, *pins.PROVE]
        return self.run(args + ([] if graded else ["--ignore-expect"]), pins.PROVE_WALL_S)

    def check(self, path, model, timeout=pins.CHECK_WALL_S):
        return self.run(["check", path, "--model", model, *pins.CHECK], timeout)

    def ir(self, path, model):
        """the model's IR as JSON, or (None, the first error line) when the front end refuses it (an unbound constant)"""
        fd, out = tempfile.mkstemp(suffix=".json", dir=self.work)
        os.close(fd)
        try:
            p = subprocess.run([self.binary, "check", path, "--model", model, "--root", self.specs, "--ir-json", out, *pins.COMMON],
                               capture_output=True, text=True, timeout=pins.CHECK_WALL_S)
            if p.returncode != 0:
                err = next((l for l in p.stderr.splitlines() if l.startswith("error")), p.stderr.strip()[:200])
                return None, err[:200]
            with open(out) as f:
                return json.load(f), ""
        finally:
            os.unlink(out)

    def dump(self, path, model):
        """`spock prove --dump-smt` under the stand-in solver: the encoder's script for every obligation"""
        env = dict(os.environ, PATH=self.fake + os.pathsep + os.environ["PATH"])
        args = [self.binary, "prove", path, "--model", model, *pins.DUMP, "--root", self.specs]
        try:
            p = subprocess.run(args, capture_output=True, text=True, timeout=pins.DUMP_WALL_S, env=env)
        except subprocess.TimeoutExpired:
            return ""
        return p.stdout + p.stderr


# ------------------------------------------------------------------------------------------- model text
def strip_comments(text):
    return re.sub(r"//[^\n]*", "", text)


def model_blocks(text):
    """name -> body of every `model NAME { .. }` block, comments removed"""
    out = {}
    for m in re.finditer(r"^model\s+(\w+)\s*\{", text, re.M):
        i, depth = m.end(), 1
        while depth:
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        out[m.group(1)] = strip_comments(text[m.end():i - 1])
    return out


def raw_block(text, model):
    """the exact text of `model MODEL { .. }` (comments kept), for rewriting"""
    m = re.search(r"^model\s+" + re.escape(model) + r"\s*\{", text, re.M)
    i, depth = m.end(), 1
    while depth:
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        i += 1
    return text[m.start():i]


def chain(blocks, model):
    """the model and the models it extends, nearest first"""
    out = [model]
    for name in out:
        out += [p for p in re.findall(r"\.\.(\w+)\s*;", blocks.get(name, "")) if p in blocks and p not in out]
    return out


def setting(blocks, model, key):
    """the text of `key = ..;` in the model or the nearest parent that sets it"""
    for name in chain(blocks, model):
        m = re.search(r"(?<![\w])" + key + r"\s*=\s*(\[[^\]]*\]|[^;]*);", blocks[name], re.S)
        if m:
            return re.sub(r"\s+", " ", m.group(1)).strip()
    return None


def items(value):
    return [x.strip() for x in (value or "").strip("[]").split(",") if x.strip()]


def norm_hash(text, model, checked_only=False):
    """the text outside every model block and this model's chain, comments and the name normalised:
    variants whose texts hash alike are one model. checked_only also drops the settings `spock prove`
    does not read (properties, fairness, deadlock, expect)"""
    t = strip_comments(text)
    blocks = model_blocks(text)
    rest = t
    for b in blocks.values():
        rest = rest.replace("{" + b + "}", "{}")
    rest = re.sub(r"^model\s+\w+\s*\{\}", "", rest, flags=re.M)
    mine = " ".join(blocks[n] for n in chain(blocks, model))
    if checked_only:
        mine = re.sub(r"\b(properties|fairness|deadlock|expect)\s*=\s*(\[[^\]]*\]|[^;]*);", "", mine)
    return hashlib.sha256(re.sub(r"\s+", " ", rest + mine).encode()).hexdigest()[:12]


def int_consts(text):
    """integer constants the file declares without a value"""
    return dict(re.findall(r"^const (\w+)\s*:\s*(Nat|Int)\s*;", strip_comments(text), re.M))


BINDING = re.compile(r"\bconst\s+(\w+)\s*=\s*(-?\d[\d_]*)\s*;")


def own_bindings(text, model):
    """(constant, value) for each integer constant the model's own block binds"""
    decl = int_consts(text)
    blk = model_blocks(text)[model]
    return [(c, int(v)) for c, v in BINDING.findall(blk) if c in decl]


# ------------------------------------------------------------------------------------------------- IR
def const_text(ir, c):
    """a range bound: a const id, whose value is an integer or an expression over other consts"""
    k = ir["consts"][c]["value"]["kind"]
    return str(k["Int"]) if "Int" in k else ir["consts"][c]["name"]


def ty_name(ir, t, depth=0):
    if depth > 6:
        return ".."
    k = ir["tys"][t]
    if isinstance(k, str):
        return k
    (tag, v), = k.items()
    sub = lambda x: ty_name(ir, x, depth + 1)
    if tag == "Range":
        return f"{const_text(ir, v['lo'])}..={const_text(ir, v['hi'])}"
    if tag == "Def":
        return ir["types"][v]["name"]
    if tag in ("Set", "Seq"):
        return f"{tag}<{sub(v)}>"
    if tag == "Map":
        return f"Map<{sub(v[0])}, {sub(v[1])}>"
    if tag == "Tuple":
        return "(" + ", ".join(sub(x) for x in v) + ")"
    return tag


def state_fields(ir):
    kind = ir["types"][ir["state"]]["kind"]
    fields = kind.get("Struct", []) if isinstance(kind, dict) else []
    return [f"{f['name']}: {ty_name(ir, f['ty'])}" for f in fields]


def reachable_tys(ir, start):
    """every ty index reachable from the state type, through definitions and containers"""
    seen, todo = set(), [start]
    def_ty = {k["Def"]: i for i, k in enumerate(ir["tys"]) if isinstance(k, dict) and "Def" in k}
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        k = ir["tys"][t]
        if not isinstance(k, dict):
            continue
        (tag, v), = k.items()
        if tag in ("Set", "Seq"):
            todo.append(v)
        elif tag == "Map":
            todo += v
        elif tag == "Tuple":
            todo += v
        elif tag == "Def":
            kind = ir["types"][v]["kind"]
            if isinstance(kind, dict) and "Struct" in kind:
                todo += [f["ty"] for f in kind["Struct"]]
            if isinstance(kind, dict) and "Variant" in kind:
                todo += [f["ty"] if isinstance(f, dict) else f for c in kind["Variant"] for f in c.get("fields", [])]
    return seen, def_ty


def walk(node, visit):
    visit(node)
    if isinstance(node, dict):
        for v in node.values():
            walk(v, visit)
    elif isinstance(node, list):
        for v in node:
            walk(v, visit)


def nv0_syntactic(ir):
    """`l1-build.md` §4's `init_trivially_nonempty`: no constraints; some `init` branch with no `require`,
    no pattern that can fail and no choice; no field reachable from the state of a range or `Nat` type"""
    m = ir["model"]
    if m["constraints"] or m["step_constraints"]:
        return "no: constraints"
    seen, _ = reachable_tys(ir, next(i for i, k in enumerate(ir["tys"]) if k == {"Def": ir["state"]}))
    if any(isinstance(ir["tys"][t], dict) and "Range" in ir["tys"][t] or ir["tys"][t] == "Nat" for t in seen):
        return "no: a range or Nat field"

    def simple(step, depth=0):
        if depth > 40 or not isinstance(step, dict):
            return False         # Stop, or too deep
        (tag, v), = step.items()
        if tag == "Yield":
            return True
        if tag == "Let":
            return simple(v["then"], depth + 1)
        if tag == "Any":
            return any(simple(s, depth + 1) for s in v)
        if tag == "Bind":
            return simple(ir["actions"][v["action"]]["body"], depth + 1) and simple(v["then"], depth + 1)
        return False             # If (a require), Match, OneOf, Random, Stop
    return "holds" if simple(ir["actions"][m["init"]]["body"]) else "no: init has no plain branch"


def formula_shape(f):
    """the property's shape as the ranking lowering reads it (`ranking.rs` `goal`)"""
    binders = 0
    while isinstance(f, dict) and ("All" in f):
        binders += 1
        f = f["All"][2]
    state = lambda t: isinstance(t, dict) and "State" in t
    if isinstance(f, dict) and "LeadsTo" in f and all(state(t) for t in f["LeadsTo"]):
        return "leads_to", binders
    if isinstance(f, dict) and "Eventually" in f and state(f["Eventually"]):
        return "eventually", binders
    return (next(iter(f)) if isinstance(f, dict) else str(f)).lower(), binders


def next_arms(ir):
    """the actions `next` binds directly (rule A's sub-actions)"""
    body = ir["actions"][ir["model"]["next"]]["body"]
    arms = body["Any"] if isinstance(body, dict) and "Any" in body else [body]
    return {a["Bind"]["action"] for a in arms if isinstance(a, dict) and "Bind" in a}


def liveness_columns(ir):
    m = ir["model"]
    shapes = [formula_shape(p["formula"]) for p in m["properties"] if not p["name"].startswith("refines ")]
    arms, nxt = next_arms(ir), m["next"]
    fair = m["fairness"]
    rule_a = all((f["action"] == nxt or f["action"] in arms) and not f["binders"] for f in fair)
    return dict(
        temporal=len(shapes),
        goals=" ".join(f"{s}{'/' + str(b) if b else ''}" for s, b in shapes) or "-",
        goal_state=sum(1 for s, _ in shapes if s in ("leads_to", "eventually")),
        fairness=" ".join(("strong" if f["strong"] else "weak") + ("(next)" if f["action"] == nxt else "(" + ir["actions"][f["action"]]["name"] + ")") + ("*" if f["binders"] else "") for f in fair) or "-",
        fair_rule_a="yes" if fair and rule_a else "no" if fair else "-",
        refines=sum(1 for p in m["properties"] if p["name"].startswith("refines ")),
    )


def const_refs(expr):
    refs = set()
    walk(expr, lambda n: refs.add(n["Const"]) if isinstance(n, dict) and isinstance(n.get("Const"), int) else None)
    return refs


def dependent(ir_a, ir_b):
    """ty indices and const ids whose values differ between two IRs of one model at two values of a constant"""
    if len(ir_a["tys"]) != len(ir_b["tys"]) or len(ir_a["consts"]) != len(ir_b["consts"]):
        return None
    consts = {i for i, (a, b) in enumerate(zip(ir_a["consts"], ir_b["consts"])) if a != b}
    grew = True
    while grew:                  # and the consts computed from them, `N - 1` as a range's bound
        grew = False
        for i, c in enumerate(ir_a["consts"]):
            if i not in consts and const_refs(c["value"]) & consts:
                consts.add(i)
                grew = True
    tys = {i for i, (a, b) in enumerate(zip(ir_a["tys"], ir_b["tys"]))
           if a != b or isinstance(a, dict) and "Range" in a and {a["Range"]["lo"], a["Range"]["hi"]} & consts}
    return tys, consts


QUANTIFIERS = ("Quant", "SetOf", "SeqOf", "SumOf", "MapOf")      # Expr kinds whose binders range over a domain
CHOICES = ("Choose", "OneOf", "Random")                          # a choice of one value: not a quantifier domain


def binder_domains(node):
    """(domain, is a quantifier) for every binder below node: quantifiers, comprehensions, temporal `all`/`any`
    and fairness binders count; `choose`, `any x in ..` steps and random choices do not"""
    out = []

    def visit(n):
        if not isinstance(n, dict):
            return
        for tag, v in n.items():
            if tag in QUANTIFIERS + CHOICES and isinstance(v, dict):
                pairs = [b[1] for b in v.get("binders", [])] + ([v["domain"]] if "domain" in v else [])
                out.extend((d, tag in QUANTIFIERS) for d in pairs)
            elif tag in ("All", "Any") and isinstance(v, list) and len(v) == 3 and isinstance(v[1], dict):
                out.append((v[1], True))
            elif tag == "binders" and isinstance(v, list):
                out.extend((b[1], True) for b in v if isinstance(b, list) and len(b) == 2 and isinstance(b[1], dict))
    walk(node, visit)
    return out


def ir_class(ir_a, ir_b):
    """`l1-build.md` §8 exit 8, read with `plan.md` §1 item 2: the constant is process-count when it is in a
    bound of a range type that is the key type of a map or a set, or the domain of a quantifier, a
    comprehension or a fairness binder, or a quantifier ranges over a set computed from it (`all i in 1..=c`);
    data-parametric otherwise. Returns (class, why). A choice (`choose`, `any x in 0..=c` as a step, a random
    choice) picks a value and does not count; `why` notes it."""
    dep = dependent(ir_a, ir_b)
    if dep is None:
        return "unclassified", "the two IRs differ in shape"
    tys, consts = dep

    def involves(t, depth=0):
        if t in tys:
            return True
        k = ir_a["tys"][t]
        if depth < 4 and isinstance(k, dict) and "Tuple" in k:
            return any(involves(x, depth + 1) for x in k["Tuple"])
        return False
    why, noted = [], []
    for k in ir_a["tys"]:
        if isinstance(k, dict) and "Map" in k and involves(k["Map"][0]):
            why.append(f"key type {ty_name(ir_a, k['Map'][0])}")
        if isinstance(k, dict) and "Set" in k and involves(k["Set"]):
            why.append(f"set of {ty_name(ir_a, k['Set'])}")
    for part in ("fns", "actions", "model"):
        for d, quantifier in binder_domains(ir_a[part]):
            (tag, v), = d.items()
            if tag == "Type" and involves(v):
                (why if quantifier else noted).append(f"{'quantifier' if quantifier else 'choice (not counted)'} over {ty_name(ir_a, v)}")
            elif tag in ("Set", "Seq") and const_refs(v) & consts:
                (why if quantifier else noted).append("quantifier over a set computed from it" if quantifier
                                                      else "choice over a set computed from it (not counted)")
    why, noted = list(dict.fromkeys(why)), list(dict.fromkeys(noted))
    return ("process-count" if why else "data-parametric"), "; ".join(why + noted)


# ------------------------------------------------------------------------------------------------ NV0
def forms(text):
    """top-level s-expressions of a script"""
    out, depth, start, i, n = [], 0, None, 0, len(text)
    while i < n:
        c = text[i]
        if c == ";":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if c in "\"|":
            j = text.find(c, i + 1)
            i = n if j < 0 else j
        elif c == "(":
            if depth == 0:
                start = i
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                out.append(text[start:i + 1])
        i += 1
    return out


def sections(text):
    parts = re.split(r"^warning: solver returned unknown for (.*): stand-in\n", text, flags=re.M)
    for i in range(1, len(parts), 2):
        seg = parts[i + 1].split("(reset)")[-1]
        if "(check-sat)" in seg:
            yield parts[i], seg.split("(check-sat)")[0]


def with_marker(text, model):
    """the file with `inductive = [declared.., State::spock_tt]` in MODEL; the encoder then sends, per
    `init` branch, a script that asserts the constraints of the initial state"""
    if not re.search(r"impl State \{", text):
        return None
    out = re.sub(r"(impl State \{\n)", lambda m: m.group(1) + f"    fn {MARK}(self) -> Bool {{ self == self }}\n", text, count=1)
    blk = raw_block(out, model)
    decl = re.search(r"\n\s*inductive = \[(.*?)\];", blk, re.S)
    kept = decl.group(1).strip() + ", " if decl else ""
    new = re.sub(r"\n\s*inductive = \[.*?\];", "", blk, flags=re.S)
    new = re.sub(r"\n\s*rankings = \[.*?\n    \];", "", new, flags=re.S)
    ins = f"\n    inductive = [{kept}State::{MARK}];"
    base = re.match(r"model \w+ \{\s*\.\.\w+;", new)
    new = new[:base.end()] + ins + new[base.end():] if base else new.replace("{", "{" + ins, 1)
    return out.replace(blk, new)


def z3(script, timeout=pins.NV0_Z3_S):
    try:
        r = subprocess.run(["z3", "-in", "-smt2", f"-T:{timeout}"], input=script, capture_output=True, text=True,
                           timeout=timeout + 10)
    except subprocess.TimeoutExpired:
        return "timeout"
    words = r.stdout.split()
    return words[0] if words else "no solver output"


def nv0(spock, path, model, text, unbound):
    """(case, result) of NV0 by `l1-build.md` §4's cases, on the encoder's own init scripts"""
    marked = with_marker(text, model)
    if marked is None:
        return "-", "not run: no `impl State`"
    fd, mpath = tempfile.mkstemp(suffix=".spock", dir=spock.work)
    os.close(fd)
    try:
        with open(mpath, "w") as f:
            f.write(marked)
        dump = spock.dump(mpath, model)
    finally:
        os.unlink(mpath)
    scripts = []
    for title, seg in sections(dump):
        if MARK not in title or " establishes " not in title or "exclude" in title:
            continue
        fs = [x for x in forms(seg) if not x.startswith(("(get-", "(set-option"))]
        if any(x.startswith("(declare-const s_cur") for x in fs):
            continue
        scripts.append(fs[:-1])          # the negated goal removed
    if not scripts:
        return "-", "not run: no init script"
    if not unbound:
        res = [z3("\n".join(s) + "\n(check-sat)\n") for s in scripts]
        if "sat" in res:
            return "1", "holds"
        if all(r == "unsat" for r in res):
            return "1", "fails"
        return "1", "undecided: " + ", ".join(sorted(set(res)))
    # unbound constants: each branch is assumptions (A), then `s_next` and its definition, then the rest
    prefix, negs, skolem = None, [], False
    for s in scripts:
        i = next(k for k, x in enumerate(s) if x.startswith("(declare-const s_next"))
        prefix = s[:i]
        decls = [x for x in s[i:] if x.startswith("(declare-")]
        asserts = [x[len("(assert"):-1].strip() for x in s[i:] if x.startswith("(assert")]
        if any(x.startswith("(declare-fun") for x in decls):
            return "3", "not run: a skolem function"
        if len(decls) == 1 and asserts and asserts[0].startswith("(= s_next "):
            body = " ".join(asserts[1:]) or "true"
            negs.append(f"(assert (let ((s_next {asserts[0][len('(= s_next '):-1].strip()})) (not (and true {body}))))")
        else:
            skolem = True
            binder = " ".join("(" + " ".join(d[1:-1].split()[1:]) + ")" for d in decls)
            negs.append(f"(assert (forall ({binder}) (not (and {' '.join(asserts)}))))")
    r = z3("\n".join(prefix + negs) + "\n(check-sat)\n")
    case = "3" if skolem else "2"
    return case, "holds" if r == "unsat" else ("fails" if not skolem else "fails (case 3)") if r == "sat" else f"undecided: {r}"


# ---------------------------------------------------------------------------------------------- prove
def prove_columns(j, rc, err):
    if j is None:
        return dict(prove="timeout" if err == "timeout" else "error", prove_detail=(err or "no JSON report").replace("\n", " "),
                    encodable="unknown", unchecked="-", failing_kinds="-", failing="-",
                    cti="-", prove_exit=rc if rc is not None else "-")
    k = j["outcome"]["kind"]
    fl = j.get("failures", [])
    reach = [f.get("reachability", {}).get("kind", "none") for f in fl]
    detail = f"{j.get('proved')}/{j.get('obligations')}" + (f", {j.get('unknown')} unknown" if j.get("unknown") else "")
    # The post-NV0 prerequisite can stop the proof before induction starts.
    for unknown in j.get("unknowns", []):
        if unknown["kind"] == "init_nonempty":
            detail += f", init_nonempty: {unknown['reason']}"
    encodable = "yes"
    if k == "error":
        detail = j["outcome"].get("message") or "no JSON report"
        encodable = "unknown" if detail.startswith("z3 exited") else "no"
    return dict(
        prove=k, prove_detail=detail, encodable=encodable,
        unchecked=",".join(j.get("unchecked", [])) or "-",
        failing_kinds=",".join(sorted({f["kind"] for f in fl})) or "-",
        failing=" | ".join(f["label"] for f in fl) or "-",
        cti=",".join(f"{r}:{reach.count(r)}" for r in sorted(set(reach))) or "-",
        prove_exit=rc,
    )


def check_columns(j, err):
    if j is None:
        return dict(explicit="timeout" if err == "timeout" else "error", explicit_name=err or "no JSON report", trace="-", distinct="-")
    o = j["outcome"]
    return dict(explicit=o["kind"], explicit_name=o.get("name") or o.get("message", "")[:60] or "-",
                trace=len(j["trace"]) if j.get("trace") else "-", distinct=j.get("distinct", "-"))


# ---------------------------------------------------------------------------------------------- table
COLUMNS = ["source", "file", "model", "model_hash", "checked_hash", "expect", "unbound", "int_consts", "constraints", "fields",
           "state_local", "symmetry", "view", "invariants", "step_properties", "deadlock", "class",
           "prove", "prove_detail", "prove_exit", "encodable", "unchecked", "failing_kinds", "failing", "cti",
           "candidate", "explicit", "explicit_name", "trace", "distinct",
           "nv0_case", "nv0", "nv0_syntactic",
           "temporal", "goals", "goal_state", "fairness", "fair_rule_a", "refines", "rankings", "agree", "in_v"]


def table_row(spock, path, model):
    text = open(path).read()
    blocks = model_blocks(text)
    row = dict(file=os.path.basename(path), model=model, model_hash=norm_hash(text, model),
               checked_hash=norm_hash(text, model, True), expect=setting(blocks, model, "expect") or "ok")
    ir, err = spock.ir(path, model)
    row["int_consts"] = " ".join(f"{c}={v}" for c, v in own_bindings(text, model)) or "-"
    if ir is None:
        row["unbound"] = err or "?"
        row.update({k: "?" for k in ("constraints", "fields", "state_local", "symmetry", "view", "deadlock")})
        row.update(invariants=len(items(setting(blocks, model, "invariants"))),
                   step_properties=len(items(setting(blocks, model, "step_properties"))))
        row["class"] = "unbound"
    else:
        m = ir["model"]
        fname = lambda i: ir["fns"][i]["name"]
        row.update(
            unbound="-", **{"class": "bound"},
            constraints=",".join(fname(i) for i in m["constraints"]) + ("+step" * bool(m["step_constraints"])) or "-",
            fields="; ".join(state_fields(ir)),
            state_local="yes" if ir["types"][ir["state"]]["span"]["file"] == 0 else "no",
            symmetry="yes" if m["symmetry"] else "no", view="yes" if m.get("view") is not None else "no",
            invariants=len(m["invariants"]), step_properties=len(m["step_properties"]),
            deadlock="yes" if m["deadlock"] else "no", nv0_syntactic=nv0_syntactic(ir),
            **liveness_columns(ir))
    j, rc, perr = spock.prove(path, model)
    row.update(prove_columns(j, rc, perr))
    live = (j or {}).get("liveness") or {}
    row["rankings"] = "yes" if live else "no"
    row["agree"] = live.get("agree", "-") if live else "-"
    # a prove-candidate: the proof fails and triage does not find every failure's pre-state reachable
    all_reachable = {part.split(":")[0] for part in row["cti"].split(",")} == {"reachable"}
    row["candidate"] = "yes" if row["prove"] == "failed" and not all_reachable else "no"
    if row["prove"] == "failed":
        c, _, cerr = spock.check(path, model)
        row.update(check_columns(c, cerr))
    row["nv0_case"], row["nv0"] = nv0(spock, path, model, text, unbound=ir is None)
    # list V (`liveness-and-lean.md` §9): a temporal property, encodable, every fairness condition `next` or a
    # sub-action of it by rule A (VC 5 itself runs only with rankings), and a goal that lowers to Temporal::State
    row["in_v"] = "yes" if (row.get("temporal", 0) and row["encodable"] == "yes" and row.get("fair_rule_a") == "yes"
                            and row.get("goal_state", 0)) else "no"
    return row


def corpus_models(specs, only):
    for p in sorted(os.listdir(specs)):
        if p.endswith(".spock") and (not only or re.search(only, p)):
            text = open(os.path.join(specs, p)).read()
            for name in model_blocks(text):
                yield os.path.join(specs, p), name


def guarded(fn, ident, *args):
    """one row; an exception of this script is the row's `prove_detail`, not the end of the run"""
    try:
        return fn(*args)
    except Exception as e:          # noqa: BLE001 -- a defect of this script, recorded per row
        return dict(ident, prove="script-error", prove_detail=f"{type(e).__name__}: {e}"[:200])


def write_tsv(path, columns, rows):
    with open(path, "w") as f:
        f.write("\t".join(columns) + "\n")
        for r in rows:
            r.setdefault("source", "current")
            f.write("\t".join(str(r.get(c, "-")).replace("\t", " ").replace("\n", " ") for c in columns) + "\n")


def table(a):
    with tempfile.TemporaryDirectory(prefix="corpus-") as work:
        measure_table(a, Spock(a.spock, a.specs, work))


def measure_table(a, spock):
    todo = list(corpus_models(a.specs, a.only))
    rows = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(lambda pm: guarded(table_row, dict(file=os.path.basename(pm[0]), model=pm[1]), spock, *pm), todo):
            rows.append(r)
            print(r["file"], r["model"], r["prove"], r.get("nv0", r["prove_detail"]), file=sys.stderr, flush=True)
    write_tsv(a.out, COLUMNS, rows)


# ----------------------------------------------------------------------------------------------- lift
U_COLUMNS = ["source", "variant", "file", "model", "const", "value", "consts_in_model", "class", "why", "cap", "model_hash",
             "prove", "prove_detail", "encodable", "unchecked", "failing_kinds", "failing", "nv0_case", "nv0",
             "symbolic", "triage", "witness", "list"]


def lifted_text(text, model, c, v, cap):
    blk = raw_block(text, model)
    new = BINDING.sub(lambda m: "" if m[1] == c else m[0], strip_comments(blk))
    if re.search(r"assumptions = \[", new):
        new = re.sub(r"assumptions = \[", "assumptions = [spock_lift_ok, ", new, count=1)
    else:
        base = re.match(r"model \w+ \{\s*\.\.\w+;", new)
        ins = "\n    assumptions = [spock_lift_ok];"
        new = new[:base.end()] + ins + new[base.end():] if base else new.replace("{", "{" + ins, 1)
    new = re.sub(r"\bexpect\s*=[^;]*;", "", new, flags=re.M)
    low = 1 if v >= 1 else 0
    return text.replace(blk, new) + f"\nfn spock_lift_ok() -> Bool {{ {c} >= {low} && {c} <= {cap} }}\n"


def rebound_text(text, model, c, k):
    """the lifted variant with the constant bound again to k"""
    return re.sub(r"(^model " + re.escape(model) + r" \{(?:\s*\.\.\w+;)?)",
                  lambda g: g.group(1) + f"\n    const {c} = {k};", text, count=1, flags=re.M)


def write(path, text):
    with open(path, "w") as f:
        f.write(text)
    return path


def lift_one(spock, work, path, model, c, v, n):
    text = open(path).read()
    name = f"{os.path.basename(path)[:-6]}__{model}__{c}.spock"
    out = os.path.join(work, name)
    row = dict(variant=name, file=os.path.basename(path), model=model, const=c, value=v, consts_in_model=n)
    # the class, by the IR at two values of c
    blk = raw_block(text, model)
    irs = []
    for k in (v, v + 1):
        alt = text.replace(blk, BINDING.sub(lambda m: f"const {c} = {k};" if m[1] == c else m[0], strip_comments(blk)))
        tmp = write(os.path.join(work, "ir", f"{name[:-6]}__{k}.spock"), alt)
        irs.append(spock.ir(tmp, model)[0])
    row["class"], row["why"] = ir_class(*irs) if all(irs) else ("unclassified", "no IR")
    cap_name = "none"
    for cn, cap in LADDER:
        write(out, lifted_text(text, model, c, v, cap))
        j, rc, perr = spock.prove(out, model, graded=False)
        sym = {}
        row["symbolic"] = "not run: proof unavailable"
        if j and "integer overflow" in j["outcome"].get("message", ""):
            continue
        if j is None or j["outcome"]["kind"] == "error":
            cap_name = cn
            break
        nopre = [f for f in j.get("failures", []) if "pre" not in f and "init#" in f["label"]]
        if any(f["kind"] == "well_defined" for f in nopre):
            row["symbolic"] = "not run: init ill-defined"
            continue
        check, _, err = spock.run(["check", out, "--model", model, *pins.SYMBOLIC], pins.CHECK_WALL_S)
        sym = check["outcome"] if check else {"kind": "unavailable", "message": err or "no JSON report"}
        row["symbolic"] = " ".join(sym[k] for k in ("kind", "name", "message", "reason") if sym.get(k))
        # An encoding refusal or a solver timeout is not an evaluation counterexample.
        if sym["kind"] == "error" and (check.get("trace") or "integer overflow" in sym["message"]):
            continue
        cap_name = cn
        break
    row["cap"] = cap_name
    row["model_hash"] = norm_hash(open(out).read(), model)
    row.update(prove_columns(j, rc, perr))
    nopre = [f for f in (j or {}).get("failures", []) if "pre" not in f and "init#" in f.get("label", "")]
    if cap_name == "none":
        row["prove"] = "no-cap"
    elif nopre:
        row["prove"] = "init-fails"
    row["nv0_case"], row["nv0"] = nv0(spock, out, model, open(out).read(), unbound=True) if row["encodable"] == "yes" else ("-", "not run: " + row["prove"])
    # U-R: false at a small admitted value
    row["triage"], row["witness"] = "-", "-"
    if row["prove"] in ("failed", "unknown", "timeout", "init-fails"):
        verdicts, cls, wit = [], "target", ""
        if row["prove"] == "init-fails":
            cls, wit = "U-R", "init: " + nopre[0]["label"]
        elif sym.get("kind") in ("invariant", "step_property"):
            cls, wit = "U-R", "symbolic: " + row["symbolic"]
        low = 1 if v >= 1 else 0
        for k in list(dict.fromkeys([low, low + 1, 2, 3]))[:TRIAGE_VALUES]:
            tmp = write(os.path.join(work, "triage", f"{name[:-6]}__{k}.spock"), rebound_text(open(out).read(), model, c, k))
            cj, _, cerr = spock.check(tmp, model, timeout=pins.TRIAGE_WALL_S)
            kind = cj["outcome"]["kind"] if cj else ("timeout" if cerr == "timeout" else "error")
            detail = ""
            if kind in ("failed", "error"):
                detail = ": " + ((cj["outcome"].get("message") if cj else cerr) or "no diagnostic")
            verdicts.append(f"{k}:{kind}{detail}")
            if kind in ("invariant", "step_property") and cls == "target":
                nm = (cj or {}).get("outcome", {}).get("name") or ""
                cls, wit = "U-R", f"{c} = {k}: {kind} {nm}"[:90]
        row["triage"], row["witness"] = " ".join(verdicts), wit or "-"
        row["list"] = "U-R" if cls == "U-R" else "U-A" if row["class"] == "data-parametric" else "U-B" if row["class"] == "process-count" else "U-?"
    elif row["prove"] == "proved":
        row["list"] = "U-control"
    else:
        row["list"] = "not encodable" if row["encodable"] == "no" else "unavailable"
    return row


def lift(a):
    os.makedirs(os.path.join(a.work, "ir"), exist_ok=True)
    os.makedirs(os.path.join(a.work, "triage"), exist_ok=True)
    spock = Spock(a.spock, a.specs, a.work)
    todo = []
    for path, model in corpus_models(a.specs, a.only):
        b = own_bindings(open(path).read(), model)
        todo += [(path, model, c, v, len(b)) for c, v in b]
    rows = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(lambda t: guarded(lift_one, dict(variant=f"{os.path.basename(t[0])[:-6]}__{t[1]}__{t[2]}.spock", file=os.path.basename(t[0]), model=t[1], const=t[2]), spock, a.work, *t), todo):
            rows.append(r)
            print(r["variant"], r.get("class", r["prove_detail"]), r["prove"], r.get("list"), file=sys.stderr, flush=True)
    write_tsv(a.out, U_COLUMNS, rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("table")
    t.add_argument("spock")
    t.add_argument("specs")
    t.add_argument("out")
    u = sub.add_parser("lift")
    u.add_argument("spock")
    u.add_argument("specs")
    u.add_argument("work")
    u.add_argument("out")
    for p in (t, u):
        pins.add_option(p)
        p.add_argument("--jobs", type=int, default=pins.JOBS)
        p.add_argument("--only", default="")
    a = ap.parse_args()
    a.spock = os.path.abspath(a.spock)
    pins.verify(a.spock, a.pins)
    a.specs = os.path.abspath(a.specs)
    {"table": table, "lift": lift}[a.cmd](a)


if __name__ == "__main__":
    main()
