#!/usr/bin/env python3
"""TLA+-level mutants of the refinements in tlc/examples (F0016): does the certificate
pipeline agree with TLC's own refinement check on specs it was not written against?

usage: [TLA_LIBRARY=DIR] tla_mutants.py TLCCERT EXAMPLES_CHECKOUT TLA2TOOLS_JAR OUT [EXAMPLE.json...]

Code mutants change one operator occurrence in the implementation module (the example's
`mutate` region, from the `from` line up to the `to` line, comments skipped): = and #,
\\in and \\notin, > and >=, < and <=, TRUE and FALSE, \\cup and \\cap, each both ways. Fairness mutants (for
examples with `fairness_formulas`) drop one fairness condition, concrete or abstract, or
flip its strength (WF and SF): a dropped condition's wrapper operator is renamed so it labels
nothing TLC checks, and the reference check uses `SpecV`, the spec with the changed fairness
(on the abstract side, `Refines` is against the abstract wrapper's `SpecV`). Constant
mutants change the constants in every config of the example.

Each mutant is dumped (dump.py); one TLC rejects with an evaluation error is invalid and
skipped. Any other dump failure, a timeout, or fewer than MIN_VALID valid mutants fails the run. For each valid mutant: if TLC's check holds,
the pipeline must emit a certificate that tlccert passes; if it is violated, emit.py must
refuse and the certificate it writes with --force must fail tlccert. Anything else is a
disagreement; the script exits 1 on any.
"""
import json, os, random, re, shutil, subprocess, sys, tempfile

OPS = [
    ("eq", re.compile(r"(?<=\s)=(?=\s)"), "#"),
    ("neq", re.compile(r"(?<=\s)#(?=\s)"), "="),
    ("in", re.compile(r"\\in\b"), r"\\notin"),
    ("notin", re.compile(r"\\notin\b"), r"\\in"),
    ("gt", re.compile(r"(?<=\s)>(?=\s)"), ">="),
    ("lt", re.compile(r"(?<=\s)<(?=\s)"), "<="),
    ("true", re.compile(r"\bTRUE\b"), "FALSE"),
    ("false", re.compile(r"\bFALSE\b"), "TRUE"),
    ("ge", re.compile(r"(?<=\s)>=(?=\s)"), ">"),
    ("le", re.compile(r"(?<=\s)(<=|=<)(?=\s)"), "<"),
    ("cup", re.compile(r"\\(cup|union)\b"), r"\\cap"),
    ("cap", re.compile(r"\\(cap|intersect)\b"), r"\\cup"),
]
PER_EXAMPLE = int(os.environ.get("TLA_MUTANTS_PER_EXAMPLE", "7"))
TIMEOUT = int(os.environ.get("TLA_MUTANT_TIMEOUT", "300"))
# At least this many valid mutants, so that a broken setup (every mutant "invalid") fails.
MIN_VALID = int(os.environ.get("TLA_MUTANTS_MIN_VALID", "65"))
# The TLC errors that mean the mutated spec cannot be evaluated.
TLC_REJECTS = re.compile(r"^TLC on \S+ failed: .*(Attempted to|The error occurred when TLC was "
                         r"evaluating|TLC was unable to fingerprint|not enumerable)")


def sites(text, frm, to):
    """(line, start, end, op, replacement) for each operator occurrence in the region."""
    lines = text.split("\n")
    a = next(i for i, l in enumerate(lines) if l.startswith(frm))
    b = next(i for i, l in enumerate(lines) if i > a and l.startswith(to))
    # Skip the initial predicate's own definition: x = v or x \in S there becomes an
    # unbounded set of initial states, which TLC cannot enumerate.
    a += 1
    while a < b and (lines[a][:1].isspace() or not lines[a].strip()):
        a += 1
    out, block = [], False
    for i in range(a, b):
        code = lines[i]
        if block or "(*" in code:
            block = "*)" not in code
            continue
        code = code.split("\\*")[0]
        for name, rx, rep in OPS:
            for m in rx.finditer(code):
                if not unbounding(code[:m.start()], name):
                    out.append((i, m.start(), m.end(), name, rep))
    return lines, out


def unbounding(before, op):
    """True where the mutant would leave a variable or a bound unbounded, so TLC can only
    reject it: x' = e and ![k] = e (an EXCEPT) under = / #, and quantifier, set-former and
    function bounds under \\in / \\notin."""
    b = before.rstrip()
    if op in ("eq", "neq"):
        return b.endswith("'") or re.search(r"!(\[[^\]]*\]|\.\w+)+$", b) is not None
    if op in ("in", "notin"):
        return b.endswith("'") or re.search(r"(\\[AE]|CHOOSE|[\[{,])\s*[\w\s,<>]*$", b) is not None
    return False


def code_mutants(ex, examples):
    m = ex["mutate"]
    src = next(os.path.join(examples, s, m["module"] + ".tla") for s in ex["sources"]
               if os.path.exists(os.path.join(examples, s, m["module"] + ".tla")))
    lines, ss = sites(open(src).read(), m["from"], m["to"])
    rnd = random.Random(m["module"])  # fixed per module: the same mutants on every run
    for (i, s, e, name, rep) in sorted(rnd.sample(ss, min(PER_EXAMPLE, len(ss)))):
        new = list(lines)
        new[i] = lines[i][:s] + rep.replace("\\\\", "\\") + lines[i][e:]
        yield f"{name}@{i + 1}.{s + 1}", {m["module"] + ".tla": "\n".join(new)}, {}, lines[i].strip()


def strength(formula, strong):
    return formula.replace("WF_vars", "SF_vars") if strong else formula


def spec_v(safety, formulas, conds, modes):
    """`SpecV`: the safety part and each condition's formula at its mode's strength; a
    condition whose mode is "drop" is left out. Returns the definition and the new list of
    conditions (strengths updated, dropped ones removed)."""
    fair, out = [], []
    for c in conds:
        mode = modes.get(c["op"], "keep")
        if mode == "drop":
            continue
        strong = c["strong"] if mode == "keep" else mode == "strong"
        fair.append(strength(formulas[c["op"]], strong))
        out.append(dict(c, strong=strong))
    return f"SpecV == {safety} /\\ " + " /\\ ".join(fair or ["TRUE"]) + "\n", out


def variants(ex, f):
    """(tag, helper modes, spec modes, cfg substitutions): each concrete condition dropped,
    weakened (strong) or strengthened (weak); each abstract condition dropped, weakened, or
    strengthened; each set of constants. Dropping or weakening a concrete condition, or
    strengthening an abstract one, may break the refinement; the others keep it."""
    for side, conds in (("helper", ex["helpers"]), ("spec", ex["spec"] if "spec" in f else [])):
        for c in conds:
            op = c["op"]
            yield (f"{side}_drop_{op}", side, {op: "drop"}, [])
            yield (f"{side}_{'weaken' if c['strong'] else 'strengthen'}_{op}", side,
                   {op: "weak" if c["strong"] else "strong"}, [])
    for k in f.get("constants", []):
        yield (f"const_{k['tag']}", None, {}, k["subs"])


def fairness_mutants(ex, ex_dir):
    f = ex.get("fairness_formulas")
    if not f:
        return
    def read(name):
        return open(os.path.join(ex_dir, name)).read()
    conc, ref = read(ex["concrete"] + ".tla"), read(ex["reference_cfg"] + ".cfg")
    for tag, side, modes, subs in variants(ex, f):
        files, patch, what = {}, {}, tag
        if side == "helper":
            v, patch["helpers"] = spec_v(f["safety"], f["helpers"], ex["helpers"], modes)
            w = conc.replace("====", v + "====")
            for op, m in modes.items():
                if m == "drop":
                    w = re.sub(rf"\b{op}\b", "Dropped" + op[len("Fair"):], w)
            files[ex["concrete"] + ".tla"] = w
            files[ex["reference_cfg"] + ".cfg"] = re.sub(r"SPECIFICATION \w+", "SPECIFICATION SpecV", ref)
            what = v.strip()
        elif side == "spec":
            # The abstract wrapper gets SpecV, and the concrete wrapper's reference check
            # (`Refines`) is against it.
            v, patch["spec"] = spec_v(f["abstract_safety"], f["spec"], ex["spec"], modes)
            a = read(ex["abstract"] + ".tla").replace("====", v + "====")
            for op, m in modes.items():
                if m == "drop":
                    a = re.sub(rf"\b{op}\b", "Dropped" + op[len("Fair"):], a)
            files[ex["abstract"] + ".tla"] = a
            files[ex["concrete"] + ".tla"] = re.sub(r"Refines == Abs!\w+", "Refines == Abs!SpecV", conc)
            what = "abstract " + v.strip()
        else:
            for name in os.listdir(ex_dir):
                if name.endswith(".cfg"):
                    text = read(name)
                    for a, b in subs:
                        text = text.replace(a, b)
                    files[name] = text
            what = "constants " + ", ".join(b for _, b in subs)
        yield tag, files, patch, what


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def check(tlccert, ex_path, examples, jar, d, name, files, patch):
    ex_dir = os.path.dirname(os.path.abspath(ex_path))
    ex = json.load(open(ex_path))
    mdir = os.path.join(d, name)
    shutil.rmtree(mdir, ignore_errors=True)
    shutil.copytree(ex_dir, mdir, ignore=shutil.ignore_patterns("*.json"))
    for f, text in files.items():
        open(os.path.join(mdir, f), "w").write(text)
    ex.update(patch, instances_at_most=True, name=f"{ex['name']} [{name}]")
    ex.pop("expect", None)
    mex = os.path.join(mdir, "example.json")
    json.dump(ex, open(mex, "w"))
    world, cert = os.path.join(d, name + ".world.json"), os.path.join(d, name + ".json")
    here = os.path.dirname(os.path.abspath(__file__))
    try:
        r = run([sys.executable, os.path.join(here, "dump.py"), mex, examples, jar, world], timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "timeout", "dump over the time limit"
    if r.returncode != 0:
        # TLC rejecting the mutant (an evaluation error in the mutated spec) is not a
        # verdict. Any other failure (a missing module, Java, a changed jar, a dump.py
        # check) is reported and fails the run.
        msg = (r.stdout + r.stderr).strip()
        if TLC_REJECTS.search(msg.splitlines()[0]):
            return "invalid", msg.splitlines()[0][:160]
        return "dump refused", msg[-300:]
    wj = json.load(open(world))
    verdict = wj["stats"]["reference"]["verdict"]
    e = run([sys.executable, os.path.join(here, "emit.py"), world, cert])
    if e.returncode == 0:
        ok = ": pass" in run([tlccert, "--world", world, cert]).stdout
        # How much a certified mutant exercises the ranking: its states, fairness
        # instances (spec / helpers) and the ranking's depth.
        depth = re.search(r"depth (\d+)", e.stdout)
        outcome = ("certified" if ok else "emitted, tlccert fails") + (
            f" [{len(wj['concrete']['succ'])} states, {len(wj['spec'])}/{len(wj['helpers'])}"
            f" instances, depth {depth.group(1) if depth else '?'}]")
    else:
        run([sys.executable, os.path.join(here, "emit.py"), "--force", world, cert])
        forced = ": pass" in run([tlccert, "--world", world, cert]).stdout
        outcome = "forced certificate passes" if forced else "refused"
    agree = (verdict, outcome.split(" [")[0]) in {("holds", "certified"), ("violated", "refused")}
    return ("agree" if agree else "DISAGREE"), f"TLC {verdict}; pipeline {outcome}"


def main():
    # dump.py runs TLC in a scratch directory: relative paths would not resolve there.
    tlccert, examples, jar, out = (os.path.abspath(a) for a in sys.argv[1:5])
    paths = sys.argv[5:] or sorted(
        os.path.join(r, f) for r, _, fs in os.walk("tlc/examples") for f in fs
        if f.endswith(".json") and "mutate" in json.load(open(os.path.join(r, f))))
    os.makedirs(out, exist_ok=True)
    rows, tally = [], {}
    for p in paths:
        ex = json.load(open(p))
        b = os.path.basename(p)[:-5]
        d = tempfile.mkdtemp(prefix=b + "-", dir=out)
        muts = list(code_mutants(ex, examples)) + list(fairness_mutants(ex, os.path.dirname(p)))
        for name, files, patch, what in muts:
            kind, why = check(tlccert, p, examples, jar, d, name, files, patch)
            tally[kind] = tally.get(kind, 0) + 1
            rows.append((b, name, what, kind, why))
            print(f"{b} {name}: {kind} ({why}) | {what}", flush=True)
    with open(os.path.join(out, "tla_mutants.md"), "w") as f:
        f.write("| example | mutant | changed | result | detail |\n|---|---|---|---|---|\n")
        for r in rows:
            f.write("| " + " | ".join(x.replace("|", "\\|") for x in r) + " |\n")
    print("TLA+ mutants: " + ", ".join(f"{k} {v}" for k, v in sorted(tally.items())))
    valid = tally.get("agree", 0) + tally.get("DISAGREE", 0)
    if valid < MIN_VALID:
        print(f"only {valid} valid mutants, fewer than {MIN_VALID}")
    sys.exit(1 if valid < MIN_VALID or set(tally) - {"agree", "invalid"} else 0)


if __name__ == "__main__":
    main()
