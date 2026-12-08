#!/usr/bin/env python3
"""Seeded wrong certificates (F0014): each must fail `spockcert`.

usage: cert_mutants.py SPOCKCERT CERT.json WORKDIR [IR.json]

Writes one mutant per kind that applies to the certificate and checks that `spockcert`
rejects each (with `--ir IR.json` when given, which binds a pass to the source's IR); exits 1
if any mutant passes. Kinds: a node's representative replaced by
another's, an edge dropped, an edge redirected, an initial state dropped, a node's state
replaced, and (with fairness) every helper out of range or null, levels dropped at a ranked
node, and `q` cleared where the instance's action is enabled.
"""
import copy, json, os, subprocess, sys

spockcert, path, work = sys.argv[1:4]
ir = sys.argv[4] if len(sys.argv) > 4 else None
os.makedirs(work, exist_ok=True)
doc = json.load(open(path))
cert = doc["certificate"]
nodes, edges = cert["nodes"], cert["edges"]
mutants = {}

def mutant(name, f):
    d = copy.deepcopy(doc)
    if f(d["certificate"]) is not False:
        mutants[name] = d

def other_rep(c):
    reps = [json.dumps(n["rep"], sort_keys=True) for n in c["nodes"]]
    for i in range(len(reps)):
        for j in range(len(reps)):
            if reps[i] != reps[j]:
                c["nodes"][i]["rep"] = c["nodes"][j]["rep"]
                return
    return False

def drop_edge(c):
    for es in c["edges"]:
        if es:
            es.pop(0)
            return
    return False

def redirect_edge(c):
    for n, es in enumerate(c["edges"]):
        for e in es:
            for t in range(len(c["nodes"])):
                if t != e["to"] and c["nodes"][t]["state"] != c["nodes"][e["to"]]["state"]:
                    e["to"] = t
                    return
    return False

def drop_init(c):
    if not c["init"]:
        return False
    c["init"].pop()

def swap_state(c):
    if len(c["nodes"]) < 2:
        return False
    c["nodes"][0]["state"], c["nodes"][-1]["state"] = c["nodes"][-1]["state"], c["nodes"][0]["state"]

def drop_levels(c):
    # A node the check ranks with no level: the node rule fails. (Making every rank equal is
    # no mutant: where no edge between two components is a step of their helper, equal ranks
    # still pass, and rightly.)
    changed = False
    for f in c["fairness"]:
        for lv in f["levels"]:
            if lv:
                lv.clear()
                changed = True
    return changed or False

def clear_q(c):
    # `Q` false where the spec's action is enabled at the image: the node rule fails.
    changed = False
    for f in c["fairness"]:
        for k, q in enumerate(f["q"]):
            if q:
                f["q"][k] = False
                changed = True
    return changed or False

def bad_helper(c):
    changed = False
    for f in c["fairness"]:
        for lv in f["levels"]:
            for l in lv:
                l[1] = 10**6 if l[1] is not None else 0
                changed = True
    return changed or False


for name, f in [("other_rep", other_rep), ("drop_edge", drop_edge),
                ("redirect_edge", redirect_edge), ("drop_init", drop_init),
                ("swap_state", swap_state), ("drop_levels", drop_levels),
                ("clear_q", clear_q), ("bad_helper", bad_helper)]:
    mutant(name, f)

# Program-level mutants: the embedded IR edited to make a weaker claim (only `--ir` catches
# the first), or to make an evaluation fail where the check depends on it.
refs = doc["program"]["model"].get("refinements", [])
if ir and refs and refs[doc["certificate"]["refinement"]]["fairness"]:
    d = copy.deepcopy(doc)
    d["program"]["model"]["refinements"][d["certificate"]["refinement"]]["fairness"] = []
    d["certificate"]["fairness"] = []
    mutants["strip_spec_fairness"] = d
wrong = [i for i, f in enumerate(doc["program"]["fns"]) if f["params"] != 1]
if refs and refs[doc["certificate"]["refinement"]]["fairness"] and wrong:
    d = copy.deepcopy(doc)
    # A `changes` view that names a function of the wrong arity: every view call errors.
    for f in d["program"]["model"]["refinements"][d["certificate"]["refinement"]]["fairness"]:
        f["changes"] = wrong[0]
    mutants["erroring_view"] = d

# The model's own fairness dropped from the embedded program (run unbound): where the spec has
# fairness, the ranking leans on the helpers, so the check must fail without them.
if refs and refs[doc["certificate"]["refinement"]]["fairness"] and doc["program"]["model"]["fairness"]:
    d = copy.deepcopy(doc)
    d["program"]["model"]["fairness"] = []
    d["certificate"]["helpers"] = []
    mutants["drop_model_fairness"] = d

base = os.path.basename(path).removesuffix(".json")
# The certificate itself must pass, or every mutant is "caught" for nothing.
r = subprocess.run([spockcert] + (["--ir", ir] if ir else []) + [path], capture_output=True, text=True)
if ": pass" not in r.stdout:
    print(f"{base}: the certificate itself does not pass: {r.stdout.strip()}"); sys.exit(1)
escaped = []
for name, d in mutants.items():
    out = os.path.join(work, f"{base}__{name}.json")
    json.dump(d, open(out, "w"))
    # `erroring_view` must fail on `total`, not on the binding, so it runs unbound; an unbound
    # pass exits non-zero, so "caught" is a verdict other than pass.
    bind = ["--ir", ir] if ir and name not in ("erroring_view", "drop_model_fairness") else []
    r = subprocess.run([spockcert] + bind + [out], capture_output=True, text=True)
    caught = ": pass" not in r.stdout
    print(f"{base} {name}: {'caught' if caught else 'ESCAPED'}: {r.stdout.strip()}")
    if not caught:
        escaped.append(name)
sys.exit(1 if escaped else 0)
