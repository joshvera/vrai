#!/usr/bin/env python3
"""Seeded wrong TLC certificates and worlds (F0016): each must fail `tlccert`.

usage: mutants.py TLCCERT DOC.json WORLD.json WORKDIR

DOC.json is what emit.py wrote; WORLD.json the dump it was made from. Certificate mutants
(checked with `--world WORLD.json`): a node's representative replaced by another's, an edge
dropped, an edge redirected, an initial state dropped, two nodes' states swapped, and (with
fairness) levels dropped, `q` cleared where the instance is enabled, helpers out of range.
World mutants (checked unbound, since the binding alone would catch them): the concrete
fairness dropped, strong helpers made weak, one node's image moved, a concrete edge
added whose image is no abstract step, every helper's label removed. A loader error counts
as escaped. Exits 1 if any passes.
"""
import copy, json, os, subprocess, sys

tlccert, path, world, work = sys.argv[1:5]
os.makedirs(work, exist_ok=True)
doc = json.load(open(path))
mutants = {}  # name -> (doc, bound)


def mutant(name, f, bound=True):
    d = copy.deepcopy(doc)
    if f(d) is not False:
        mutants[name] = (d, bound)


def other_rep(d):
    ns = d["certificate"]["nodes"]
    for i in range(len(ns)):
        for j in range(len(ns)):
            if ns[i]["rep"] != ns[j]["rep"]:
                ns[i]["rep"] = ns[j]["rep"]
                return
    return False


def drop_edge(d):
    for es in d["certificate"]["edges"]:
        if es:
            es.pop(0)
            return
    return False


def redirect_edge(d):
    c = d["certificate"]
    for es in c["edges"]:
        for e in es:
            for t in range(len(c["nodes"])):
                if t != e["to"]:
                    e["to"] = t
                    return
    return False


def drop_init(d):
    if not d["certificate"]["init"]:
        return False
    d["certificate"]["init"].pop()


def swap_state(d):
    ns = d["certificate"]["nodes"]
    if len(ns) < 2:
        return False
    ns[0]["state"], ns[-1]["state"] = ns[-1]["state"], ns[0]["state"]


def each_level(d, g):
    changed = False
    for f in d["certificate"]["fairness"]:
        changed |= g(f)
    return changed or False


def drop_levels(f):
    hit = [lv for lv in f["levels"] if lv]
    for lv in hit:
        lv.clear()
    return bool(hit)


def clear_q(f):
    hit = [k for k, q in enumerate(f["q"]) if q]
    for k in hit:
        f["q"][k] = False
    return bool(hit)


def bad_helper(f):
    hit = False
    for lv in f["levels"]:
        for l in lv:
            l[1] = 10**6 if l[1] is not None else 0
            hit = True
    return hit


def drop_helpers(d):
    if not d["world"]["helpers"] or not d["world"]["spec"]:
        return False
    d["world"]["helpers"] = []


def weaken_helpers(d):
    hs = [h for h in d["world"]["helpers"] if h["strong"]]
    for h in hs:
        h["strong"] = False
    return bool(hs) or False


def add_edge(d):
    # A concrete step the spec does not have: some image step is no abstract step.
    w = d["world"]
    n = len(w["concrete"]["succ"])
    for s in range(n):
        for t in range(n):
            if w["map"][t] != w["map"][s] and not any(e[0] == w["map"][t] for e in w["abstract"]["succ"][w["map"][s]]):
                w["concrete"]["succ"][s].append([t, 0])
                return
    return False


def drop_helper_label(d):
    # Every helper loses its label: no concrete fairness left to rank with.
    if not d["world"]["helpers"] or not d["world"]["spec"]:
        return False
    for h in d["world"]["helpers"]:
        h["labels"] = []


def move_image(d):
    w = d["world"]
    na = len(w["abstract"]["succ"])
    if na < 2:
        return False
    w["map"][0] = (w["map"][0] + 1) % na


for name, f in [("other_rep", other_rep), ("drop_edge", drop_edge),
                ("redirect_edge", redirect_edge), ("drop_init", drop_init),
                ("swap_state", swap_state)]:
    mutant(name, f)
for name, g in [("drop_levels", drop_levels), ("clear_q", clear_q), ("bad_helper", bad_helper)]:
    mutant(name, lambda d, g=g: each_level(d, g))
for name, f in [("drop_helpers", drop_helpers), ("weaken_helpers", weaken_helpers),
                ("move_image", move_image), ("add_edge", add_edge),
                ("drop_helper_label", drop_helper_label)]:
    mutant(name, f, bound=False)

base = os.path.basename(path).removesuffix(".json")
r = subprocess.run([tlccert, "--world", world, path], capture_output=True, text=True)
if ": pass" not in r.stdout:
    print(f"{base}: the certificate itself does not pass: {r.stdout.strip()}")
    sys.exit(1)
escaped = []
for name, (d, bound) in mutants.items():
    out = os.path.join(work, f"{base}__{name}.json")
    json.dump(d, open(out, "w"))
    r = subprocess.run([tlccert] + (["--world", world] if bound else []) + [out],
                       capture_output=True, text=True)
    # A loader error is not a rejection by the check.
    if ": error:" in r.stdout:
        print(f"{base} {name}: LOADER ERROR: {r.stdout.strip()[-160:]}")
        escaped.append(name)
        continue
    caught = ": pass" not in r.stdout
    print(f"{base} {name}: {'caught' if caught else 'ESCAPED'}: {r.stdout.strip()[-160:]}")
    if not caught:
        escaped.append(name)
sys.exit(1 if escaped else 0)
