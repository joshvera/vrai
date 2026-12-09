"""Seeded wrong symmetric certificates (F0015) must fail spockcert.

usage: cert_sym_mutants.py SPOCKCERT CERT.json IR.json OUTDIR
"""
import copy, json, os, subprocess, sys

spockcert, cert, ir, out = sys.argv[1:5]
os.makedirs(out, exist_ok=True)
base = json.load(open(cert))
c = base["certificate"]
assert c["version"] == 4 and c["group"], "expected a symmetric certificate"

def zero_pis(d):
    """The identity on every edge of the first node that needs a renaming."""
    for n, ps in enumerate(d["certificate"]["pis"]):
        if any(ps):
            d["certificate"]["pis"][n] = [0] * len(ps)
            return
    raise SystemExit("no edge needs a renaming")

def drop_node(d):
    for k in ("nodes", "edges", "pis"):
        d["certificate"][k].pop()

def drop_renaming(d):
    d["certificate"]["group"].pop()

def as_v3(d):
    """Without the group, the quotient read as a full graph."""
    del d["certificate"]["group"]
    d["certificate"]["version"] = 3

def retarget_edge(d):
    """One edge points at another node."""
    c = d["certificate"]
    for es in c["edges"]:
        if es:
            es[0] = (es[0] + 1) % len(c["nodes"])
            return

def drop_edge(d):
    c = d["certificate"]
    for n, es in enumerate(c["edges"]):
        if es:
            es.pop(); c["pis"][n].pop()
            return

def empty_inits(d):
    d["certificate"]["inits"] = []

def unclosed_group(d):
    """Drop a renaming that no edge uses, with the init pairs naming it: the group is no
    longer closed, so only the unfolding (not the loader's matching) can catch it."""
    c = d["certificate"]
    used = {g for ps in c["pis"] for g in ps}
    free = [g for g in range(1, len(c["group"]) + 1) if g not in used]
    if not free:
        raise SystemExit("every renaming is used")
    g = free[-1]
    del c["group"][g - 1]
    c["pis"] = [[h - (h > g) for h in ps] for ps in c["pis"]]
    c["inits"] = [[n, h - (h > g)] for n, h in c["inits"] if h != g]

# Dropping an init's non-identity renamings is not a mutant here: voting's initial
# state is fixed by every renaming, so the identity copy covers its orbit.
failed = 0
for mutate in (zero_pis, drop_node, drop_renaming, as_v3, retarget_edge, drop_edge,
               empty_inits, unclosed_group):
    d = copy.deepcopy(base)
    mutate(d)
    f = os.path.join(out, mutate.__name__ + ".json")
    json.dump(d, open(f, "w"))
    r = subprocess.run([spockcert, "--ir", ir, f], capture_output=True, text=True)
    # A crash is not a rejection: the checker must say `fail`, or refuse to load.
    said = r.stdout + r.stderr
    rejected = r.returncode != 0 and (": fail" in said or "error" in said.lower())
    print(f"{mutate.__name__}: {'fails' if rejected else 'NOT REJECTED'}: {said.strip()[:160]}")
    failed += not rejected
sys.exit(1 if failed else 0)
