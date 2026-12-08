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

# Dropping an init's non-identity renamings is not a mutant here: voting's initial
# state is fixed by every renaming, so the identity copy covers its orbit.
failed = 0
for mutate in (zero_pis, drop_node, drop_renaming, as_v3):
    d = copy.deepcopy(base)
    mutate(d)
    f = os.path.join(out, mutate.__name__ + ".json")
    json.dump(d, open(f, "w"))
    r = subprocess.run([spockcert, "--ir", ir, f], capture_output=True, text=True)
    verdict = "fails" if r.returncode != 0 else "PASSES"
    print(f"{mutate.__name__}: {verdict}")
    failed += r.returncode == 0
sys.exit(1 if failed else 0)
