"""Experimental #200 observations. No scoring."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path


def guards(report):
    rows = report["coverage"]["guards"]
    if len(rows) != 2 or {g["require"] for g in rows} != {1, 2}:
        raise ValueError("expected both probe guards")
    for g in rows:
        if g["action"] != "State::probe" or g["part"] is not None:
            raise ValueError(g)
    return {g["require"]: g for g in rows}


def witness(g):
    reached = g["status"] == "reached"
    if reached != bool(g.get("trace")) or reached != bool(g.get("probe")):
        raise ValueError(g)
    if not reached:
        return "-"
    if g["probe"] != {"action": g["action"], "args": []}:
        raise ValueError(g)
    return g["trace"][-1]["state"]["x"]


def observe(binary, digest, model, seeds):
    def run(*args):
        if hashlib.sha256(binary.read_bytes()).hexdigest() != digest:
            raise SystemExit("Spock SHA-256 mismatch")
        return subprocess.check_output([
            binary, "check", "guards.spock", "--model", model, "--json",
            "--no-cache", "--workers", "1", "--cover", "guards", *args
        ], text=True)

    search = json.loads(run())
    if search["coverage"]["complete"] is not True:
        raise ValueError("incomplete search")
    reference = guards(search)
    args = ["--walk-seeds", f"0..{seeds}", "--walk-steps", "1"]
    full = run(*args).splitlines()
    brief = run(*args, "--walk-brief").splitlines()
    for seed, line, summary in zip(range(seeds), full, brief, strict=True):
        walk, ids = json.loads(line), json.loads(summary)
        if ids["seed"] != seed or ids["walk"] != walk["walk"]:
            raise ValueError("walk mismatch")
        actual = guards(walk)
        expected = sorted(g["id"] for g in actual.values() if g["status"] == "reached")
        reached = ids["reached"]
        if not isinstance(reached, list) or sorted(reached) != expected:
            raise ValueError(
                f"{model} seed {seed}: brief reached mismatch, expected {expected}, got {reached}"
            )
        for k, ref in sorted(reference.items()):
            g = actual[k]
            hit = ref["id"] in reached
            if g["id"] != ref["id"] or hit != (g["status"] == "reached"):
                raise ValueError(g)
            yield (model, seed, k, ref["id"], ref["status"], ref["form"], witness(ref),
                   g["status"], g["form"], witness(g), int(hit))


parser = argparse.ArgumentParser(allow_abbrev=False)
parser.add_argument("--experimental", action="store_true", required=True,
                    help="enable experimental guard observations")
parser.add_argument("binary", type=Path)
parser.add_argument("sha256")
options = parser.parse_args()
rows = [row for model, count in [("both", 3), ("fallback", 2)]
        for row in observe(options.binary, options.sha256, model, count)]
if not rows:
    raise SystemExit("no observations")
print("model seed require id search_status search_form search_x walk_status walk_form walk_x raw_hit")
for row in rows:
    print(*row)
