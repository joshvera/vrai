"""Compare the experimental PR 215 fixtures with the pinned CLI's JSON reports."""

import json
import subprocess
import sys

spock, directory = sys.argv[1:]


def check(spec, model, distinct, invariant=None):
    command = [spock, "check", "--workers", "1", "--no-cache", "--json",
               "--model", model, spec + ".spock"]
    run = subprocess.run(command, cwd=directory, stdout=subprocess.PIPE, text=True)
    report = json.loads(run.stdout)
    outcome = {"kind": "invariant", "name": invariant} if invariant else {"kind": "ok"}
    if (run.returncode != int(bool(invariant)) or report["model"] != model
            or report["outcome"] != outcome or report["distinct"] != distinct
            or report["unchecked"]):
        sys.exit(f"{command} exited {run.returncode}: {run.stdout}")
    print(spec, model, invariant or "ok", distinct)
    return [step["state"] for step in report["trace"]]


check("flow", "own", 400)
trace = check("flow", "totals", 17, "Pair::totals")
empty = {"total": 0, "counts": [0, 0]}
updated = {"total": 1, "counts": [0, 1]}
if trace != [
    {"l": empty, "r": empty, "seen_l": 0, "seen_r": 0},
    {"l": updated, "r": empty, "seen_l": 0, "seen_r": 0},
    {"l": updated, "r": empty, "seen_l": 1, "seen_r": 0},
]:
    sys.exit(f"Unexpected totals trace: {trace}")
for state in trace:
    print("  counts", state["l"]["counts"], state["r"]["counts"],
          "saved totals", state["seen_l"], state["seen_r"])

check("tiny", "one_global_n1_k1", 22)
check("tiny", "one_local_n1_k1", 8)
for case, counts in [("local", (64, 16, 8)), ("global", (63, 19, 12)), ("bug", (43, 13, 9))]:
    for product, count in zip(("naive", "lock", "purge"), counts):
        invariant = "Naive::ni" if product == "naive" else "Lock::ni"
        check("tiny", f"{product}_{case}_n1_k1", count, None if case == "local" else invariant)

for spec, model, count, length in [
    ("bucket", "lock_global_n2_k3", 55, 3),
    ("guard", "lock_global_n1_k1", 20, 5),
]:
    trace = check(spec, model, count, "Lock::ni")
    replies = [(s["l"]["obs"], s["r"]["obs"]) for s in trace]
    if replies != [("Idle", "Idle")] * (length - 1) + [("AlreadyExists", "Created")]:
        sys.exit(f"Unexpected {spec} trace: {trace}")
    print("  replies", *replies[-1])
check("guard", "purge_global_n1_k1", 4)
