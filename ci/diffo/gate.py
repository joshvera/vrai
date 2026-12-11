#!/usr/bin/env python3
"""Gate on Diffo campaigns: reads every `<unit>.summary.json` under RUN_DIR (one directory per
backend) and fails unless the run is clean evidence to Diffo's standard.

    gate.py RUN_DIR KNOWN

Per unit and backend, all of:
  * every input was compared: `covered == classified == inputs`, nothing omitted, no
    incident, no generator incident (a crash or hang is no verdict, so it can't pass);
  * both sides accepted every input (the generator draws only i64 operands, so a rejection
    on either side is a fault of a driver);
  * every verdict is `agree`, except the findings KNOWN lists (`backend unit class a b`),
    each of which must still reproduce with exactly that witness: a fixed bug whose line
    stays in KNOWN fails the gate, so the list cannot go stale.
Prints one line per unit and backend, and the findings."""
import glob
import json
import os
import sys


def known_findings(path):
    out = set()
    for line in open(path):
        line = line.split("#")[0].strip()
        if line:
            backend, unit, cls, a, b = line.split()
            out.add((backend, unit, cls, a, b))
    return out


def main(run_dir, known_path):
    known = known_findings(known_path)
    seen, problems = set(), []
    summaries = sorted(glob.glob(os.path.join(run_dir, "*", "*", "*.summary.json")))
    if not summaries:
        sys.exit(f"no summaries under {run_dir}")
    for path in summaries:
        backend = os.path.relpath(path, run_dir).split(os.sep)[0]
        s = json.load(open(path))
        unit = s["unit"]
        where = f"{backend} {unit}"
        n = s["inputs"]
        if not (n and s["covered"] == s["classified"] == n):
            problems.append(f"{where}: {s['covered']} covered, {s['classified']} classified of {n} inputs")
        if s["omitted"] or s["incidents"] or s["generator_incidents"]:
            problems.append(f"{where}: omitted {s['omitted']}, incidents {s['incidents']}, "
                            f"generator incidents {s['generator_incidents']}")
        if s["cells"].get("accepted_covered") != n:
            problems.append(f"{where}: acceptance cells {s['cells']}")
        for cls, f in s["findings"].items():
            w = f["reduction"]["witness"]
            ops = w["value"]["record"]
            key = (backend, unit, cls, ops["a"]["int"], ops.get("b", {"int": "-"})["int"])
            seen.add(key)
            mark = "known" if key in known else "NEW"
            print(f"  {mark} {' '.join(key)}: spock {json.dumps(w['original'])}, "
                  f"Lean {json.dumps(w['lean'])} ({f['count']} inputs)")
            if key not in known:
                problems.append(f"{where}: finding {cls} on a={key[3]} b={key[4]} is not in {known_path}")
        verdicts = ", ".join(f"{k} {v}" for k, v in sorted(s["verdicts"].items()))
        print(f"{where:16} inputs {n:6}  {verdicts}  ({s['elapsed_ns'] / 1e9:.1f} s)")
    for key in sorted(known - seen):
        problems.append(f"{' '.join(key)}: listed in {known_path} but not found (fixed? drop the line)")
    for p in problems:
        print("FAIL", p)
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main(*sys.argv[1:3])
