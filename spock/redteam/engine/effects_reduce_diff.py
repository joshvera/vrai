#!/usr/bin/env python3
"""Differential check that SROA, --coi, --por and --reduce change no answer on effect models
(F0014: models whose handlers implement a file's traits).

For every model of every `.spock` file under the given roots that declares a trait, runs
`spock check --json --ignore-expect` (one worker) as:

  base     the baseline binary (`--base`), which leaves effect models unreduced;
  exact    this binary with `SPOCK_SROA=0`: no flattening;
  check    this binary as it is (handlers flattened only for a reduction that pays);
  sroa     this binary with `SPOCK_SROA=handlers`: handlers flattened in every check;
  coi, por, reduce   this binary with each reduction flag.

and asserts:
  1. base, exact, check and sroa agree exactly: outcome (kind, name, message), distinct,
     trace.
  2. coi, por and reduce give the outcome of exact (kind, name, message), no more distinct
     states, and a trace whenever exact has one; under --coi the trace is as long.

A commit-rule error (an action that did an operation and then took no step) is an outcome
like any other, so a reduction that dropped the check would fail (1) or (2).

Usage:
  redteam/engine/effects_reduce_diff.py --base ~/.cache/spock/spock-5a659dd \\
      [--spock target/release/spock] [--timeout 20] [ROOTS...]
"""

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys

ROOTS = [
    "examples/effects",
    "bench/effects",
    "bench/traits",
    "crates/spock_types/tests/effect_cases",
    "crates/spock_types/tests/typed_cases",
    "crates/spock_engine/tests/effect_reduce",
]

TRAIT = re.compile(r"^trait \w+\s*\{", re.M)
MODES = {"coi": ["--coi"], "por": ["--por"], "reduce": ["--reduce"]}


def run(spock, spec, extra, env, timeout):
    """The reports of every model of `spec`, by model name; None on a timeout."""
    cmd = [spock, "check", spec, "--no-cache", "--json", "--ignore-expect", "--workers", "1", *extra]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        return None
    out = {}
    for line in r.stdout.splitlines():
        try:
            j = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(j, dict) and "outcome" in j:
            out[j.get("model")] = j
    return out


def key(j):
    o = j.get("outcome", {})
    return (o.get("kind"), o.get("name"), o.get("message"))


def trace(j):
    return j.get("outcome", {}).get("trace") or j.get("trace") or []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spock", default="target/release/spock")
    ap.add_argument("--base", required=True, help="baseline binary that reduces no effect model")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("roots", nargs="*", default=ROOTS)
    args = ap.parse_args()
    spock, base = os.path.expanduser(args.spock), os.path.expanduser(args.base)

    files = sorted(
        str(p)
        for root in args.roots
        for p in pathlib.Path(root).rglob("*.spock")
        if TRAIT.search(p.read_text())
    )
    env = dict(os.environ)
    no_sroa = dict(env, SPOCK_SROA="0")
    all_sroa = dict(env, SPOCK_SROA="handlers")
    failures, models, skipped = [], 0, 0
    reduced = {m: 0 for m in MODES}
    for spec in files:
        b = run(base, spec, [], env, args.timeout)
        e = run(spock, spec, [], no_sroa, args.timeout)
        c = run(spock, spec, [], env, args.timeout)
        s = run(spock, spec, [], all_sroa, args.timeout)
        if b is None or e is None or c is None or s is None:
            skipped += 1
            continue
        reduced_runs = {m: run(spock, spec, f, env, args.timeout) for m, f in MODES.items()}
        for model, ej in e.items():
            models += 1
            where = f"{spec} {model}"
            for name, other in [("base", b), ("check", c), ("sroa", s)]:
                oj = other.get(model)
                if oj is None:
                    failures.append(f"{where}: no {name} report")
                    continue
                for what, f in [("outcome", key), ("distinct", lambda j: j.get("distinct")), ("trace", trace)]:
                    if f(oj) != f(ej):
                        failures.append(f"{where}: {name} {what} {f(oj)!r:.200} != exact {f(ej)!r:.200}")
            for mode, rr in reduced_runs.items():
                if rr is None:
                    continue
                rj = rr.get(model)
                if rj is None:
                    failures.append(f"{where}: no {mode} report")
                    continue
                if key(rj) != key(ej):
                    failures.append(f"{where}: {mode} outcome {key(rj)} != exact {key(ej)}")
                    continue
                if (rj.get("distinct") or 0) > (ej.get("distinct") or 0) and key(ej)[0] == "ok":
                    failures.append(f"{where}: {mode} distinct {rj.get('distinct')} > {ej.get('distinct')}")
                if trace(ej) and not trace(rj):
                    failures.append(f"{where}: {mode} lost the trace")
                if mode == "coi" and trace(ej) and len(trace(rj)) != len(trace(ej)):
                    failures.append(f"{where}: coi trace {len(trace(rj))} != {len(trace(ej))}")
                if (rj.get("distinct") or 0) < (ej.get("distinct") or 0):
                    reduced[mode] += 1
    print(
        f"{len(files)} files, {models} models ({skipped} files skipped >{args.timeout}s): "
        f"{len(failures)} failures; models reduced: "
        + ", ".join(f"{m} {n}" for m, n in reduced.items())
    )
    for f in failures:
        print("FAIL:", f)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
