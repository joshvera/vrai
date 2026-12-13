#!/usr/bin/env python3
"""Differential check that SROA, --coi, --por and --reduce change no answer on effect models
(F0014: models whose handlers implement a file's traits).

For every model of every `.spock` file under the given roots that declares an effect or trait, runs
`spock check --json --ignore-expect` (one worker) as:

  base     the baseline binary (`--base`), on its matching source tree;
  exact    this binary with `SPOCK_SROA=0`: no flattening;
  check    this binary as it is (handlers flattened only for a reduction that pays);
  sroa     this binary with `SPOCK_SROA=handlers`: handlers flattened in every check;
  coi, por, reduce   this binary with each reduction flag.

and asserts:
  1. base, exact, check and sroa agree exactly: outcome (kind, name, message, cause), distinct,
     trace.
  2. coi, por and reduce give the outcome of exact (kind, name, message, cause), no more distinct
     states, and a trace whenever exact has one; under --coi the trace is as long.

A commit-rule error (an action that did an operation and then took no step) is an outcome
like any other, so a reduction that dropped the check would fail (1) or (2).

Usage:
  redteam/engine/effects_reduce_diff.py --base /path/to/base/spock --base-root /base/spock \\
      [--spock target/release/spock] [--timeout 20] [ROOTS...]
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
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

EXPECTED = dict(zip(ROOTS, [4, 10, 5, 39, 97, 1], strict=True))
DECL = re.compile(r"^[ \t]*(?:trait|effect)\s+\w+\s*(?:<[^>]+>)?\s*\{", re.M)


def discover(root):
    files = {str(p.relative_to(root)) for p in pathlib.Path(root).rglob("*.spock")
             if DECL.search(p.read_text())}
    if not files:
        raise SystemExit(f"{root}: no interface files")
    return files


MODES = {"coi": ["--coi"], "por": ["--por"], "reduce": ["--reduce"]}


# These four front-end fixtures increment an unconstrained Int forever. Compare
# the same finite prefix (and the budget disposition) in every engine mode.
UNBOUNDED = {f"crates/spock_types/tests/typed_cases/ok_{name}.spock"
             for name in ("bind_then_op", "block", "full_literal", "full_literal_noop")}


def run(spock, spec, extra, env, timeout, cwd=None):
    """Return one report per model. A parse refusal has the single null model."""
    cmd = [spock, "check", spec, "--no-cache", "--json", "--ignore-expect", "--workers", "1", *extra]
    if spec in UNBOUNDED:
        cmd.extend(["--max-distinct", "10000"])
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env, cwd=cwd)
    except subprocess.TimeoutExpired as error:
        raise SystemExit(f"{spec}: timeout running {cmd}") from error
    out = {}
    for line in r.stdout.splitlines():
        j = json.loads(line)
        model = j["model"]
        kind = j["outcome"]["kind"]
        if (j["spec"] != spec or model in out or not isinstance(kind, str) or not kind
                or not (isinstance(model, str) and model or model is None and kind == "error")
                or (kind != "proved" and type(j.get("distinct")) is not int)):
            raise SystemExit(f"{spec}: duplicate or malformed report {j}")
        if (j["outcome"].get("cause") == "budget") != (spec in UNBOUNDED):
            raise SystemExit(f"{spec}: unexpected budget disposition {j['outcome']}")
        out[model] = j
    if not out or r.returncode < 0 or (None in out and len(out) != 1):
        raise SystemExit(f"{spec}: invalid reports, exit {r.returncode}: {r.stderr[:300]}")
    return r.returncode, out


def key(j):
    o = j.get("outcome", {})
    return (o.get("kind"), o.get("name"), o.get("message"), o.get("cause"))


def trace(j):
    return j.get("outcome", {}).get("trace") or j.get("trace") or []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spock", default="target/release/spock")
    ap.add_argument("--base", required=True, help="baseline binary matching --base-root")
    ap.add_argument("--base-root", type=pathlib.Path,
                    help="baseline spock checkout using the original declaration syntax")
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("roots", nargs="*", default=ROOTS)
    args = ap.parse_args()
    spock, base = os.path.expanduser(args.spock), os.path.expanduser(args.base)

    base = str(pathlib.Path(base).resolve())
    files = set()
    for root in args.roots:
        names = discover(root)
        expected = EXPECTED.get(str(pathlib.Path(root)))
        if expected is not None and len(names) != expected:
            raise SystemExit(f"{root}: expected {expected} files, found {len(names)}")
        if args.base_root:
            if pathlib.Path(root).is_absolute() or ".." in pathlib.Path(root).parts:
                raise SystemExit("--base-root requires workspace-relative roots")
            old = discover(args.base_root / root)
            if old != names:
                raise SystemExit(f"{root}: inventory mismatch {sorted(old ^ names)}")
            for name in names:
                path = pathlib.Path(root) / name
                before = (args.base_root / path).read_text()
                after = path.read_text()
                if before != after and before != re.sub(r"(?m)^([ \t]*)effect\b", r"\1trait", after):
                    raise SystemExit(f"{path}: baseline input differs beyond effect spelling")
        print(f"{root}: {len(names)} files", flush=True)
        files.update(str(pathlib.Path(root) / name) for name in names)
    env = dict(os.environ)
    env.pop("SPOCK_SROA", None)
    no_sroa = dict(env, SPOCK_SROA="0")
    all_sroa = dict(env, SPOCK_SROA="handlers")
    failures, models, checked = [], 0, 0
    reduced = {m: 0 for m in MODES}
    dispositions = Counter()
    for spec in sorted(files):
        with ThreadPoolExecutor(max_workers=3) as pool:
            baseline_run = pool.submit(run, base, spec, [], env, args.timeout, args.base_root)
            modes = {"exact": ([], no_sroa), "check": ([], env), "sroa": ([], all_sroa),
                     **{m: (flags, env) for m, flags in MODES.items()}}
            jobs = {m: pool.submit(run, spock, spec, flags, config, args.timeout)
                    for m, (flags, config) in modes.items()}
            baseline, b = baseline_run.result()
            runs = {m: job.result() for m, job in jobs.items()}
        for name, (status, reports) in runs.items():
            if reports.keys() != b.keys():
                raise SystemExit(f"{spec}: {name} model mismatch, missing={b.keys() - reports.keys()} "
                                 f"extra={reports.keys() - b.keys()}")
            if status != baseline:
                failures.append(f"{spec}: {name} exit {status} != base {baseline}")
        e, c, s = (runs[m][1] for m in ("exact", "check", "sroa"))
        for model, ej in e.items():
            models += 1
            dispositions["budget" if spec in UNBOUNDED else key(ej)[0]] += 1
            checked += model is not None and key(ej)[0] != "error"
            where = f"{spec} {model}"
            for name, other in [("base", b), ("check", c), ("sroa", s)]:
                oj = other[model]
                for what, f in [("outcome", key), ("distinct", lambda j: j.get("distinct")), ("trace", trace)]:
                    if f(oj) != f(ej):
                        failures.append(f"{where}: {name} {what} {f(oj)!r:.200} != exact {f(ej)!r:.200}")
            for mode in MODES:
                rj = runs[mode][1][model]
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
    if args.roots == ROOTS and dispositions != {
        "ok": 91, "invariant": 6, "error": 106, "proved": 2, "deadlock": 4, "budget": 4,
    }:
        failures.append(f"default corpus disposition inventory changed: {dispositions}")
    print("dispositions", dict(dispositions))
    print(
        f"{len(files)} files, {models} reports, {checked} non-error models: "
        f"{len(failures)} failures; models reduced: "
        + ", ".join(f"{m} {n}" for m, n in reduced.items())
    )
    for f in failures:
        print("FAIL:", f)
    sys.exit(1 if failures or not checked else 0)


if __name__ == "__main__":
    main()
