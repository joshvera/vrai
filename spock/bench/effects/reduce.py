#!/usr/bin/env python3
"""Do SROA, COI and POR pay on effect models (F0014)?

For each effect benchmark (RQ1's, `rq1.py`, and Leo's trait benches, `bench/traits`), checks
the model with a baseline binary and a candidate, in each mode: a plain check (where SROA
flattens a handler by default) and `--coi`, `--por`, `--reduce`. The two binaries take turns
run by run, after one unmeasured warmup; times are the report's `seconds` (the search), medians
of `--repeats`. Verdicts must match the baseline's plain check, or the script fails.

Usage: reduce.py --base ~/.cache/spock/spock-5a659dd --spock target/release/spock
                 [--repeats 5] [--workers 1] [--out FILE.md]
"""

import argparse
import json
import os
import statistics
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent

CASES = [
    ("bench/effects/token_ring.spock", "bag_big"),
    ("bench/effects/token_ring.spock", "fifo_big"),
    ("bench/effects/token_ring.spock", "lossy_big"),
    ("bench/effects/two_phase.spock", "eight_rms"),
    ("bench/effects/chang_roberts.spock", "seven"),
    ("bench/effects/echo.spock", "three_nodes"),
    ("bench/effects/huang.spock", "five"),
    ("bench/effects/lamport_mutex.spock", "three_procs"),
    ("bench/effects/voucher_transaction.spock", "issue"),
    ("bench/traits/token_ring_traits.spock", "ring_shitty"),
    ("bench/traits/token_ring_traits.spock", "ring_audited"),
    ("bench/traits/task_app_db_net.spock", "app_flaky_4"),
    ("bench/traits/task_app_db_net.spock", "app_flaky_5"),
    ("bench/traits/two_phase_traits.spock", "four_rms_audited"),
    ("bench/traits/kv_rpc_traits.spock", "kv_3"),
    ("bench/traits/kv_rpc_traits.spock", "kv_4"),
]
MODES = {"check": [], "coi": ["--coi"], "por": ["--por"], "reduce": ["--reduce"]}


def run(spock, spec, model, flags, workers):
    cmd = [spock, "check", spec, "--model", model, "--no-cache", "--json", "--ignore-expect",
           "--workers", str(workers), *flags]
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
    rows = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
    if not rows:
        sys.exit(f"no report: {' '.join(cmd)}\n{p.stderr}")
    r = rows[-1]
    o = r["outcome"]
    return (o.get("kind"), o.get("name"), o.get("message")), r.get("distinct"), r.get("seconds")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", required=True)
    ap.add_argument("--spock", default="target/release/spock")
    ap.add_argument("--repeats", type=int, default=5)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--out")
    args = ap.parse_args()
    bins = {"base": os.path.abspath(os.path.expanduser(args.base)),
            "new": os.path.abspath(os.path.expanduser(args.spock))}
    lines = [
        "| model | mode | base states | new states | base s | new s | new/base |",
        "|---|---|---:|---:|---:|---:|---:|",
    ]
    failed = False
    for spec, model in CASES:
        want = None
        for mode, flags in MODES.items():
            times = {b: [] for b in bins}
            states = {}
            for b, path in bins.items():
                run(path, spec, model, flags, args.workers)  # warmup
            for _ in range(args.repeats):
                for b, path in bins.items():
                    verdict, distinct, secs = run(path, spec, model, flags, args.workers)
                    want = want or verdict
                    if verdict != want:
                        print(f"FAIL {spec} {model} {mode} {b}: {verdict} != {want}")
                        failed = True
                    states[b] = distinct
                    times[b].append(secs)
            med = {b: statistics.median(t) for b, t in times.items()}
            ratio = med["new"] / med["base"] if med["base"] else float("nan")
            name = f"{Path(spec).stem}/{model}"
            lines.append(
                f"| {name} | {mode} | {states['base']} | {states['new']} | "
                f"{med['base']:.3f} | {med['new']:.3f} | {ratio:.2f} |"
            )
            print(lines[-1], flush=True)
    if args.out:
        Path(args.out).write_text("\n".join(lines) + "\n")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
