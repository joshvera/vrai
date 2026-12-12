#!/usr/bin/env python3
"""Symmetry with effects: the engine's answer under a symmetry against Lean's exhaustive
oracle (`spockir symreach`, formal/SpockIR/SpockIR/SymReach.lean).

usage: symreach.py SPOCK_BIN SPOCKIR_EXE IR_DIR ROOT [--timeout S] [--cap N] [--expect FILE]

For each IR file `<..>__<model>.json` in IR_DIR (tools/spock/ir_dump.rs, run in ROOT) whose model
declares a symmetry, runs `spock check --no-cache` on its spec (the IR's first file, under
ROOT) and Lean's `symreach`, and prints one row: Lean's plain states, orbits, states whose renamings are not
all reachable (`open`), evalS's answer, Lean's reduction with plain steps, and the engine's
distinct states and verdict. A row is BAD when the engine answers `ok` or a violation and
that answer differs from the plain search's verdict, or when the engine's count differs from
the orbits of a model that is closed under its group. --expect FILE lists `model verdict`
pairs (`bad`: a wrong verdict, `unsound`: an answer with no warning on a model that is not
symmetric, `error`: the engine gave no verdict, `lean_error`: Lean timed out or could not load
the IR, `good`) the run must reproduce, for every model it compares and no other; exits 1
otherwise. Without --expect, any row that is not `good` exits 1. --min-models N exits 1 when
fewer models are compared, so a run that finds nothing does not pass. --vm runs `spock check` a
second time on the VM (`SPOCK_VM=1`) and exits 1 unless its count, verdict and warning are the
machine code's, exactly."""
import argparse, json, os, re, subprocess, sys

ap = argparse.ArgumentParser()
ap.add_argument("spock"); ap.add_argument("spockir"); ap.add_argument("ir"); ap.add_argument("specs")
ap.add_argument("--timeout", type=int, default=600)
ap.add_argument("--expect")
ap.add_argument("--min-models", type=int, default=1)
ap.add_argument("--vm", action="store_true", help="also run the engine on the VM; it must answer the same")
ap.add_argument("--cap", type=int, default=100000,
                help="skip a model whose plain search passes this many states")
a = ap.parse_args()

def engine(spec, model, vm=False):
    env = {k: v for k, v in os.environ.items() if k != "SPOCK_VM"}
    if vm:
        env["SPOCK_VM"] = "1"
    p = subprocess.run([a.spock, "check", "--no-cache", spec, "--model", model],
                       capture_output=True, text=True, timeout=a.timeout, env=env)
    out = p.stdout + p.stderr
    m = re.search(rf"^{re.escape(model)}: (ok, )?([\d,]+) distinct", out, re.M)
    n = int(m.group(2).replace(",", "")) if m else None
    if "is violated" in out:
        v = "violated"
    elif m and m.group(1):
        v = "ok"
    else:
        v = "error"
    warn = "may be unsound" in out
    return n, v, warn

bad = {}
backends = {}  # model -> (machine code, VM) answers, where they differ
for f in sorted(os.listdir(a.ir)):
    if not f.endswith(".json"):
        continue
    ir = json.load(open(os.path.join(a.ir, f)))
    if not ir.get("model", {}).get("symmetry"):
        continue
    model = f[:-5].rsplit("__", 1)[1]
    spec = os.path.join(a.specs, ir["files"][0])
    try:
        p = subprocess.run([a.spockir, "symreach", os.path.join(a.ir, f), str(a.cap)], capture_output=True,
                           text=True, timeout=a.timeout)
        d = json.loads(p.stdout)
    except (subprocess.TimeoutExpired, ValueError) as e:
        print(f"{model}: Lean gave no answer ({type(e).__name__}) -> lean_error"); bad[model] = "lean_error"; continue
    if d.get("plain", {}).get("capped"):
        # A deliberate skip, listed in the expect file like any other outcome.
        print(f"{model}: skipped, more than {a.cap} plain states"); bad[model] = "capped"; continue
    if "load" in d:
        print(f"{model}: Lean load error {d['load']} -> lean_error"); bad[model] = "lean_error"; continue
    try:
        n, v, warn = engine(spec, model)
        if a.vm:
            on_vm = engine(spec, model, vm=True)
            if on_vm != (n, v, warn):
                backends[model] = {"machine": (n, v, warn), "vm": on_vm}
                print(f"{model}: BACKENDS DIFFER machine={(n, v, warn)} vm={on_vm}")
    except subprocess.TimeoutExpired:
        n, v, warn = None, "error", False
    if v == "error":
        # No verdict from the engine is not agreement: before, it fell through to `good`.
        print(f"{model:24} engine gave no verdict -> error"); bad[model] = "error"; continue
    plain_v = "violated" if d["plain"]["invariant"] else "ok"
    closed = d["closure"]["open"] == 0
    r = d["reduced"]
    evals = "refuses" if r["error"] else ("violated" if r["invariant"] else "ok")
    wrong_verdict = v in ("ok", "violated") and v != plain_v
    wrong_count = v == "ok" and closed and n != d["orbits"]
    # An answer on a model whose reachable states are not closed under its group, with no
    # warning: the count is not the orbits, and the verdict is right only by luck.
    silent = v in ("ok", "violated") and not closed and not warn
    verdict = "bad" if wrong_verdict else ("unsound" if (wrong_count or silent) else "good")
    bad[model] = verdict
    print(f"{model:24} G={d['group']:<4} plain={d['plain']['states']:<6} {plain_v:9} orbits={d['orbits']:<5} "
          f"open={d['closure']['open']:<4} evalS={evals:8} lean_reduction={d['reduced_plain_steps']['states']:<5} "
          f"engine={n} {v}{' (warns)' if warn else ''} -> {verdict}"
          + (f" [missed {d['reduced_plain_steps']['plain_states_missed']} reachable states]" if not closed else ""))
problems = []
compared = sum(1 for v in bad.values() if v not in ("capped", "lean_error"))
if compared < a.min_models:
    problems.append(f"{compared} models compared, fewer than --min-models {a.min_models}")
if a.vm:
    print(f"VM: {len(bad) - len(backends)} models answered the same on both backends, {len(backends)} differ")
    if backends:
        problems.append(f"the backends differ: {backends}")
if a.expect:
    want = dict(l.split() for l in open(a.expect) if l.strip() and not l.startswith("#"))
    diff = {m: (want.get(m), bad.get(m)) for m in set(want) | set(bad) if bad.get(m) != want.get(m)}
    if diff:
        problems.append(f"expectation differs (expected, got): {diff}")
else:
    others = {m: v for m, v in bad.items() if v != "good"}
    if others:
        problems.append(f"not good: {others}")
if problems:
    sys.exit("symreach: " + "; ".join(problems))
