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
the orbits of a model that is closed under its group. --expect FILE lists `spec:model verdict`
pairs using the IR entry path relative to ROOT (`bad`: a wrong verdict, `unsound`: an answer
with no warning on a model that is not symmetric,
`choose_tie`: the specific symmetry refusal, `capped`: plain search exceeded
the cap, `good`) the run must reproduce, for every listed model and no other; exits 1
otherwise. The expect file is the floor: a listed model that is not run fails, and the file
must list at least one compared verdict. Without --expect, any row that is not `good` exits
1. Either way a run that compares no verdict exits 1; refusals and skips do not count. --vm runs `spock check` a
second time on the VM (`SPOCK_VM=1`) and exits 1 unless its count, verdict and warning are the
machine code's, exactly."""
import argparse, json, os, subprocess, sys

ap = argparse.ArgumentParser()
ap.add_argument("spock"); ap.add_argument("spockir"); ap.add_argument("ir"); ap.add_argument("specs")
ap.add_argument("--timeout", type=int, default=600)
ap.add_argument("--expect")
ap.add_argument("--vm", action="store_true", help="also run the engine on the VM; it must answer the same")
ap.add_argument("--cap", type=int, default=100000,
                help="skip a model whose plain search passes this many states")
a = ap.parse_args()

def engine(spec, model, vm=False):
    env = {k: v for k, v in os.environ.items() if k != "SPOCK_VM"}
    if vm:
        env["SPOCK_VM"] = "1"
    backend = "VM" if vm else "machine"
    # Ask for raw outcomes even when the spec declares an expectation. See
    # spock/crates/spock/tests/check.rs for the symmetry refusal and exit codes.
    try:
        p = subprocess.run([a.spock, "check", "--no-cache", "--json", "--ignore-expect",
                            spec, "--model", model, "--workers", "1"],
                           capture_output=True, text=True, timeout=a.timeout, env=env)
        report = json.loads(p.stdout)
        outcome = report["outcome"]
        result = p.returncode, outcome["kind"]
        n = report["distinct"]
        if report["model"] != model or type(n) is not int or n < 0:
            raise ValueError("wrong model or invalid distinct count")
        warn = any(w["code"] == "symmetry-choose" for w in report["warnings"])
        if result == (0, "ok"):
            return n, "ok", warn
        if result == (12, "invariant"):
            return n, "violated", warn
        if result == (150, "error") and "this `choose` has several matches" in outcome["message"]:
            return n, "choose_tie", warn
        raise ValueError(f"unexpected exit {p.returncode}, outcome {outcome}")
    except (subprocess.TimeoutExpired, ValueError, KeyError, TypeError) as exc:
        sys.exit(f"symreach: {model} {backend}: {exc}")

sources = {}  # spec:model -> IR filename, including skips and refusals
results = {}
agreed = 0
backends = {}  # spec:model -> (machine code, VM) answers, where they differ
for f in sorted(os.listdir(a.ir)):
    if not f.endswith(".json"):
        continue
    ir = json.load(open(os.path.join(a.ir, f)))
    if not ir.get("model", {}).get("symmetry"):
        continue
    model = f[:-5].rsplit("__", 1)[1]
    entry = os.path.normpath(ir["files"][0])
    key = f"{entry}:{model}"
    if key in sources:
        sys.exit(f"symreach: duplicate comparison {key} in {sources[key]} and {f}")
    sources[key] = f
    spec = os.path.join(a.specs, entry)
    try:
        p = subprocess.run([a.spockir, "symreach", os.path.join(a.ir, f), str(a.cap)], capture_output=True,
                           text=True, timeout=a.timeout)
        p.check_returncode()
        d = json.loads(p.stdout)
    except (subprocess.SubprocessError, ValueError) as e:
        sys.exit(f"symreach: {key}: Lean gave no answer ({e})")
    if d.get("plain", {}).get("capped"):
        # A deliberate skip, listed in the expect file like any other outcome.
        print(f"{key}: skipped, more than {a.cap} plain states"); results[key] = "capped"; continue
    if "load" in d:
        sys.exit(f"symreach: {key}: Lean load error {d['load']}")
    n, v, warn = engine(spec, model)
    if a.vm:
        on_vm = engine(spec, model, vm=True)
        if on_vm != (n, v, warn):
            backends[key] = {"machine": (n, v, warn), "vm": on_vm}
            print(f"{key}: BACKENDS DIFFER machine={(n, v, warn)} vm={on_vm}")
        else:
            agreed += 1
    if v == "choose_tie":
        print(f"{key:24} refused a choose tie under symmetry")
        results[key] = v
        continue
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
    results[key] = verdict
    print(f"{key:24} G={d['group']:<4} plain={d['plain']['states']:<6} {plain_v:9} orbits={d['orbits']:<5} "
          f"open={d['closure']['open']:<4} evalS={evals:8} lean_reduction={d['reduced_plain_steps']['states']:<5} "
          f"engine={n} {v}{' (warns)' if warn else ''} -> {verdict}"
          + (f" [missed {d['reduced_plain_steps']['plain_states_missed']} reachable states]" if not closed else ""))
problems = []
VERDICTS = ("good", "bad", "unsound")
compared = sum(1 for v in results.values() if v in VERDICTS)
if compared == 0:
    problems.append("no model compared: a run that compares nothing does not pass")
if a.vm:
    print(f"VM: {agreed} models answered the same on both backends, {len(backends)} differ")
    if backends:
        problems.append(f"the backends differ: {backends}")
if a.expect:
    want = {}
    with open(a.expect) as expectations:
        for line in expectations:
            if not line.strip() or line.startswith("#"):
                continue
            key, verdict = line.split()
            if key in want:
                sys.exit(f"symreach: duplicate expectation {key} in {a.expect}")
            want[key] = verdict
    # The expect file is the floor: every model it lists must be run and give its outcome,
    # so a model that stops loading or is skipped fails here, and the file must list at
    # least one compared verdict.
    if not any(v in VERDICTS for v in want.values()):
        problems.append(f"{a.expect} lists no compared verdict")
    diff = {m: (want.get(m), results.get(m)) for m in set(want) | set(results) if results.get(m) != want.get(m)}
    if diff:
        problems.append(f"expectation differs (expected, got): {diff}")
else:
    others = {m: v for m, v in results.items() if v != "good"}
    if others:
        problems.append(f"not good: {others}")
if problems:
    sys.exit("symreach: " + "; ".join(problems))
