#!/usr/bin/env python3
"""The engine's symmetric evaluator against the Lean evaluator under a symmetry (`evalS`,
formal/SpockIR/SpockIR/SymEval.lean).

usage: symdiff.py SPOCKIR_EXE IR_DIR WALK_DIR WORK_DIR [--timeout S] [--only SUBSTR]
                  [--min-agree N] [--known MODEL,...] [--mutants N --min-caught N]

The walks come from tools/spock/sym_walk_dump.rs: random walks of every model that declares
a symmetry, run by the engine's code compiled for that symmetry (ci/sym_prepare.py lets the
engine walk such a model). For each, `spockir symwalks` answers at every walk state what the
Lean evaluator says under the symmetry, with the plain evaluator's errors beside it.

The claim checked is the engine's half of RFD0007's "The symmetric evaluator": wherever the
engine answers, the evaluator under the symmetry answers, and the same. The engine may be
stricter: an engine error at a walk's last state where Lean answers is counted (`stricter`),
not a disagreement. A walk that errs mid-step leaves no states (the walk API drops them), so
its model is `engine_errs`, not compared.
Gating, per state:
  sym_refuses   Lean refuses (`unsupported`) under the symmetry, the plain evaluator does
                not, and the engine answered there: it stepped on from the state, evaluated
                its invariants, or (an initial state) produced it. The engine's step there
                is still checked against the plain evaluator (`plain_step_*`, reported);
  init          the walk's first state is not one of Lean's initial states;
  step          the walk's next state is not one of Lean's successors;
  error         Lean errs (`undefined`) where the engine answered;
  invariant     an invariant Lean finds false where the engine went on, or none false where
                the engine stopped on a violation;
  plain         Lean under the symmetry answers otherwise than the plain evaluator where both
                answer (evalS refines evalF).
A refusal the plain evaluator makes too, and Lean `limit`, are inconclusive. Exits 1 on a
disagreement outside --known, a --known model that no longer disagrees, a Lean crash, or
fewer than --min-agree agreeing models.

--mutants N: instead, seed up to N operator swaps per model (walkdiff.py's) into the IR Lean
reads, and exit 1 unless at least --min-caught are caught."""
import argparse, collections, json, os, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walkdiff import is_err, lean_kind, mutate, raw  # noqa: E402

GATING = ["sym_refuses", "init", "step", "error", "invariant", "plain"]


class Tally:
    def __init__(self):
        self.c = collections.Counter()
        self.examples = []

    def bad(self, kind, detail):
        self.c[kind] += 1
        if len(self.examples) < 6:
            self.examples.append({"kind": kind, **detail})


def plain_error(p):
    """The plain evaluator's error, or None where it answers."""
    if p is None or "succs" in p:
        return None
    return p.get("error", p)


def refusal(lean, plain):
    """How a Lean answer that is an error counts: `sym` (a refusal the symmetry adds: the
    plain evaluator answers), `undefined` (Lean errs, the plain evaluator too or alone; a
    loop under the symmetry reports an element's error as `unsupported`), or
    `inconclusive` (a refusal or `limit` the plain evaluator has too)."""
    kind = lean_kind(lean)
    plain = plain_error(plain)
    if kind == "unsupported" and plain is None:
        return "sym"
    if kind == "undefined" or (kind == "unsupported" and plain.get("kind") == "undefined"):
        return "undefined"
    return "inconclusive"


def diff_model(exe, ir, walk_file, work, timeout):
    name = os.path.basename(walk_file)[:-5]
    doc = json.load(open(walk_file))
    out = os.path.join(work, name + ".sym.jsonl")
    t0 = time.time()
    try:
        r = subprocess.run([exe, "symwalks", ir, walk_file, out], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"model": name, "class": "timeout", "secs": timeout}
    secs = round(time.time() - t0, 2)
    if r.returncode != 0:
        return {"model": name, "class": "lean_crash", "stderr": r.stderr[-500:], "secs": secs}
    lines = [json.loads(l) for l in open(out)]
    if "load" in lines[0]:
        return {"model": name, "class": "inconclusive", "error": lines[0]["load"], "secs": secs}
    head = lines[0]
    walks = [w for w in doc["walks"] if w["states"]]
    if not walks:
        return no_walk(name, doc, head, secs)
    at = {(l["walk"], l["i"]): l for l in lines[1:]}
    t = Tally()
    if is_err(head["init"]):
        how = refusal(head["init"], head["plainInit"])
        if how == "inconclusive":
            t.c["init_inconclusive"] += 1
        else:
            t.bad("sym_refuses" if how == "sym" else "error", {"where": "init", "lean": head["init"]})
    elif not head["plainSame"]:
        t.bad("plain", {"where": "init"})
    for wi, w in enumerate(doc["walks"]):
        diff_walk(t, wi, w, at, not is_err(head["init"]))
    gating = [k for k in GATING if t.c[k]]
    cls = "disagree" if gating else ("agree" if t.c["step_agree"] + t.c["stricter"] else "inconclusive")
    return {"model": name, "class": cls, "counts": dict(t.c), "examples": t.examples, "secs": secs}


def no_walk(name, doc, head, secs):
    """A model with no walk states: the engine refused it (`engine_refuses`: at compile time,
    or no walk), or a walk ended in an evaluation error (`engine_errs`). The engine's walk API
    keeps no trace of a walk that errs, so where it erred is not known, and nothing is
    compared: an engine error is the direction the claim allows. Lean's error on the
    initial states, if any, is reported beside it."""
    outcome = doc["walks"][0]["outcome"] if doc["walks"] else doc["run_outcome"]
    why = json.dumps(outcome)[:200]
    runs = ("evaluating", "running", "computing")
    cls = "engine_errs" if "Error" in why and any(w in why for w in runs) else "engine_refuses"
    lean = head["init"] if is_err(head["init"]) else head["initFalse"]
    return {"model": name, "class": cls, "why": why, "lean_init": lean, "secs": secs}


def diff_walk(t, wi, w, at, init_known):
    states = w["states"]
    engine_err = "Error" in json.dumps(w["outcome"])
    for i, s in enumerate(states):
        l = at.get((wi, i))
        if l is None:
            t.bad("error", {"walk": wi, "i": i, "lean": "no answer"})
            continue
        last = i == len(states) - 1
        # The engine answered here unless its walk ended here on an error.
        answered = not (last and engine_err)
        where = {"walk": wi, "i": i, "state": s["fields"]}
        if i == 0 and init_known:
            if l["init"]:
                t.c["init_agree"] += 1
            else:
                t.bad("init", where)
        if not l["plainSame"]:
            t.bad("plain", where)
        diff_invariants(t, l, answered, last and w["stopped"] == "violated", where)
        a = l["answer"]
        if last and not engine_err and w["stopped"] != "no_moves":
            continue  # the engine took no successors here: the walk's length or a violation
        if is_err(a):
            how = refusal(a, l["plain"])
            if how == "inconclusive":
                t.c["inconclusive_" + lean_kind(a)] += 1
            elif answered:
                t.bad("sym_refuses" if how == "sym" else "error", {**where, "lean": a["error"]})
                if how == "sym" and not last:
                    # The engine's step against the plain evaluator's successors.
                    ok = raw(states[i + 1]["fields"]) in {raw(x["Struct"][1]) for x in l["plain"]["succs"]}
                    t.c["plain_step_agree" if ok else "plain_step_missing"] += 1
            else:
                t.c["error_agree"] += 1
            continue
        if not answered:
            t.c["stricter"] += 1
            if len(t.examples) < 6:
                t.examples.append({"kind": "stricter", "walk": wi, "i": i, "engine": w["outcome"]})
            continue
        if not last:
            if raw(states[i + 1]["fields"]) in {raw(x["Struct"][1]) for x in a["succs"]}:
                t.c["step_agree"] += 1
            else:
                t.bad("step", {**where, "next": states[i + 1]["fields"], "lean_n": len(a["succs"])})


def diff_invariants(t, l, answered, violated, where):
    invs, plain = l["invariants"], l["plainInvariants"]
    errs = [(x, p) for x, p in zip(invs, plain) if isinstance(x, dict)]
    for x, p in errs:
        how = refusal({"error": x}, p)
        if how == "inconclusive":
            t.c["invariant_inconclusive"] += 1
        elif answered:
            t.bad("sym_refuses" if how == "sym" else "error", {**where, "lean": x})
    if errs:
        return
    if violated:
        if False in invs:
            t.c["violation_agree"] += 1
        else:
            t.c["violation_not_invariant"] += 1  # a type or step property: not compared
    elif False in invs:
        t.bad("invariant", {**where, "lean": invs})
    else:
        t.c["invariants_agree"] += 1


def pairs(a):
    for f in sorted(os.listdir(a.walk_dir)):
        ir = os.path.join(a.ir_dir, f)
        if f.endswith(".json") and a.only in f and os.path.exists(ir):
            yield f, ir, os.path.join(a.walk_dir, f)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("ir_dir"); ap.add_argument("walk_dir"); ap.add_argument("work")
    ap.add_argument("--timeout", type=float, default=120); ap.add_argument("--only", default="")
    ap.add_argument("--min-agree", type=int, default=1)
    ap.add_argument("--known", default="", help="comma-separated models known to disagree: "
                    "they must still disagree (so the list shrinks when one is fixed), and do not fail the run")
    ap.add_argument("--mutants", type=int, default=0); ap.add_argument("--min-caught", type=int, default=1)
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    if a.mutants:
        return mutants(a)
    results = []
    for f, ir, wf in pairs(a):
        r = diff_model(a.exe, ir, wf, a.work, a.timeout)
        results.append(r)
        print(f"{r['class']:15s} {r.get('secs', 0):7.2f}s {r['model']} "
              f"{json.dumps(r.get('counts', r.get('why', r.get('error', ''))))[:300]}", flush=True)
    json.dump(results, open(os.path.join(a.work, "summary.json"), "w"), indent=1)
    tot = collections.Counter(r["class"] for r in results)
    print("TOTAL", dict(tot))
    for r in results:
        if r["class"] in ("disagree", "lean_crash") or r.get("counts", {}).get("stricter"):
            print("DETAIL", r["model"], json.dumps(r.get("examples", r.get("stderr")))[:1500])
    known = set(filter(None, a.known.split(",")))
    failed = tot["lean_crash"]
    for r in results:
        if r["class"] == "disagree" and r["model"] not in known:
            failed += 1
        elif r["model"] in known and r["class"] != "disagree":
            print(f"KNOWN {r['model']} no longer disagrees ({r['class']}): take it off --known")
            failed += 1
    if known - {r["model"] for r in results}:
        print(f"KNOWN not run: {sorted(known - {r['model'] for r in results})}")
        failed += 1
    if tot["agree"] < a.min_agree:
        print(f"FLOOR {tot['agree']} models agree, fewer than {a.min_agree}")
        failed += 1
    sys.exit(1 if failed else 0)


def mutants(a):
    """Teeth: a seeded Lean-side bug should make the diff disagree, unless the swap is
    equivalent or the walks never evaluate it."""
    tot = collections.Counter()
    for f, ir, wf in pairs(a):
        base = diff_model(a.exe, ir, wf, a.work, a.timeout)
        if base["class"] != "agree":
            continue
        for k in range(a.mutants):
            mir = os.path.join(a.work, f"mut{k}-" + f)
            what = mutate(ir, mir, k)
            if what is None:
                break
            r = diff_model(a.exe, mir, wf, a.work, a.timeout)
            caught = r["class"] in ("disagree", "lean_crash")
            tot["caught" if caught else "missed"] += 1
            print(f"{'CAUGHT' if caught else 'missed':7s} {f[:-5]} #{k} {what} {r['class']}", flush=True)
    print("MUTANTS", dict(tot))
    sys.exit(0 if tot["caught"] >= a.min_caught else 1)


if __name__ == "__main__":
    main()
