#!/usr/bin/env python3
"""Phase 0 diff: the engine's random walks against the Lean evaluator (formal/SpockIR).

usage: walkdiff.py SPOCKIR_EXE IR_DIR WALK_DIR WORK_DIR [--timeout S] [--only SUBSTR]

For every model with both an IR file (tools/spock/ir_dump.rs) and a walk file
(tools/spock/walk_dump.rs), runs `spockir walks` and compares, state by state:
  init     the walk's first state is one of Lean's initial states;
  step     each next state of the walk is one of Lean's successors of the state before;
  error    Lean errs (undefined) exactly where the engine's walk ended in an error;
  moves    Lean's number of successors that change the state equals the engine's offered
           moves (reported, not gating: the engine's count is per action).
Lean `limit` and `unsupported` answers are inconclusive. Writes WORK_DIR/summary.json and
prints one line per model and the totals."""
import argparse, collections, json, os, subprocess, sys, time

def canon(v):
    """A value with sets and maps in a fixed order, so equal values compare equal even if the
    two sides order them differently."""
    if isinstance(v, dict):
        (k, x), = v.items()
        if k == "Set":
            return {k: sorted((canon(e) for e in x), key=lambda e: json.dumps(e, sort_keys=True))}
        if k == "Map":
            return {k: sorted(([canon(a), canon(b)] for a, b in x), key=lambda e: json.dumps(e[0], sort_keys=True))}
        return {k: canon(x)}
    if isinstance(v, list):
        return [canon(x) for x in v]
    return v

def key(v):
    return json.dumps(canon(v), sort_keys=True)

def diff_model(exe, ir, walk_file, work, timeout):
    name = os.path.basename(walk_file)[:-5]
    doc = json.load(open(walk_file))
    prog = json.load(open(ir))
    state_ty = prog["state"]
    out = os.path.join(work, name + ".lean.jsonl")
    t0 = time.time()
    try:
        r = subprocess.run([exe, "walks", ir, walk_file, out], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"model": name, "class": "timeout", "secs": timeout}
    secs = round(time.time() - t0, 2)
    if r.returncode != 0 and "unsupported value" in r.stderr:
        return {"model": name, "class": "inconclusive_load", "error": r.stderr.strip()[-200:], "secs": secs}
    if r.returncode != 0:
        return {"model": name, "class": "lean_crash", "stderr": r.stderr[-500:], "secs": secs}
    lines = [json.loads(l) for l in open(out)]
    c = collections.Counter()
    examples = []
    def note(kind, detail):
        c[kind] += 1
        if len(examples) < 5:
            examples.append({"kind": kind, **detail})
    if "load" in lines[0]:
        return {"model": name, "class": "inconclusive_load", "error": lines[0]["load"], "secs": secs}
    init = lines[0]["init"]
    answers = {(l["walk"], l["i"]): l["answer"] for l in lines[1:]}
    invariants = {(l["walk"], l["i"]): l.get("invariants", []) for l in lines[1:]}
    walks = doc["walks"]
    if not walks or all(w.get("refused") for w in walks):
        return {"model": name, "class": "refused", "refused": walks[0].get("refused") if walks else None, "secs": secs}
    init_keys = None if "error" in init else {key(s) for s in init["succs"]}
    for wi, w in enumerate(walks):
        states = w["states"]
        if not states:
            continue
        sv = [{"Struct": [state_ty, s["fields"]]} for s in states]
        if init_keys is None:
            note("inconclusive", {"walk": wi, "i": 0, "lean": init["error"]})
        elif key(sv[0]) in init_keys:
            c["init_agree"] += 1
        else:
            note("init_missing", {"walk": wi, "state": sv[0]})
        engine_error = isinstance(w.get("outcome"), dict) and "Error" in json.dumps(w["outcome"])
        for i, s in enumerate(sv):
            a = answers.get((wi, i))
            if a is None:
                note("no_answer", {"walk": wi, "i": i}); continue
            last = i == len(sv) - 1
            invs = invariants.get((wi, i), [])
            if any(isinstance(x, dict) and x.get("kind") == "undefined" for x in invs):
                c["invariant_error"] += 1
            elif any(isinstance(x, dict) for x in invs):
                c["inconclusive_invariant"] += 1
            elif last and w.get("stopped") == "violated":
                if False in invs:
                    c["violation_agree"] += 1
                else:
                    c["violation_not_invariant"] += 1  # a range type or step property: not compared yet
            elif False in invs:
                note("invariant_false_engine_continued", {"walk": wi, "i": i, "state": s})
            else:
                c["invariants_agree"] += 1
            if "error" in a:
                kind = a["error"]["kind"]
                if kind != "undefined":
                    c["inconclusive_" + kind] += 1
                elif last and engine_error:
                    c["error_agree"] += 1
                else:
                    note("lean_errs_engine_not", {"walk": wi, "i": i, "lean": a["error"], "state": s})
                continue
            succ = [key(x) for x in a["succs"]]
            sk = key(s)
            if last and engine_error:
                note("engine_errs_lean_not", {"walk": wi, "i": i, "outcome": w["outcome"], "state": s})
                continue
            if not last:
                if key(sv[i + 1]) in set(succ):
                    c["step_agree"] += 1
                else:
                    note("step_missing", {"walk": wi, "i": i, "state": s, "next": sv[i + 1], "lean_n": len(succ)})
            changing = [x for x in succ if x != sk]
            if i < len(w["offered"]):
                moves = sum(n for _, n in w["offered"][i])
                if moves == len(changing):
                    c["moves_agree"] += 1
                elif moves == len(set(changing)):
                    c["moves_agree_distinct"] += 1
                else:
                    note("moves_differ", {"walk": wi, "i": i, "engine": w["offered"][i],
                                          "lean": len(changing), "lean_distinct": len(set(changing))})
            elif last and w.get("stopped") == "no_moves" and changing:
                note("lean_moves_at_engine_deadend", {"walk": wi, "i": i, "lean_n": len(changing)})
    gating = [k for k in ("init_missing", "step_missing", "lean_errs_engine_not", "engine_errs_lean_not",
                          "no_answer", "moves_differ", "invariant_false_engine_continued",
                          "lean_moves_at_engine_deadend", "invariant_error") if c[k]]
    agreeing = c["step_agree"] + c["error_agree"] + c["init_agree"]
    cls = "disagree" if gating else ("agree" if agreeing else "inconclusive")
    return {"model": name, "class": cls, "counts": dict(c), "examples": examples, "secs": secs}

SWAPS = [("Add", "Sub"), ("Sub", "Add"), ("Lt", "Le"), ("Le", "Lt"), ("Gt", "Ge"), ("Ge", "Gt"),
         ("And", "Or"), ("Or", "And"), ("Eq", "Ne"), ("Ne", "Eq")]

def mutate(ir_path, out_path, k):
    """The k-th operator of the model's functions and actions swapped for a neighbour (a seeded
    bug on the Lean side), or None if the model has fewer than k+1 swappable operators."""
    prog = json.load(open(ir_path))
    seen = [0]
    done = [None]
    def walk(v):
        if isinstance(v, dict):
            if "Binary" in v and isinstance(v["Binary"], list) and done[0] is None:
                op = v["Binary"][0]
                for a, b in SWAPS:
                    if op == a:
                        if seen[0] == k:
                            v["Binary"][0] = b; done[0] = f"{a}->{b}"
                        seen[0] += 1
                        break
            for x in v.values(): walk(x)
        elif isinstance(v, list):
            for x in v: walk(x)
    walk(prog["actions"]); walk(prog["fns"])
    if done[0] is None:
        return None
    json.dump(prog, open(out_path, "w"))
    return done[0]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("ir_dir"); ap.add_argument("walk_dir"); ap.add_argument("work")
    ap.add_argument("--timeout", type=float, default=60); ap.add_argument("--only", default="")
    ap.add_argument("--mutants", type=int, default=0,
                    help="instead of the diff, seed this many operator swaps per model into the IR Lean reads, and count how many the walks catch")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    if a.mutants:
        return mutants(a)
    results = []
    for f in sorted(os.listdir(a.walk_dir)):
        if not f.endswith(".json") or a.only not in f:
            continue
        ir = os.path.join(a.ir_dir, f)
        if not os.path.exists(ir):
            continue
        r = diff_model(a.exe, ir, os.path.join(a.walk_dir, f), a.work, a.timeout)
        results.append(r)
        print(f"{r['class']:18s} {r.get('secs', 0):7.2f}s {r['model']} {json.dumps(r.get('counts', r.get('error', r.get('refused', ''))))[:300]}", flush=True)
    json.dump(results, open(os.path.join(a.work, "summary.json"), "w"), indent=1)
    tot = collections.Counter(r["class"] for r in results)
    print("TOTAL", dict(tot))
    for r in results:
        if r["class"] in ("disagree", "lean_crash"):
            print("DETAIL", r["model"], json.dumps(r.get("examples", r.get("stderr")))[:1500])

def mutants(a):
    """Teeth: a seeded Lean-side bug should make the diff disagree, unless the swap is
    equivalent or the walks never evaluate it."""
    tot = collections.Counter()
    for f in sorted(os.listdir(a.walk_dir)):
        if not f.endswith(".json") or a.only not in f:
            continue
        ir = os.path.join(a.ir_dir, f)
        if not os.path.exists(ir):
            continue
        base = diff_model(a.exe, ir, os.path.join(a.walk_dir, f), a.work, a.timeout)
        if base["class"] != "agree" or base.get("secs", 0) > 5:
            continue
        for k in range(a.mutants):
            mir = os.path.join(a.work, f"mut{k}-" + f)
            what = mutate(ir, mir, k)
            if what is None:
                break
            r = diff_model(a.exe, mir, os.path.join(a.walk_dir, f), a.work, a.timeout)
            caught = r["class"] in ("disagree", "lean_crash")
            tot["caught" if caught else "missed"] += 1
            print(f"{'CAUGHT' if caught else 'missed':7s} {f[:-5]} #{k} {what} {r['class']}", flush=True)
    print("MUTANTS", dict(tot))

if __name__ == "__main__":
    main()
