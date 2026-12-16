#!/usr/bin/env python3
"""F0020 spike: spock's IR (ir_dump.rs) lifted to Typed TLA and compared with the typed
translator's model, for every model the translator accepts.

usage: lowercheck.py PIPELINE GRAPHS_JSONL IR_DIR OUT_JSON [--subset [--only SUBSTR]]
                    [--expected FILE] [--proved FILE]

GRAPHS_JSONL is `surface_ast_dump`'s output for the corpus. Every model `pipeline trcensus`
accepts is lifted (`pipeline lowercheck`). Its class is `match`
(every part equal after normalisation), `differ`, or `lift_refused`. With --expected, the
classes must be those FILE lists (`model | class`, one per line; unlisted models must match),
and a listed model that now matches fails too, so the file stays current.

With --proved, the models the proved check accepts (`proved.checked`, `checkLowering_sound`:
the IR's verdict is the translator's) must be exactly those FILE lists, one per line.

Every listed model must appear in the accepted census and every accepted model needs IR.
For investigations, --subset checks only the models present with IR, optionally filtered
by --only SUBSTR.
"""
import argparse, collections, json, os, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import elabdiff

def read_list(path):
    """The non-comment lines of `path`, stripped."""
    with open(path) as f:
        return [l.split("#")[0].strip() for l in f if l.split("#")[0].strip()]

def main():
    ap = argparse.ArgumentParser()
    for a in ["pipeline", "graphs", "ir", "out"]:
        ap.add_argument(a)
    ap.add_argument("--subset", action="store_true", help="allow incomplete graphs and IR")
    ap.add_argument("--only", help="filter model names by substring (requires --subset)")
    ap.add_argument("--expected")
    ap.add_argument("--proved")
    a = ap.parse_args()
    if a.only is not None and not a.subset:
        ap.error("--only requires --subset")
    if a.subset:
        print("SUBSET: checking only selected models with graphs and IR")
    expected = {}
    if a.expected:
        expected = dict((x.strip() for x in l.split("|")) for l in read_list(a.expected))
    proved = set(read_list(a.proved)) if a.proved else set()
    required = expected.keys() | proved
    r = subprocess.run([a.pipeline, "trcensus", a.graphs], capture_output=True, text=True)
    if r.returncode != 0:
        if not a.subset:
            for name in sorted(required):
                print(f"UNEXPECTED {name}: not run, graph census failed")
        sys.exit("trcensus failed: " + r.stderr[-300:])
    lines = [json.loads(l) for l in r.stdout.splitlines() if l.startswith('{"') and '"spec"' in l]
    res, c, why = [], collections.Counter(), collections.Counter()
    missing_ir = set()
    for l in lines:
        if not l["ok"]:
            continue
        name = f"{elabdiff.stem(l['spec'])}__{l['model']}"
        if a.only and a.only not in name:
            continue
        ir = os.path.join(a.ir, name + ".json")
        if not os.path.isfile(ir):
            c["no_ir"] += 1
            missing_ir.add(name)
            continue
        t0 = time.time()
        try:
            r = subprocess.run([a.pipeline, "lowercheck", a.graphs, l["spec"], l["model"], ir],
                               capture_output=True, text=True, timeout=300)
            out = json.loads(r.stdout.splitlines()[-1])
        except Exception as e:
            out = {"crash": str(e)[:200]}
        out["model"], out["secs"] = name, round(time.time() - t0, 2)
        if "lift" in out:
            cls = "lift_refused"; why["lift: " + re.sub(r"\d+", "N", out["lift"])] += 1
        elif out.get("ok"):
            cls = "match"
        elif "diffs" in out:
            only_types = all(d["part"] == "types" for d in out["diffs"])
            cls = "match_but_types" if only_types else "differ"
            for d in out["diffs"]:
                why["part " + re.sub(r"\[\d+\]", "", d["part"])] += 1
        else:
            cls = "other"
        out["class"] = cls
        c[cls] += 1
        res.append(out)
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    report = {"summary": dict(c), "reasons": dict(why.most_common()), "models": res}
    if a.subset:
        report["subset"] = True
    with open(a.out, "w") as f:
        json.dump(report, f, indent=1)
    ran = {r["model"] for r in res}
    checked = {r["model"] for r in res if r.get("proved", {}).get("checked")}
    print(json.dumps(dict(c, proved=len(checked))))
    for k, v in why.most_common(30):
        print(f"  {v:4} {k}")
    failed = False
    if a.subset:
        proved &= ran
    else:
        missing_models = required - ran - missing_ir
        for name in sorted(missing_ir):
            print(f"UNEXPECTED {name}: missing IR")
        for name in sorted(missing_models):
            print(f"UNEXPECTED {name}: missing graph or model not accepted by trcensus")
        failed = bool(missing_ir or missing_models)
    if a.expected:
        bad = [(r["model"], r["class"], expected.get(r["model"], "match")) for r in res
               if r["class"] != expected.get(r["model"], "match")]
        for m, got, exp in bad:
            print(f"UNEXPECTED {m}: {got}, expected {exp}")
        failed |= bool(bad)
    if a.proved:
        for m in sorted((proved - checked) & ran):
            result = next(r for r in res if r["model"] == m)
            reason = result.get("proved", result)
            print(f"UNEXPECTED {m}: proved check did not pass: {json.dumps(reason)}")
        for m in sorted(checked - proved):
            print(f"UNEXPECTED {m}: proved check passes, add it to {a.proved}")
        failed |= proved != checked
    if failed:
        sys.exit(1)

if __name__ == "__main__":
    main()
