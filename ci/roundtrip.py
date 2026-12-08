#!/usr/bin/env python3
"""Round trip of spock_ir JSON through the Lean mirror (formal/SpockIR).

usage: roundtrip.py SPOCKIR_EXE IR_DIR WORK_DIR

For each IR file (from tools/spock/ir_dump.rs), strips spans and `files`, runs
`spockir encode`, and compares the Lean re-encoding with the stripped input as JSON values.
Exit 1 if any file fails to decode or differs."""
import json, os, subprocess, sys

def strip(v):
    if isinstance(v, dict):
        return {k: strip(x) for k, x in v.items() if k != "span"}
    if isinstance(v, list):
        return [strip(x) for x in v]
    return v

def first_diff(a, b, path="$"):
    if type(a) != type(b):
        return f"{path}: {json.dumps(a)[:200]} vs {json.dumps(b)[:200]}"
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                return f"{path}.{k}: only in {'input' if k in a else 'lean'}"
            d = first_diff(a[k], b[k], f"{path}.{k}")
            if d: return d
    elif isinstance(a, list):
        if len(a) != len(b):
            return f"{path}: length {len(a)} vs {len(b)}"
        for i, (x, y) in enumerate(zip(a, b)):
            d = first_diff(x, y, f"{path}[{i}]")
            if d: return d
    elif a != b:
        return f"{path}: {a!r} vs {b!r}"
    return None

def main():
    exe, ir_dir, work = sys.argv[1:4]
    os.makedirs(work, exist_ok=True)
    files = sorted(f for f in os.listdir(ir_dir) if f.endswith(".json"))
    ok, bad = 0, []
    for f in files:
        src = strip(json.load(open(os.path.join(ir_dir, f))))
        src.pop("files", None)
        inp = os.path.join(work, "in-" + f)
        out = os.path.join(work, "out-" + f)
        json.dump(src, open(inp, "w"))
        r = subprocess.run([exe, "encode", inp, out], capture_output=True, text=True)
        if r.returncode != 0:
            bad.append((f, "decode: " + r.stderr.strip()[:300]))
            continue
        d = first_diff(src, json.load(open(out)))
        if d:
            bad.append((f, d))
        else:
            ok += 1
    print(f"round trip: {ok}/{len(files)} models identical")
    for f, why in bad:
        print(f"FAIL {f}: {why}")
    sys.exit(1 if bad or not files else 0)

if __name__ == "__main__":
    main()
