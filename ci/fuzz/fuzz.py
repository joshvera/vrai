#!/usr/bin/env python3
"""Differential fuzzer for the Lean pipeline (ci/fuzz, #440 support).

Each seed gives a small spock program (gen.py). The program goes through

  * spock's checker (`lowered` in surface_ast_dump's graph: lower.rs's verdict),
  * the Lean checker (formal/Surface, `surface d0`),
  * the Lean translator (`pipeline trcensus`), its pointwise diff against spock's IR
    (`pipeline trirdiff`, the existing ci/elabdiff.py comparison),
  * and both verdicts: `pipeline verdict` against `spock check --json`.

Disagreements (classes):
  check-rejects   lower.rs accepts, the Lean checker rejects            (a D0 failure)
  check-wider     lower.rs rejects, the Lean checker accepts            (D0 allows it; reported)
  tr-wider        lower.rs rejects, the translator accepts a model
  tr-ir           the translated model's states or steps differ from spock's IR
  verdict         the translated model's verdict differs from spock's
Counted, not disagreements: spock rejects (the generator is not an oracle), the translator
refuses a model spock accepts, search limits. A tool that crashes is `tool-error`; a run
where most programs crash reports that instead of a clean pass.

usage: fuzz.py run  --seeds A:B --out DIR [--shrink] [--without FEATURE...]
       fuzz.py one  FILE.spock                      (classify one program)
       fuzz.py shrink FILE.spock                    (minimise it, same disagreement class)
Tools come from --bin-dir (spock, surface_ast_dump, ir_dump), --pipeline and --surface, or the
FUZZ_BIN, FUZZ_PIPELINE and FUZZ_SURFACE environment variables.
"""
import argparse
import collections
import concurrent.futures
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import gen  # noqa: E402
import elabdiff  # noqa: E402

MODEL = "m"
DISAGREEMENTS = ("check-rejects", "check-wider", "tr-wider", "tr-ir", "verdict")


class Tools:
    def __init__(self, a):
        self.bin = a.bin_dir or os.environ.get("FUZZ_BIN", "spock/target/release")
        self.pipeline = a.pipeline or os.environ.get("FUZZ_PIPELINE",
                                                    "formal/Pipeline/.lake/build/bin/pipeline")
        self.surface = a.surface or os.environ.get("FUZZ_SURFACE",
                                                  "formal/Surface/.lake/build/bin/surface")
        self.timeout = a.timeout

    def exe(self, name):
        for d in (self.bin, os.path.join(self.bin, "examples")):
            p = os.path.abspath(os.path.join(d, name))
            if os.path.exists(p):
                return p
        raise SystemExit(f"no {name} under {self.bin}")


def sh(cmd, timeout, cwd=None):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=cwd)
    except subprocess.TimeoutExpired:
        return None
    return r


def last_json(text):
    for line in reversed(text.splitlines()):
        if line.startswith("{"):
            try:
                return json.loads(line)
            except ValueError:
                pass
    return None


def verdict_class(rep):
    """spock's verdict as safe/unsafe, or None when it is no comparable verdict."""
    if not rep:
        return None
    c = elabdiff.spock_class(rep)
    return c if c in ("safe", "unsafe") else None


def classify(src, t, work):
    """Run one program through every checker. Returns a dict: `class` (a DISAGREEMENTS
    member, or one of rust-reject, parse-reject, tr-refused, tool-error, agree) and details."""
    res = {"features": {}}
    graph = os.path.join(work, "graph.json")
    r = sh([t.exe("surface_ast_dump"), src], t.timeout)
    if r is None or not r.stdout.strip():
        return {"class": "tool-error", "detail": "surface_ast_dump: " + (r.stderr[-200:] if r else "timeout")}
    open(graph, "w").write(r.stdout)
    g = json.loads(r.stdout.splitlines()[0])
    if "lowered" not in g:
        return {"class": "parse-reject", "detail": str(g.get("error"))[:200]}
    rust_err = g["lowered"].get(MODEL)
    rust_ok = MODEL in g["lowered"] and rust_err is None
    res["rust"] = "accepts" if rust_ok else f"rejects: {rust_err}"

    d0 = sh([t.surface, "d0", graph, "0"], t.timeout)
    if d0 is None or "models:" not in d0.stdout:
        return {"class": "tool-error", "detail": "surface d0: " + ((d0.stdout + d0.stderr)[-200:] if d0 else "timeout")}
    for line in d0.stdout.splitlines():
        if line.startswith("D0 "):
            msg = re.sub(r"^.*? check rejects at \S+?:\d+: ", "", line)[:200]
            return {"class": "check-rejects", "detail": msg, "shape": re.sub(r"\d+", "N", msg)[:60], **res}
        if line.startswith("wider "):
            msg = line.split("rejects: ", 1)[-1][:200]
            return {"class": "check-wider", "detail": msg, "shape": re.sub(r"\d+", "N", msg)[:60], **res}

    tr = sh([t.pipeline, "trcensus", graph], t.timeout)
    if tr is None:
        return {"class": "tool-error", "detail": "trcensus timeout"}
    rows = [json.loads(l) for l in tr.stdout.splitlines() if l.startswith('{"') and '"spec"' in l]
    if not rows and not rust_ok:
        return {"class": "rust-reject", "detail": str(rust_err)[:120]}
    if not rows:
        return {"class": "tool-error", "detail": "trcensus: " + (tr.stdout + tr.stderr)[-200:]}
    row = rows[0]
    if not rust_ok:
        if row["ok"]:
            return {"class": "tr-wider", "detail": f"spock: {rust_err}", **res}
        return {"class": "rust-reject", "detail": str(rust_err)[:120]}
    if not row["ok"]:
        return {"class": "tr-refused", "detail": str(row.get("error", ""))[:200], **res}

    irdir = os.path.join(work, "ir")
    os.makedirs(irdir, exist_ok=True)
    sh([t.exe("ir_dump"), irdir, src], t.timeout)
    irs = glob.glob(os.path.join(irdir, f"*__{MODEL}.json"))
    if not irs:
        return {"class": "tool-error", "detail": "ir_dump wrote no IR"}
    d = sh([t.pipeline, "trirdiff", graph, src, MODEL, irs[0], "300", "0", "1"], t.timeout)
    rep = last_json(d.stdout) if d else None
    if rep is None:
        return {"class": "tool-error", "detail": "trirdiff: " + ((d.stdout + d.stderr)[-200:] if d else "timeout")}
    if rep.get("mismatched"):
        first = (rep.get("mismatches") or [""])[0]
        return {"class": "tr-ir", "detail": first[:200], "shape": re.sub(r"\d+", "N", first)[:80], **res}

    lean = sh([t.pipeline, "verdict", graph, MODEL], t.timeout)
    lj = last_json(lean.stdout) if lean else None
    spock = elabdiff.spock_report(t.exe("spock"), os.path.dirname(src), src, MODEL, [], t.timeout)
    sc = verdict_class(spock)
    lc = lj.get("verdict") if lj else None
    if sc and lc in ("safe", "unsafe") and sc != lc:
        return {"class": "verdict", "detail": f"spock {sc}, Lean translator {lc}",
                "shape": f"{sc}/{lc}", **res}
    return {"class": "agree", "detail": "", "verdicts": f"{sc}/{lc}", **res}


def classify_text(text, t, name="p.spock"):
    with tempfile.TemporaryDirectory(prefix="fuzz-") as work:
        src = os.path.join(work, name)
        open(src, "w").write(text)
        return classify(src, t, work)


def same_bug(a, b):
    """The shrinker's predicate: the same class, and for tr-ir the same kind of mismatch."""
    return a["class"] == b["class"] and a.get("shape") == b.get("shape")


def pairs(line):
    """Matching bracket pairs of one line as (open, close) offsets."""
    stack, out = [], []
    for i, c in enumerate(line):
        if c in "({[":
            stack.append(i)
        elif c in ")}]" and stack:
            out.append((stack.pop(), i))
    return sorted(out)


def candidates(line):
    """Smaller versions of one line: a parenthesised group, a match or an if expression
    replaced by a literal or by one of its parts, a match arm dropped, a literal simplified."""
    ps = pairs(line)
    close = dict(ps)
    out = []
    for o, c in ps:
        if line[o] == "(":
            inner = line[o + 1:c]
            for rep in ("0", "1", inner):
                out.append((c - o, line[:o] + rep + line[c + 1:]))
    for m in re.finditer(r"\bmatch\b", line):
        brace = line.find("{", m.end())
        if brace in close:
            end = close[brace]
            for rep in ("0", "1"):
                out.append((end - m.start(), line[:m.start()] + rep + line[end + 1:]))
            body, arms, depth, cur = line[brace + 1:end], [], 0, ""
            for ch in body:
                depth += ch in "({[" and 1 or ch in ")}]" and -1 or 0
                if ch == "," and depth == 0:
                    arms.append(cur)
                    cur = ""
                else:
                    cur += ch
            arms.append(cur)
            if len(arms) > 1:
                for i in range(len(arms)):
                    rest = arms[:i] + arms[i + 1:]
                    out.append((len(arms[i]), line[:brace + 1] + ",".join(rest) + line[end:]))
    for m in re.finditer(r"\bif\b", line):
        brace = line.find("{", m.end())
        if brace in close:
            end = close[brace]
            rest = line[end + 1:]
            e = re.match(r"\s*else\s*", rest)
            if e and rest[e.end():].startswith("{"):
                eb = end + 1 + e.end()
                if eb in close:
                    for rep in (line[brace + 1:end].strip(), line[eb + 1:close[eb]].strip(), "0", "1"):
                        out.append((close[eb] - m.start(), line[:m.start()] + rep + line[close[eb] + 1:]))
    for m in re.finditer(r"(?<![\w.])[2-9](?![\w.])", line):
        for rep in ("0", "1"):
            out.append((1, line[:m.start()] + rep + line[m.end():]))
    out.sort(key=lambda x: -x[0])
    return [c for _, c in out if c != line]


def shrink(text, t, target, budget=300):
    """Delta-debug the lines, then shrink the expressions of each line, keeping spock's
    acceptance and the target's disagreement (same class, same kind of mismatch) throughout.
    A candidate that slides into another bug or into an ill-typed program is refused."""
    lines = text.splitlines()
    calls = 0
    seen = {}

    def holds(ls):
        nonlocal calls
        key = "\n".join(ls) + "\n"
        if key in seen:
            return seen[key]
        if calls >= budget:
            return False
        calls += 1
        got = classify_text(key, t)
        seen[key] = same_bug(got, target) and got.get("rust", "").split(":")[0] == target.get("rust", "").split(":")[0]
        return seen[key]

    n = 2
    while len(lines) >= 2 and calls < budget:
        chunk = max(1, len(lines) // n)
        removed = False
        for i in range(0, len(lines), chunk):
            cand = lines[:i] + lines[i + chunk:]
            if cand and holds(cand):
                lines, n, removed = cand, max(n - 1, 2), True
                break
        if not removed:
            if chunk == 1:
                break
            n = min(len(lines), n * 2)
    progress = True
    while progress and calls < budget:
        progress = False
        for i in range(len(lines)):
            for cand in candidates(lines[i]):
                if calls >= budget:
                    break
                if holds(lines[:i] + [cand] + lines[i + 1:]):
                    lines[i] = cand
                    progress = True
                    break
    return "\n".join(lines) + "\n", calls


def run(a):
    t = Tools(a)
    lo, hi = map(int, a.seeds.split(":"))
    os.makedirs(a.out, exist_ok=True)
    counts, found, features = collections.Counter(), {}, collections.Counter()

    def one(seed):
        text = gen.generate(seed, a.without)
        return seed, text, classify_text(text, t, f"seed{seed}.spock")

    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        results = list(pool.map(one, range(lo, hi)))
    for seed, text, res in results:
        counts[res["class"]] += 1
        if res["class"] in DISAGREEMENTS:
            found.setdefault((res["class"], res.get("shape", "")), []).append((seed, text, res))
        if res["class"] == "tool-error":
            counts["tool-error:" + res["detail"][:60]] += 1
    n = hi - lo
    print(f"programs: {n}")
    for k, v in sorted(counts.items()):
        print(f"  {k:28} {v}")
    accepted = n - counts["rust-reject"] - counts["parse-reject"] - counts["tool-error"]
    print(f"spock accepted {accepted}; translator refused {counts['tr-refused']}; "
          f"compared fully {counts['agree'] + counts['tr-ir'] + counts['verdict']}")
    if counts["tool-error"] * 2 > n:
        print("FAIL: most programs hit a tool error, the run says nothing")
        return 2
    report = []
    for n_done, ((cls, shape), hits) in enumerate(sorted(found.items())):
        seed, text, res = hits[0]
        small, calls = (shrink(text, t, res, a.budget) if a.shrink and n_done < a.max_shrink else (text, 0))
        key = hashlib.sha1(small.encode()).hexdigest()[:8]
        path = os.path.join(a.out, f"{cls}-{key}.spock")
        open(path, "w").write(small)
        print(f"\n== {cls} ({len(hits)} seeds, first {seed}; {res['detail']})  -> {path}")
        print(small if calls else "(not minimised)")
        report.append({"class": cls, "seeds": [h[0] for h in hits], "detail": res["detail"],
                       "reproducer": path, "shrunk": bool(calls)})
    json.dump({"counts": counts, "findings": report}, open(os.path.join(a.out, "report.json"), "w"), indent=1)
    return 1 if report and a.strict else 0


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--bin-dir")
    p.add_argument("--pipeline")
    p.add_argument("--surface")
    p.add_argument("--timeout", type=int, default=120)
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--seeds", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--jobs", type=int, default=2)
    r.add_argument("--shrink", action="store_true")
    r.add_argument("--max-shrink", type=int, default=8, help="minimise at most this many findings")
    r.add_argument("--budget", type=int, default=800)
    r.add_argument("--strict", action="store_true", help="exit 1 when a disagreement is found")
    r.add_argument("--without", nargs="*", default=[], choices=gen.FEATURES)
    o = sub.add_parser("one")
    o.add_argument("file")
    s = sub.add_parser("shrink")
    s.add_argument("file")
    s.add_argument("--budget", type=int, default=800)
    a = p.parse_args()
    t = Tools(a)
    if a.cmd == "run":
        sys.exit(run(a))
    text = open(a.file).read()
    res = classify_text(text, t)
    print(json.dumps(res))
    if a.cmd == "shrink":
        if res["class"] not in DISAGREEMENTS:
            sys.exit("not a disagreement")
        small, calls = shrink(text, t, res, a.budget)
        print(f"-- {calls} checks\n{small}")


if __name__ == "__main__":
    main()
