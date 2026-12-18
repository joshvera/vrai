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
import time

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


def census_outcome(stdout, stderr, rust_ok, rust_err):
    """Read `pipeline trcensus` for one model. Returns (kind, detail): tr-wider (the translator
    accepts a model spock refuses: reported as an `accepted, and spock refuses it` line and in
    the summary's accepted_spock_refuses, with no per-model row), rust-reject, tr-refused,
    tool-error, or ok."""
    lines = stdout.splitlines()
    # Lean's JSON printer sorts keys, so the summary does not begin with "models".
    summary = next((json.loads(l) for l in reversed(lines)
                    if l.startswith("{") and '"accepted_spock_refuses"' in l), None)
    wider = any(l.startswith("accepted, and spock refuses it:") for l in lines) or \
        bool(summary and summary.get("accepted_spock_refuses"))
    if not rust_ok:
        if wider:
            return "tr-wider", f"spock: {rust_err}"
        if summary is None:
            return "tool-error", "trcensus: " + (stdout + stderr)[-200:]
        return "rust-reject", str(rust_err)[:120]
    rows = [json.loads(l) for l in lines if l.startswith('{"') and '"spec"' in l]
    if not rows:
        return "tool-error", "trcensus: " + (stdout + stderr)[-200:]
    if not rows[0]["ok"]:
        return "tr-refused", str(rows[0].get("error", ""))[:200]
    return "ok", ""


def ir_outcome(rep):
    """Read `pipeline trirdiff`'s report. A rejected model (`{"rejected": ..}`, exit 2) is a
    disagreement, as the translator accepted it; a report without counts is a tool error."""
    if "rejected" in rep:
        return "tr-ir", "rejected by the diff: " + str(rep["rejected"])[:150]
    if "mismatched" not in rep or "agree" not in rep:
        return "tool-error", json.dumps(rep)[:200]
    if rep["mismatched"]:
        return "tr-ir", (rep.get("mismatches") or [""])[0]
    return "ok", ""


PRIORITY = ("tr-ir", "verdict", "tr-wider", "check-rejects", "check-wider")


def shape_of(msg):
    """A message with its numbers and the names it mentions blanked, so one cause is one shape."""
    msg = re.sub(r"\b(bind|constructor|Wrap|Pair|Leaf|R|O) \w+", r"\1 NAME", msg)
    return re.sub(r"\d+", "N", msg)[:60]


def classify(src, t, work):
    """Run one program through every checker, every stage that can run. Returns a dict:
    `class` (the most serious DISAGREEMENTS member found, else rust-reject, parse-reject,
    tr-refused, tool-error or agree), `all` (every (class, shape, detail) found) and details."""
    found = []
    res = {"all": found, "stage": "start"}

    def done(cls, detail="", shape=None, **extra):
        if found:
            top = min(found, key=lambda f: PRIORITY.index(f[0]))
            return {**res, "class": top[0], "shape": top[1], "detail": top[2]}
        return {**res, "class": cls, "detail": detail, **({"shape": shape} if shape else {}), **extra}

    graph = os.path.join(work, "graph.json")
    r = sh([t.exe("surface_ast_dump"), src], t.timeout)
    if r is None or not r.stdout.strip():
        return done("tool-error", "surface_ast_dump: " + (r.stderr[-200:] if r else "timeout"))
    open(graph, "w").write(r.stdout)
    g = json.loads(r.stdout.splitlines()[0])
    if "lowered" not in g:
        return done("parse-reject", str(g.get("error"))[:200])
    rust_err = g["lowered"].get(MODEL)
    rust_ok = MODEL in g["lowered"] and rust_err is None
    res["rust"] = "accepts" if rust_ok else f"rejects: {rust_err}"
    res["spock_accepts"] = rust_ok
    res["stage"] = "checked-by-spock"

    d0 = sh([t.surface, "d0", graph, "0"], t.timeout)
    if d0 is None or "models:" not in d0.stdout:
        return done("tool-error", "surface d0: " + ((d0.stdout + d0.stderr)[-200:] if d0 else "timeout"))
    for line in d0.stdout.splitlines():
        if line.startswith("D0 "):
            msg = re.sub(r"^.*? check rejects at \S+?:\d+: ", "", line)[:200]
            found.append(("check-rejects", shape_of(msg), msg))
        if line.startswith("wider "):
            msg = line.split("rejects: ", 1)[-1][:200]
            found.append(("check-wider", shape_of(msg), msg))

    res["stage"] = "checked-by-lean"
    tr = sh([t.pipeline, "trcensus", graph], t.timeout)
    if tr is None:
        return done("tool-error", "trcensus timeout")
    verdict_, why = census_outcome(tr.stdout, tr.stderr, rust_ok, rust_err)
    if verdict_ == "tr-wider":
        found.append(("tr-wider", shape_of(str(rust_err)), why))
        return done("rust-reject", str(rust_err)[:120])
    if verdict_ == "rust-reject":
        return done("rust-reject", why)
    if verdict_ == "tool-error":
        return done("tool-error", why)
    if verdict_ == "tr-refused":
        res["refusal"] = why
        return done("tr-refused", why)

    res["stage"] = "translated"
    irdir = os.path.join(work, "ir")
    os.makedirs(irdir, exist_ok=True)
    sh([t.exe("ir_dump"), irdir, src], t.timeout)
    irs = glob.glob(os.path.join(irdir, f"*__{MODEL}.json"))
    if not irs:
        return done("tool-error", "ir_dump wrote no IR")
    d = sh([t.pipeline, "trirdiff", graph, src, MODEL, irs[0], "300", "0", "1"], t.timeout)
    rep = last_json(d.stdout) if d else None
    if rep is None:
        return done("tool-error", "trirdiff: " + ((d.stdout + d.stderr)[-200:] if d else "timeout"))
    kind, first = ir_outcome(rep)
    if kind == "tool-error":
        return done("tool-error", "trirdiff: " + first)
    if kind == "tr-ir":
        found.append(("tr-ir", shape_of(first), first[:200]))

    # The stage says what was established: only a match of the IR counts as compared-to-ir.
    res["stage"] = "compared-to-ir" if kind == "ok" else "ir-rejected"
    lean = sh([t.pipeline, "verdict", graph, MODEL], t.timeout)
    lj = last_json(lean.stdout) if lean else None
    spock = elabdiff.spock_report(t.exe("spock"), os.path.dirname(src), src, MODEL, [], t.timeout)
    sc = verdict_class(spock)
    lc = lj.get("verdict") if lj else None
    if sc and lc in ("safe", "unsafe") and sc != lc:
        found.append(("verdict", f"{sc}/{lc}", f"spock {sc}, Lean translator {lc}"))
    if sc and lc in ("safe", "unsafe"):
        if kind == "ok":
            res["stage"] = "compared-verdicts"
        return done("agree", verdicts=f"{sc}/{lc}")
    # One side gave no safe/unsafe verdict (a limit, an error): not an agreement.
    return done("no-verdict", f"spock {sc}, Lean translator {lc}")


def classify_text(text, t, name="p.spock"):
    with tempfile.TemporaryDirectory(prefix="fuzz-") as work:
        src = os.path.join(work, name)
        open(src, "w").write(text)
        return classify(src, t, work)


def same_bug(got, target):
    """The shrinker's predicate: the candidate still shows the target's disagreement
    (same class, same shape of mismatch or message), whatever else it shows."""
    want = (target["class"], target.get("shape"))
    return any((c, sh_) == want for c, sh_, _ in got["all"])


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

    # Whole items first: a top-level item runs from a line at brace depth 0 to the line that closes it.
    progress = True
    while progress and calls < budget:
        progress = False
        starts, depth = [], 0
        for i, l in enumerate(lines):
            if depth == 0:
                starts.append(i)
            depth += l.count("{") - l.count("}")
        for k, st in enumerate(starts):
            end = starts[k + 1] if k + 1 < len(starts) else len(lines)
            if holds(lines[:st] + lines[end:]):
                lines = lines[:st] + lines[end:]
                progress = True
                break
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


def load_known(path):
    """ci/fuzz/known.txt: `class | regex on the shape | note`, a disagreement already understood
    (it is counted, not reported). Keep it short; every line should link its issue."""
    rows = []
    if path and os.path.exists(path):
        for line in open(path):
            line = line.split("#")[0].strip()
            if line:
                cls, rx, *_ = [x.strip() for x in line.split("|")]
                rows.append((cls, re.compile(rx)))
    return rows


def is_known(known, cls, shape):
    return any(c == cls and rx.search(shape or "") for c, rx in known)


def run(a):
    t = Tools(a)
    lo, hi = map(int, a.seeds.split(":"))
    os.makedirs(a.out, exist_ok=True)
    counts, found, stages = collections.Counter(), {}, collections.Counter()
    refusals = collections.Counter()

    deadline = time.time() + a.time_limit if a.time_limit else None

    def one(seed):
        if deadline and time.time() > deadline:
            return seed, None, None            # out of time: not run, not counted
        text = gen.generate(seed, a.without)
        return seed, text, classify_text(text, t, f"seed{seed}.spock")

    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        results = [r for r in pool.map(one, range(lo, hi)) if r[1] is not None]
    known = load_known(a.known)
    accepted = 0
    for seed, text, res in results:
        counts[res["class"]] += 1
        stages[res["stage"]] += 1
        # Acceptance and stage are facts of the run, whatever finding ranks highest.
        accepted += bool(res.get("spock_accepts"))
        if res.get("refusal"):
            refusals[shape_of(res["refusal"])] += 1
        for cls, shape, detail in res["all"]:
            if is_known(known, cls, shape):
                counts[f"known {cls}"] += 1
                continue
            found.setdefault((cls, shape), []).append((seed, text, {**res, "class": cls, "shape": shape, "detail": detail}))
        if res["class"] == "tool-error":
            counts["tool-error:" + res["detail"][:60]] += 1
    n = len(results)
    print(f"programs: {n}")
    for k, v in sorted(counts.items()):
        print(f"  {k:28} {v}")
    print(f"spock accepted {accepted}; translator refused {counts['tr-refused']}")
    print("furthest stage reached: " + ", ".join(f"{k} {v}" for k, v in sorted(stages.items())))
    for why, n_ in refusals.most_common(6):
        print(f"  translator refused {n_}: {why}")
    print("(compared-to-ir: translated model matched spock's IR; compared-verdicts: and both verdicts decided)")
    if counts["tool-error"] * 2 > n:
        print("FAIL: most programs hit a tool error, the run says nothing")
        return 2
    report = []
    order = sorted(found.items(), key=lambda kv: (-1 if kv[0][0] in ('tr-ir', 'verdict', 'tr-wider') else 0, DISAGREEMENTS.index(kv[0][0]), kv[0][1]))
    for n_done, ((cls, shape), hits) in enumerate(order):
        seed, text, res = hits[0]
        small, calls = (shrink(text, t, res, a.budget) if a.shrink and n_done < a.max_shrink else (text, 0))
        key = hashlib.sha1(small.encode()).hexdigest()[:8]
        path = os.path.join(a.out, f"{cls}-{key}.spock")
        open(path, "w").write(small)
        print(f"\n== {cls} ({len(hits)} seeds, first {seed}; {res['detail']})  -> {path}")
        print(small if calls else "(not minimised)")
        report.append({"class": cls, "seeds": [h[0] for h in hits], "detail": res["detail"],
                       "reproducer": path, "shrunk": bool(calls)})
    if a.summary:
        with open(a.summary, "a") as f:
            f.write(f"## {a.out}: seeds {a.seeds}, {n} programs run\n\n")
            f.write("| class | programs |\n|---|---|\n")
            for k, v in sorted(counts.items()):
                if not k.startswith("tool-error:"):
                    f.write(f"| {k} | {v} |\n")
            f.write(f"\nfurthest stage: {dict(stages)}\n\n")
            if not report:
                f.write("No unknown disagreement.\n\n")
            for r_ in report:
                src = open(r_["reproducer"]).read()
                f.write(f"### {r_['class']}: {r_['detail']} ({len(r_['seeds'])} seeds, first {r_['seeds'][0]})\n\n"
                        f"Reproducer `{r_['reproducer']}`{'' if r_['shrunk'] else ' (not minimised)'}:\n\n```spock\n{src}```\n\n")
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
    r.add_argument("--time-limit", type=int, default=0, help="stop starting programs after this many seconds")
    r.add_argument("--summary", help="append a markdown summary of the run to this file")
    r.add_argument("--max-shrink", type=int, default=8, help="minimise at most this many findings")
    r.add_argument("--budget", type=int, default=800)
    r.add_argument("--known", default=os.path.join(HERE, "known.txt"))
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
