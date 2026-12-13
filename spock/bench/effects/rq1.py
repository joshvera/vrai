#!/usr/bin/env python3
"""RQ1 of the Vrai paper (F0014): do effects cost the engine anything?

For each benchmark, three programs are checked:

- effect:  the model as written, with an effect trait bound to a handler (`type I = H;`).
- wrapped: the same file with the trait removed and every use of it renamed to the
           handler, so the handler is an ordinary struct with actions. The front end lowers
           the effect program to this one; the script checks that their IR is equal up to the
           operation marks (`Action::op`) and source names, so any time difference between
           the two is the engine's run-time commit check, nothing else.
- inline:  the effect-free model with the handler written into the actions by hand (for corpus
           models, the corpus port itself).

Each is checked with `spock check --no-cache --json --workers W --ignore-expect`, on the
compiled engine (JIT) and the VM (`SPOCK_VM=1`), `--repeats` times, the three variants taking
turns run by run. The time is the report's `seconds` (the search, without compilation); the
wall clock of the whole command is recorded too. Distinct states, depth and verdict must be the
same for the three variants, or the script fails.

With `--skip-refused`, a benchmark whose effect or inline program the engine refuses to load
(an older engine reading syntax added since, such as `trait`) is skipped instead of failing
the run, and listed with the engine's first error line under "Skipped" in rq1.md and
`skipped` in rq1.json, so the count of what was not compared is never silent. A run that
compares nothing fails.

Usage: rq1.py --spock target/release/spock [--repeats 5] [--workers 1] [--only NAME,..]
              [--backends jit,vm] [--skip-refused] [--out DIR]
"""

import argparse
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent  # the spock workspace

# NAME, effect file, effect model, inline file, inline model, {interface: handler}.
# Paths are relative to the spock workspace.
BENCHES = [
    ("token_ring/bag", "bench/effects/token_ring.spock", "bag", "bench/effects/token_ring_inline.spock", "bag", {"Net": "Bag"}),
    ("token_ring/fifo", "bench/effects/token_ring.spock", "fifo", "bench/effects/token_ring_inline.spock", "fifo", {"Net": "Fifo"}),
    ("token_ring/lossy", "bench/effects/token_ring.spock", "lossy", "bench/effects/token_ring_inline.spock", "lossy", {"Net": "Lossy"}),
    ("token_ring/bag_big", "bench/effects/token_ring.spock", "bag_big", "bench/effects/token_ring_inline.spock", "bag_big", {"Net": "Bag"}),
    ("token_ring/fifo_big", "bench/effects/token_ring.spock", "fifo_big", "bench/effects/token_ring_inline.spock", "fifo_big", {"Net": "Fifo"}),
    ("token_ring/lossy_big", "bench/effects/token_ring.spock", "lossy_big", "bench/effects/token_ring_inline.spock", "lossy_big", {"Net": "Lossy"}),
    ("two_phase/three_rms", "bench/effects/two_phase.spock", "three_rms", "bench/effects/two_phase_inline.spock", "three_rms", {"Msgs": "Broadcast"}),
    ("two_phase/eight_rms", "bench/effects/two_phase.spock", "eight_rms", "bench/effects/two_phase_inline.spock", "eight_rms", {"Msgs": "Broadcast"}),
    ("chang_roberts/three", "bench/effects/chang_roberts.spock", "three", "bench/effects/chang_roberts_inline.spock", "three", {"Chan": "Mailboxes"}),
    ("chang_roberts/seven", "bench/effects/chang_roberts.spock", "seven", "bench/effects/chang_roberts_inline.spock", "seven", {"Chan": "Mailboxes"}),
    ("echo/three_nodes", "bench/effects/echo.spock", "three_nodes", "specs/echo.spock", "three_nodes", {"Net": "Inboxes"}),
    ("huang/five", "bench/effects/huang.spock", "five", "specs/huang.spock", "five", {"Net": "Queues"}),
    ("lamport_mutex/three_procs", "bench/effects/lamport_mutex.spock", "three_procs", "specs/lamport_mutex.spock", "three_procs", {"Net": "Channels"}),
    ("voucher_transaction/issue", "bench/effects/voucher_transaction.spock", "issue", "specs/voucher_transaction.spock", "issue", {"Msgs": "Broadcast"}),
]

VARIANTS = ("effect", "wrapped", "inline")


def unwrap(text: str, binding: dict) -> str:
    """The effect file with its effect traits removed and renamed to their handlers."""
    for iface, handler in binding.items():
        m = re.search(r"^(?:trait|effect)\s+" + re.escape(iface) + r"\s*\{", text, re.M)
        if not m:
            raise SystemExit(f"no effect or trait {iface}")
        depth, i = 0, m.end() - 1
        while True:
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
            if depth == 0:
                break
        text = text[: m.start()] + text[i:]
        text = re.sub(r"^\s*type\s+" + iface + r"\s*=\s*\w+\s*;\s*\n", "", text, flags=re.M)
        text = re.sub(r"\bimpl\s+" + iface + r"\s+for\s+", "impl ", text)
        text = re.sub(r"\bany\s+" + iface + r"\b", handler, text)
        text = re.sub(r"\b" + iface + r"\b", handler, text)
    return text


def run(spock, path, model, backend, workers, root):
    env = dict(os.environ)
    env.pop("SPOCK_VM", None)
    if backend == "vm":
        env["SPOCK_VM"] = "1"
    cmd = [spock, "check", "--no-cache", "--json", "--ignore-expect", "--workers", str(workers),
           "--model", model, str(path)]
    t0 = time.monotonic()
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    wall = time.monotonic() - t0
    rows = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
    rows = [r for r in rows if r.get("model") == model]
    if len(rows) != 1:
        raise SystemExit(f"{' '.join(cmd)}: expected one report\n{p.stdout}\n{p.stderr}")
    r = rows[0]
    return {"verdict": r["outcome"]["kind"], "distinct": r.get("distinct"), "depth": r.get("depth"),
            "generated": r.get("generated"), "seconds": r.get("seconds"), "wall": wall}


def lower(spock, path, model):
    """The model's IR as JSON, or the engine's refusal: (ir, None) or (None, error text)."""
    with tempfile.NamedTemporaryFile(suffix=".json") as f:
        cmd = [spock, "check", "--model", model, "--ir-json", f.name, str(path)]
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != 0:
            return None, f"{' '.join(cmd)}\n{p.stdout}\n{p.stderr}"
        return json.load(open(f.name)), None


def ir(spock, path, model, root):
    got, err = lower(spock, path, model)
    if err is not None:
        raise SystemExit(err)
    return got


def first_error(text):
    """The first line of an engine's refusal that says something, for the skipped list."""
    lines = [l.strip() for l in text.splitlines()[1:] if l.strip()]
    return lines[0][:200] if lines else "refused"


def strip(x):
    """The IR without what an effect program may differ in: operation marks and file names."""
    if isinstance(x, dict):
        return {k: strip(v) for k, v in x.items() if k not in ("op", "files", "span")}
    if isinstance(x, list):
        return [strip(v) for v in x]
    return x


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spock", required=True)
    ap.add_argument("--repeats", type=int, default=5)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--backends", default="jit,vm")
    ap.add_argument("--only", default="")
    ap.add_argument("--ir-only", action="store_true",
                    help="check effect and wrapped IR on every selected model without timing searches")
    ap.add_argument("--legacy-traits", action="store_true",
                    help="for the pre-opt-in engine only, spell effect declarations as trait")
    ap.add_argument("--skip-refused", action="store_true",
                    help="skip, and list, benchmarks the engine refuses to load")
    ap.add_argument("--out", default="rq1-out")
    a = ap.parse_args()
    spock = str(Path(a.spock).resolve())
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    only = set(filter(None, a.only.split(",")))
    benches = [b for b in BENCHES if not only or b[0] in only]

    if not benches or a.repeats < 1 or only - {b[0] for b in benches}:
        ap.error("expected known benchmarks and a positive repeat count")
    results = []
    skipped = []
    failed = False
    with tempfile.TemporaryDirectory() as tmp:
        if a.legacy_traits:
            # Keep sibling imports (voucher_life_cycle) beside the legacy and wrapped specs.
            for sibling in HERE.glob("*.spock"):
                shutil.copyfile(sibling, Path(tmp) / sibling.name)
        for name, efile, emodel, ifile, imodel, binding in benches:
            efile, ifile = ROOT / efile, ROOT / ifile
            original = efile
            if a.legacy_traits:
                source, count = re.subn(r"(?m)^effect(?=\s+\w+\s*\{)", "trait", efile.read_text())
                if count != len(binding):
                    raise SystemExit(f"{name}: expected {len(binding)} effect declarations, got {count}")
                efile = Path(tmp) / efile.name
                efile.write_text(source)
            if a.skip_refused:
                refused = [(f, err) for f, m in ((efile, emodel), (ifile, imodel))
                           for _, err in [lower(spock, f, m)] if err is not None]
                if refused:
                    f, err = refused[0]
                    skipped.append({"bench": name, "file": str((original if f == efile else f).relative_to(ROOT)),
                                    "error": first_error(err)})
                    print(f"{name:32} SKIPPED: {skipped[-1]['file']}: {skipped[-1]['error']}", flush=True)
                    continue
            # The wrapped program sits next to the effect file, so its `use`s resolve the same.
            wfile = efile.with_name(efile.stem + "__wrapped_" + emodel + ".spock")
            wfile.write_text(unwrap(efile.read_text(), binding))
            try:
                same_ir = strip(ir(spock, efile, emodel, ROOT)) == strip(ir(spock, wfile, emodel, ROOT))
                if a.ir_only:
                    if not same_ir:
                        raise SystemExit(f"{name}: wrapped IR differs")
                    results.append({"bench": name, "model": emodel, "same_ir": same_ir})
                    continue
                files = {"effect": (efile, emodel), "wrapped": (wfile, emodel), "inline": (ifile, imodel)}
                for backend in a.backends.split(","):
                    runs = {v: [] for v in VARIANTS}
                    for _ in range(1):  # warm-up, unmeasured
                        for v in VARIANTS:
                            run(spock, *files[v], backend, a.workers, ROOT)
                    for k in range(a.repeats):
                        order = VARIANTS[k % 3:] + VARIANTS[: k % 3]
                        for v in order:
                            runs[v].append(run(spock, *files[v], backend, a.workers, ROOT))
                    answers = {v: {(r["verdict"], r["distinct"], r["depth"]) for r in runs[v]} for v in VARIANTS}
                    same = len(set().union(*answers.values())) == 1
                    failed |= not same or not same_ir
                    med = {v: statistics.median(r["seconds"] for r in runs[v]) for v in VARIANTS}
                    row = {
                        "bench": name, "backend": backend, "workers": a.workers, "repeats": a.repeats,
                        "same_answer": same, "same_ir": same_ir,
                        "answer": {v: sorted(answers[v]) for v in VARIANTS},
                        "median_seconds": med,
                        "median_wall": {v: statistics.median(r["wall"] for r in runs[v]) for v in VARIANTS},
                        "effect_over_wrapped": med["effect"] / med["wrapped"] if med["wrapped"] else None,
                        "effect_over_inline": med["effect"] / med["inline"] if med["inline"] else None,
                        "runs": runs,
                    }
                    results.append(row)
                    print(f"{name:32} {backend:3} states={sorted(answers['effect'])} same={same} ir={same_ir} "
                          f"effect={med['effect']:.3f}s wrapped={med['wrapped']:.3f}s inline={med['inline']:.3f}s",
                          flush=True)
            finally:
                wfile.unlink()

    (out / "rq1.json").write_text(json.dumps({"results": results, "skipped": skipped}, indent=1))
    if a.ir_only:
        if len(results) != len(benches):
            raise SystemExit("IR comparison requires every selected benchmark")
        print(f"{len(results)} RQ1 models with matching wrapped IR")
        return
    lines = ["| benchmark | backend | distinct states | same states | same IR (effect = wrapped) | effect s | wrapped s | inline s | effect/wrapped | effect/inline |",
             "|---|---|---|---|---|---|---|---|---|---|"]
    for r in results:
        m = r["median_seconds"]
        st = r["answer"]["effect"][0][1] if r["answer"]["effect"] else "?"
        lines.append(f"| {r['bench']} | {r['backend']} | {st} | {'yes' if r['same_answer'] else 'NO'} | "
                     f"{'yes' if r['same_ir'] else 'NO'} | {m['effect']:.3f} | {m['wrapped']:.3f} | {m['inline']:.3f} | "
                     f"{r['effect_over_wrapped']:.3f} | {r['effect_over_inline']:.3f} |")
    md = "\n".join(lines) + f"\n\nMedians of {a.repeats} runs after one warm-up, {a.workers} worker(s); time is the report's search seconds.\n"
    if skipped:
        md += f"\n**Skipped: {len(skipped)} of {len(benches)} benchmarks**, refused by this engine:\n\n"
        md += "\n".join(f"- {s['bench']}: `{s['file']}`: {s['error']}" for s in skipped) + "\n"
    (out / "rq1.md").write_text(md)
    print(md)
    if not results:
        print("compared nothing: every benchmark was refused", file=sys.stderr)
    sys.exit(1 if failed or not results else 0)


if __name__ == "__main__":
    main()
