#!/usr/bin/env python3
"""Determinism of spock's answers: the same file must give the same report, whatever the run.

usage: determinism.py check SPOCK [--root DIR] [--max-reference S] [--min-compared N]
                            [--only SUBSTR] [--every N] [--configs A,B] [--cover-max S]
                            [--jobs N]

For every `.spock` file under ROOT/specs and ROOT/examples (ROOT defaults to `spock`), the
reference run is `spock check --json --no-cache --ignore-expect --workers 4 FILE`. A file whose
reference run takes longer than MAX_REFERENCE seconds is not compared, and is listed. Every other
file is checked again under each configuration below, and the JSON lines on stdout and the exit
code must be the same as the reference, byte for byte once the `seconds` fields are dropped:
the verdict, the counterexample, the state counts, the depth, the levels, the order of the
models, and the warnings.

  again     the reference command a second time (Rust's hash seeds change per process)
  w1 w2 w3  --workers 1, 2, 3
  vm4 vm1   SPOCK_VM=1 (the bytecode VM, not the compiled backend), --workers 4 and 1
  cold warm with a fresh --cache-dir, twice: the first run writes the cache, the second reads it
  cover     spock check --cover guards,writes --json at --workers 1, 4 and SPOCK_VM=1:
            the same goals, witnesses and unreached sets (files whose reference run took at
            most --cover-max seconds)
  cases     spock check --cover guards --cases DIR, twice, at --workers 1 and 4: the same
            case files, byte for byte (the files `cover` compares)

`determinism.py planted SPOCK` checks the check: it wraps SPOCK in a script that perturbs one
configuration's output (a count at one worker, a counterexample state on the VM, the model order
on a second run, a warm cache's verdict, a case file's bytes, a cover witness at one worker) and
fails unless each is reported against that configuration, and unless a perturbation of the
`seconds` fields alone is not.

Fails if any compared file differs, if a configuration times out or crashes where the reference
did not, or if fewer than MIN_COMPARED files were compared (so a slow runner that skips most
of the corpus does not pass by comparing nothing).
"""
import argparse, concurrent.futures, filecmp, json, os, shutil, subprocess, sys, tempfile, time

SECONDS = "seconds"


def strip_seconds(value):
    if isinstance(value, dict):
        return {k: strip_seconds(v) for k, v in value.items() if k != SECONDS}
    if isinstance(value, list):
        return [strip_seconds(v) for v in value]
    return value


def normal(stdout):
    """The report lines without timings, as canonical JSON (key order is not part of it)."""
    lines = []
    for line in stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            lines.append(json.dumps(strip_seconds(json.loads(line)), sort_keys=True))
        except json.JSONDecodeError:
            lines.append(line)
    return lines


class Run:
    def __init__(self, code, lines, seconds, timed_out):
        self.code, self.lines, self.seconds, self.timed_out = code, lines, seconds, timed_out

    def key(self):
        return (self.code, self.lines)


def run(spock, args, env_extra, timeout, cwd):
    env = dict(os.environ)
    env.pop("SPOCK_VM", None)
    env.pop("SPOCK_WORKERS", None)
    env.update(env_extra)
    start = time.monotonic()
    try:
        p = subprocess.run([spock, *args], cwd=cwd, env=env, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return Run(None, [], time.monotonic() - start, True)
    return Run(p.returncode, normal(p.stdout), time.monotonic() - start, False)


CHECK = ["check", "--json", "--no-cache", "--ignore-expect"]
COVER = ["check", "--json", "--no-cache", "--ignore-expect", "--cover", "guards,writes"]

# name -> (arguments before the file, extra environment)
CONFIGS = {
    "again": (CHECK + ["--workers", "4"], {}),
    "w1": (CHECK + ["--workers", "1"], {}),
    "w2": (CHECK + ["--workers", "2"], {}),
    "w3": (CHECK + ["--workers", "3"], {}),
    "vm4": (CHECK + ["--workers", "4"], {"SPOCK_VM": "1"}),
    "vm1": (CHECK + ["--workers", "1"], {"SPOCK_VM": "1"}),
}
COVER_CONFIGS = {
    "cover-w1": (COVER + ["--workers", "1"], {}),
    "cover-vm4": (COVER + ["--workers", "4"], {"SPOCK_VM": "1"}),
}
ALL = list(CONFIGS) + ["cold", "warm", "cover", "cases"]


def first_difference(a, b):
    if a.code != b.code:
        return f"exit {a.code} vs {b.code}"
    if len(a.lines) != len(b.lines):
        return f"{len(a.lines)} report lines vs {len(b.lines)}"
    for i, (x, y) in enumerate(zip(a.lines, b.lines)):
        if x != y:
            try:
                dx, dy = json.loads(x), json.loads(y)
                keys = sorted(k for k in set(dx) | set(dy) if dx.get(k) != dy.get(k))
                where = dx.get("model", f"line {i}")
                return f"model {where}: " + "; ".join(
                    f"{k}: {short(dx.get(k))} vs {short(dy.get(k))}" for k in keys)
            except (json.JSONDecodeError, AttributeError):
                return f"line {i}: {short(x)} vs {short(y)}"
    return None


def short(v, n=160):
    s = json.dumps(v) if not isinstance(v, str) else v
    return s if len(s) <= n else s[:n] + "…"


def cases_dir(spock, path, workers, timeout, cwd):
    out = tempfile.mkdtemp(prefix="det-cases-")
    shutil.rmtree(out)
    r = run(spock, ["check", "--no-cache", "--ignore-expect", "--quiet", "--workers", str(workers),
                    "--cover", "guards", "--cases", out, path], {}, timeout, cwd)
    return r, out


def same_tree(a, b):
    """None if the two directories hold the same files with the same bytes, else why not."""
    fa = sorted(os.path.relpath(os.path.join(d, f), a) for d, _, fs in os.walk(a) for f in fs) \
        if os.path.isdir(a) else []
    fb = sorted(os.path.relpath(os.path.join(d, f), b) for d, _, fs in os.walk(b) for f in fs) \
        if os.path.isdir(b) else []
    if fa != fb:
        return f"files {sorted(set(fa) ^ set(fb))[:5]}"
    _, mismatch, errors = filecmp.cmpfiles(a, b, fa, shallow=False)
    if mismatch or errors:
        return f"bytes of {(mismatch + errors)[:5]}"
    return None


def check_file(spock, path, ref, opts, cwd):
    """Every configuration of one file: a list of (config, problem)."""
    problems = []
    # Generous: one worker on the VM can be ten times slower than the reference.
    limit = max(60.0, 20 * ref.seconds + 30)

    def compare(name, r):
        if r.timed_out:
            problems.append((name, f"timed out after {limit:.0f} s (reference {ref.seconds:.1f} s)"))
            return
        why = first_difference(ref, r)
        if why:
            problems.append((name, why))

    for name, (args, env) in CONFIGS.items():
        if name in opts.configs:
            compare(name, run(spock, args + [path], env, limit, cwd))
    if "cold" in opts.configs or "warm" in opts.configs:
        cache = tempfile.mkdtemp(prefix="det-cache-")
        try:
            cached = ["check", "--json", "--ignore-expect", "--workers", "4", "--cache-dir", cache, path]
            compare("cold", run(spock, cached, {}, limit, cwd))
            compare("warm", run(spock, cached, {}, limit, cwd))
        finally:
            shutil.rmtree(cache, ignore_errors=True)
    if ref.seconds <= opts.cover_max:
        if "cover" in opts.configs:
            base = run(spock, COVER + ["--workers", "4", path], {}, limit * 4, cwd)
            for name, (args, env) in COVER_CONFIGS.items():
                r = run(spock, args + [path], env, limit * 4, cwd)
                if base.timed_out != r.timed_out:
                    problems.append((name, "timed out in one run only"))
                elif not base.timed_out:
                    why = first_difference(base, r)
                    if why:
                        problems.append((name, why))
        if "cases" in opts.configs:
            dirs = []
            try:
                runs = [cases_dir(spock, path, w, limit * 4, cwd) for w in (4, 4, 1)]
                dirs = [d for _, d in runs]
                codes = {r.code for r, _ in runs}
                if len(codes) != 1:
                    problems.append(("cases", f"exit codes {sorted(map(str, codes))}"))
                else:
                    for (_, d), label in zip(runs[1:], ("again", "w1")):
                        why = same_tree(runs[0][1], d)
                        if why:
                            problems.append((f"cases-{label}", why))
            finally:
                for d in dirs:
                    shutil.rmtree(d, ignore_errors=True)
    return problems


def corpus(root):
    found = []
    for top in ("specs", "examples"):
        for d, _, fs in os.walk(os.path.join(root, top)):
            found += [os.path.relpath(os.path.join(d, f), root) for f in fs if f.endswith(".spock")]
    return sorted(found)


# The planted errors: name -> the configurations that must report it, and no others.
PLANTED = {
    "w1-distinct": {"w1"},
    "vm-trace": {"vm4", "vm1"},
    "again-order": {"again"},
    "warm-verdict": {"warm"},
    "cases-bytes": {"cases-again"},
    "cover-w1": {"cover-w1"},
    "seconds-only": set(),
}

PERTURB = r"""
import json, os, subprocess, sys
mode, real, args = sys.argv[1], sys.argv[2], sys.argv[3:]
counter = os.path.join(os.environ["PLANTED_DIR"], "runs")
n = int(open(counter).read()) if os.path.exists(counter) else 0
open(counter, "w").write(str(n + 1))
cached = "--cache-dir" in args
warm = cached and bool(os.listdir(args[args.index("--cache-dir") + 1]))
p = subprocess.run([real, *args], capture_output=True, text=True)
lines = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
vm, cover = os.environ.get("SPOCK_VM") == "1", "--cover" in args
w1 = "--workers" in args and args[args.index("--workers") + 1] == "1"
if mode == "w1-distinct" and w1 and not vm and not cover:
    lines[0]["distinct"] += 1
if mode == "vm-trace" and vm and not cover:
    lines[0]["trace"] = lines[0].get("trace", []) + [{"planted": True}]
if mode == "again-order" and not vm and not cover and not cached and not w1 \
        and args[args.index("--workers") + 1] == "4" and n == 1:
    lines.append(dict(lines[0], model="planted"))
if mode == "warm-verdict" and warm:
    lines[0]["outcome"] = {"kind": "planted"}
if mode == "cover-w1" and cover and w1 and "--cases" not in args:
    lines[0]["planted_witness"] = 1
if mode == "seconds-only":
    for l in lines:
        l["seconds"] = n * 1.5
if mode == "cases-bytes" and "--cases" in args:
    d = args[args.index("--cases") + 1]
    if os.path.exists(os.path.join(d, "goals.json")) and n % 3 == 1:
        with open(os.path.join(d, "goals.json"), "a") as f:
            f.write(" ")
sys.stdout.write("".join(json.dumps(l) + "\n" for l in lines) if lines else p.stdout)
sys.stderr.write(p.stderr)
sys.exit(p.returncode)
"""


def planted(spock, root, spec):
    opts = argparse.Namespace(configs=set(ALL), cover_max=10.0)
    failures = 0
    for mode, expect in PLANTED.items():
        with tempfile.TemporaryDirectory(prefix="det-planted-") as d:
            script = os.path.join(d, "perturb.py")
            open(script, "w").write(PERTURB)
            wrapper = os.path.join(d, "spock")
            open(wrapper, "w").write(f'#!/bin/sh\nexec {sys.executable} {script} {mode} {spock} "$@"\n')
            os.chmod(wrapper, 0o755)
            os.environ["PLANTED_DIR"] = d
            ref = run(wrapper, CHECK + ["--workers", "4", spec], {}, 60, root)
            found = {name for name, _ in check_file(wrapper, spec, ref, opts, root)}
        ok = found == expect
        failures += not ok
        print(f"{'ok  ' if ok else 'FAIL'} planted {mode}: reported by {sorted(found) or 'none'}, "
              f"expected {sorted(expect) or 'none'}")
    if failures:
        sys.exit(f"{failures} planted errors not reported as expected")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("spock")
    c.add_argument("--root", default="spock")
    c.add_argument("--max-reference", type=float, default=2.0)
    c.add_argument("--min-compared", type=int, default=120)
    c.add_argument("--only")
    c.add_argument("--every", type=int, default=1, help="check every Nth file of the corpus")
    c.add_argument("--configs", default=",".join(ALL))
    c.add_argument("--cover-max", type=float, default=1.0)
    c.add_argument("--jobs", type=int, default=1,
                   help="files checked at once; each spock run uses up to 4 workers")
    pl = sub.add_parser("planted")
    pl.add_argument("spock")
    pl.add_argument("--root", default="spock")
    pl.add_argument("--spec", default="specs/alternating_bit.spock")
    opts = ap.parse_args()
    if opts.cmd == "planted":
        return planted(os.path.abspath(opts.spock), opts.root, opts.spec)
    opts.configs = set(opts.configs.split(","))
    unknown = opts.configs - set(ALL)
    if unknown:
        sys.exit(f"unknown configurations {sorted(unknown)}; known: {ALL}")
    spock = os.path.abspath(opts.spock)
    files = [f for f in corpus(opts.root) if not opts.only or opts.only in f]
    # --every N: every Nth file of the sorted corpus (the pull-request subset; nightly runs all).
    files = files[::opts.every]

    skipped, crashed, compared, failed = [], [], [], {}
    started = time.monotonic()

    def one(path):
        ref = run(spock, CHECK + ["--workers", "4", path], {}, opts.max_reference, opts.root)
        if ref.timed_out:
            return path, "skipped", None
        if ref.code is not None and ref.code < 0 or ref.code in (101, 134, 137):
            return path, "crashed", ref.code
        return path, "compared", check_file(spock, path, ref, opts, opts.root)

    with concurrent.futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        for path, kind, detail in pool.map(one, files):
            if kind == "skipped":
                skipped.append(path)
            elif kind == "crashed":
                crashed.append((path, detail))
            else:
                compared.append(path)
                if detail:
                    failed[path] = detail
            if kind == "compared" and detail:
                for name, why in detail:
                    print(f"DIFFERS {path} [{name}]: {why}", flush=True)
            elif kind == "crashed":
                print(f"CRASHED {path}: reference run exit {detail}", flush=True)

    for path in skipped:
        print(f"skipped {path}: reference run over {opts.max_reference:g} s")
    print(f"configurations: {','.join(c for c in ALL if c in opts.configs)}")
    print(f"{len(files)} files: {len(compared)} compared, {len(failed)} differ, "
          f"{len(skipped)} skipped (slow), {len(crashed)} crashed; "
          f"{time.monotonic() - started:.0f} s")
    if failed or crashed:
        sys.exit(1)
    if len(compared) < opts.min_compared:
        sys.exit(f"only {len(compared)} files compared, fewer than --min-compared {opts.min_compared}")


if __name__ == "__main__":
    main()
