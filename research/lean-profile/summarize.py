"""Summarize a stamped `lake build` log with Lean's profiler on (see lean-profile.yml).

Prints module wall times, profiler categories summed over modules, the slowest source
positions (declarations) and the time per tactic."""
import re, sys
from collections import defaultdict

UNIT = {"s": 1.0, "ms": 1e-3, "us": 1e-6, "μs": 1e-6, "ns": 1e-9}
BUILT = re.compile(r"\[\d+/\d+\] (?:Built|Building|Replayed) (\S+)(?: \(([\d.]+)(ms|s|min)\))?")
POS = re.compile(r"info: (\S+?\.lean):(\d+):\d+: (.*)")
TOOK = re.compile(r"^(.*?) took ([\d.]+)(s|ms|us|μs|ns)$")
CUM = re.compile(r"^\t(.+?) ([\d.]+)(s|ms|us|μs|ns)$")


def secs(v, u):
    return float(v) * (60 if u == "min" else UNIT[u])


def main(path):
    modules, cats, pos, tactics = {}, defaultdict(float), defaultdict(float), defaultdict(float)
    poscat = defaultdict(lambda: defaultdict(float))
    where = None
    for raw in open(path, encoding="utf-8", errors="replace"):
        line = raw.rstrip("\n")
        line = re.sub(r"^ *[\d.]+ ", "", line, count=1)
        if m := BUILT.search(line):
            modules[m.group(1)] = secs(m.group(2), m.group(3)) if m.group(2) else 0.0; where = None; continue
        if m := POS.match(line):
            where = f"{m.group(1)}:{m.group(2)}"; line = m.group(3)
        elif line.startswith("info: stderr:"):
            where = None; continue
        if m := CUM.match(line):
            cats[m.group(1)] += secs(m.group(2), m.group(3)); continue
        if where and (m := TOOK.match(line.strip())):
            what, t = m.group(1), secs(m.group(2), m.group(3))
            pos[where] += t; poscat[where][what.split(" of ")[0]] += t
            if what.startswith("tactic execution of "):
                tactics[what[len("tactic execution of "):]] += t
    total = sum(modules.values())
    print(f"modules built: {len(modules)}, summed module wall: {total/60:.1f} min")
    print("\n== slowest modules (wall s)")
    for k, v in sorted(modules.items(), key=lambda kv: -kv[1])[:40]:
        print(f"{v:9.1f}  {k}")
    print("\n== profiler categories, summed over modules (s)")
    for k, v in sorted(cats.items(), key=lambda kv: -kv[1])[:25]:
        print(f"{v:9.1f}  {100*v/max(sum(cats.values()),1e-9):5.1f}%  {k}")
    print("\n== time per tactic, over events >= 50 ms (s)")
    for k, v in sorted(tactics.items(), key=lambda kv: -kv[1])[:25]:
        print(f"{v:9.1f}  {k}")
    print("\n== slowest source positions (s), with their largest categories")
    for k, v in sorted(pos.items(), key=lambda kv: -kv[1])[:60]:
        top = sorted(poscat[k].items(), key=lambda kv: -kv[1])[:3]
        print(f"{v:9.1f}  {k}  " + ", ".join(f"{c} {t:.1f}" for c, t in top))


if __name__ == "__main__":
    main(sys.argv[1])
