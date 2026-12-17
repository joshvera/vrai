from collections import Counter, defaultdict
from pathlib import Path
import json

results = defaultdict(list)
groups = Counter()
for path in sorted(Path("raw").glob("impact-*/impact.jsonl")):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    if len(rows) != 294 or len({r["model"] for r in rows}) != len(rows):
        raise ValueError(path)
    print(path.parent.name, Counter(r["result"] for r in rows),
          "COI applied", sum("Some" in r["fix"].get("projection", "") for r in rows),
          "POR candidates", sum(bool(r["fix"]["por"]) for r in rows))
    for r in rows:
        key = r["mode"] + "-" + r["backend"]
        groups[key] += 1
        a, b = r["main"], r["fix"]
        if r["result"] not in ("equal", "incomplete", "refused"):
            print("CHANGE", json.dumps(r))
        if r["result"] != "equal" or a.get("sum") or a.get("min"):
            results[r["model"]].append((key, r["result"], a.get("sum"), a.get("min"),
                                        a.get("distinct"), b.get("distinct"),
                                        a.get("verdict"), b.get("verdict")))
if len(groups) != 6 or set(groups.values()) != {294}:
    raise ValueError(groups)
for model, rows in sorted(results.items()):
    print(model, "sum/min", rows[0][2:4], dict(Counter(r[1] for r in rows)))
    if any(r[2] or r[3] for r in rows):
        print("ARITH", model, rows)
