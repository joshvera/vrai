from collections import defaultdict
from pathlib import Path
import json

results = defaultdict(dict)
for path in sorted(Path("raw").glob("impact-*/impact.jsonl")):
    for line in path.read_text().splitlines():
        row = json.loads(line)
        a, b = row["main"], row["fix"]
        results[row["model"]][path.parent.name] = (
            row["result"], a["levels"][-1:], a.get("verdict"), a.get("distinct"),
            a.get("projection"), len(a["por"]))
        if row["result"] not in ("equal", "prefix", "refused"):
            print("CHECK", row["model"], path.parent.name, row["result"],
                  b["levels"][-1:], a.get("exit"), b.get("exit"), b.get("verdict"))
if len(results) != 294 or any(len(rows) != 6 for rows in results.values()):
    raise ValueError("coverage")
from collections import Counter
print(Counter(item[0] for rows in results.values() for item in rows.values()))
for model, rows in sorted(results.items()):
    if any("Some(" in str(item[4]) or item[0] not in ("equal", "refused") for item in rows.values()):
        print("RESULT", model, list(rows.values())[0] if len(set(map(str, rows.values()))) == 1 else rows)
