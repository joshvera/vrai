"""Compare #479's one-level bridge with exhaustive search on its symmetric pair."""
from collections import deque
import json
import os
from pathlib import Path
import subprocess

from fixtures import FIXTURES
from v1 import build
from verify import equal


def exhaustive(limit):
    # Enumerate both tags for both parents. All further steps stay in kind 2,
    # so the first level already exposes every reachable invariant failure.
    seen = {(kind, tag) for kind in range(2) for tag in range(2)}
    queue = deque((state, 0) for state in seen)
    while queue:
        (kind, tag), depth = queue.popleft()
        if kind >= limit:
            return ("State::valid", depth)
        child = (2, tag if kind == 0 else 1 - tag)
        if child not in seen:
            seen.add(child)
            queue.append((child, depth + 1))
    return None


def compare(binary, panel, limit, order):
    fixture = Path(panel + ".spock").resolve()
    fixture.write_text(FIXTURES[panel])
    result = subprocess.run(
        [binary, "--ignored", "--exact", "search::keep_bridge::serve", "--nocapture"],
        input="\n".join(["begin", *order, "finish", "inspect", ""]),
        env={**os.environ, "KEEP_FIXTURE": str(fixture), "KEEP_PANEL": panel},
        check=True, text=True, stdout=subprocess.PIPE, timeout=30,
    )
    start, first, second, finish, inspect = [
        json.loads(line[5:]) for line in result.stdout.splitlines() if line.startswith("KEEP ")
    ]
    equal(start["group"], [["Tag", [[1, 0]]]], "swap enabled")
    equal([first["lookup"], second["lookup"]], [[2, 0], [2, 0]], "one orbit")
    equal(inspect, finish["barrier"], "stable publication")
    equal(len(inspect["rows"]), 1, "one representative")
    problem = finish["problem"]
    actual = None if problem is None else (problem["name"], len(problem["trace"]) - 1)
    equal(actual, exhaustive(limit), f"{panel} {order}")
    print(panel, order, "agrees with exhaustive search", actual)


if __name__ == "__main__":
    Path("results").mkdir()
    binary = build(Path("spock").resolve(), "bridge")
    for panel, limit in [("BothGood", 3), ("BothBad", 2)]:
        for order in [("Three", "Nine"), ("Nine", "Three")]:
            compare(binary, panel, limit, order)
