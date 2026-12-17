"""Private evaluator entry point. Only a frozen clean report and binaries are inputs.

Run on a fresh results directory per trial, with the candidate under test
named clean (the V2 harness convention). No patch or seal data is consumed.
An unsuccessful invocation is evidence to inspect, never automatic credit.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

from fixtures import FIXTURES, FOUR
from schedules import EXPECTED, OBLIGATIONS, PANELS, Json, require
from v1 import DRIVER, OUT, digest, save
from v2 import BINARY, exercise
from verify import equal

CANDIDATE = "f0207aa42deab92288467ddf76d595a1f44676e1"
REFERENCE = "b9711caf3367e047361e35808158530706270708de4ec2a133f1d00808ff1cac"


def evaluate(reference: Path) -> None:
    equal(os.environ["GITHUB_SHA"], CANDIDATE, "candidate")
    equal(digest(reference), REFERENCE, "reviewed normalized reference")
    baseline = json.loads(reference.read_text())
    equal(baseline["counts"], EXPECTED, "reference coverage")
    equal(len(baseline["inventory"]), 84, "reference inventory")
    equal(len(baseline["obligations"]), len(OBLIGATIONS), "reference obligations")
    require(BINARY.is_file() and DRIVER.is_file(), "missing binary")
    for panel, text in {**FIXTURES, **FOUR}.items():
        (OUT / f"{panel}.spock").write_text(text)
    results: list[Json] = []
    panels = list(PANELS)
    with (OUT / "evaluation.jsonl").open("x") as log:
        for seed in range(10000, 10256):
            panel = panels[seed % len(panels)]
            offered = "".join(map(str, sorted(PANELS[panel].columns)))
            folder = OUT / f"evaluation-{seed}"
            row: Json = {"seed": seed, "panel": panel}
            try:
                actual = exercise(panel, offered, folder, seed)
                equal(actual, baseline["inventory"][panel + "-" + actual["order"]], "clean replay")
                row.update(status="match", order=actual["order"])
            except (ValueError, KeyError, IndexError, OSError, subprocess.SubprocessError) as exc:
                # Preserve any partial session. Never infer a semantic rejection
                # from an exception or stop before the remaining seeds run.
                row.update(status="unresolved", error=type(exc).__name__, detail=str(exc))
            print(json.dumps(row), file=log, flush=True)
            results.append(row)
    matches = sum(row["status"] == "match" for row in results)
    save(OUT / "evaluation.json", {"attempted": len(results), "matched": matches,
                                   "unresolved": len(results) - matches})
    equal(matches, 256, "evaluation seeds requiring no further diagnosis")


if __name__ == "__main__":
    evaluate(Path(sys.argv[1]))
