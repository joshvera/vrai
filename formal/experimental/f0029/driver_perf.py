"""Paired local smoke measure of ordinary, uncached Rust checking."""

from itertools import permutations
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import time

from finite_cases import SPECS


def timed(binary: Path, source: str, model: str) -> tuple[dict, float]:
    started = time.monotonic()
    p = subprocess.run([binary, "check", "--no-cache", source, "--model", model, "--json"],
                       check=True, capture_output=True, cwd=SPECS)
    return json.loads(p.stdout), time.monotonic() - started


def compare(binaries: list[Path]) -> None:
    if len(binaries) != 3 or len(set(binaries)) != 3:
        raise ValueError("expected the baseline, ordinary build and feature build")
    for source, model in [("simple.spock", "five"), ("kvstore.spock", "three_keys")]:
        results = {b: [] for b in binaries}
        for b in binaries:
            timed(b, source, model)
        expected = None
        for order in list(permutations(binaries)) * 3:
            for b in order:
                r, wall = timed(b, source, model)
                key = [r[k] for k in ["model", "distinct", "generated", "depth", "outcome"]]
                if expected is None:
                    expected = key
                if key != expected or r["outcome"]["kind"] != "ok" or r["model"] != model:
                    raise ValueError(f"{b} {source}/{model}: expected a matching success {expected}, got {key}")
                results[b].append((r["seconds"], wall))
        print(source, expected, flush=True)
        for binary, samples in results.items():
            print(binary, len(samples), "median engine and wall (ms)",
                  [round(1000 * median(values), 3) for values in zip(*samples)])


if __name__ == "__main__":
    compare([Path(p).resolve() for p in sys.argv[1:]])
