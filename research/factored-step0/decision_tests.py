"""Feed synthetic measurements through the hosted panel's real reporting path."""

import os
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import baseline as b


def exercise(order="normal", rss=40, factor=1.25, cache=1, family="dual", worker_mode="1") -> str:
    panel = b.cases()
    small = next(i for i, c in enumerate(panel) if (c.family, c.n) == ("dual", 800))
    big = next(i for i, c in enumerate(panel) if (c.family, c.n) == ("dual", 1200))
    if order == "wrong-model":
        panel[big] = replace(panel[big], model="dual_20")
    if order == "reverse":
        panel.reverse()
    if order == "swap":
        panel[small], panel[big] = panel[big], panel[small]
    if order == "substitute":
        panel[big] = replace(panel[big], n=1201)
    if order == "duplicate":
        panel[big] = replace(panel[small], path=panel[big].path)
    lookup = {c.path: c for c in panel}

    labels = set()

    def sample(label: str, path: Path, model: str, worker: str) -> tuple[dict, dict]:
        labels.add(label)
        c = lookup[path]
        large = worker == worker_mode and c.family == family and c.n == {"dual": 1200, "phase": 9}[family]
        # Other small sizes deliberately differ from the registered references
        # (dual 200, phase 7) and floors (dual 8, phase 3).
        base = 1.0 if (c.family, c.n) in {("dual", 200), ("phase", 7)} else 2.0
        floor = 10 if (c.family, c.n) in {("dual", 8), ("phase", 3)} else 16
        wall = c.distinct * (factor if large else base)
        report = dict(
            distinct=c.distinct,
            generated=c.initial + (c.successors or 1),
            distinct_by_depth=[c.initial],
            depth=1,
            seen_set="packed",
        )
        return report, dict(wall=wall, rss_mb=rss if large else floor)

    with (
        patch.object(b, "cases", return_value=panel),
        patch.object(b, "run", side_effect=sample),
        patch.object(b, "l3_bytes", return_value=cache),
    ):
        b.measure()
    if len(labels) != 48 * 8:
        raise ValueError(("wrong sample coverage", len(labels)))
    return (
        (b.OUT / "summary.md")
        .read_text()
        .splitlines()[-1]
        .removesuffix(". Cache attribution is provisional. No exactness win.")
    )


def main() -> None:
    go, stop = "continue to S experiment", "stop S"
    checks = [
        ("threshold", {}, go),
        ("largest", dict(order="swap", factor=1.5), go),
        ("reverse", dict(order="reverse", factor=1.5), go),
        ("substitute", dict(order="substitute"), "unregistered point"),
        ("duplicate", dict(order="duplicate"), "duplicate artifact label"),
        ("below RSS", dict(rss=39.99, factor=1.5), stop),
        ("below time", dict(factor=1.2499), stop),
        ("equal L3", dict(cache=536870912, factor=1.5), stop),
        ("no L3", dict(cache=None, factor=1.5), "inconclusive, L3 unavailable"),
        ("no signal", dict(cache=None, rss=39), stop),
        ("branching only", dict(family="phase", factor=1.25), stop),
        ("phase", dict(family="phase", factor=2), go),
        ("default only", dict(worker_mode="default", factor=2), stop),
        ("model", dict(order="wrong-model"), "wrong model"),
    ]
    failures = []
    for name, args, expected in checks:
        try:
            actual = exercise(**args)
        except b.Rejected as error:
            actual = error.args[0][0]
            print(name, error)
        print(name, actual)
        if expected != actual:
            failures.append((name, expected, actual))
    if failures or not checks:
        raise ValueError(failures)


if __name__ == "__main__":
    with (
        TemporaryDirectory() as tmp,
        patch.object(os, "sched_getaffinity", return_value={0, 1}, create=True),
    ):
        b.FULL = True
        b.OUT = Path(tmp)
        main()
