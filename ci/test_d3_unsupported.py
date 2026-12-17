"""Replay D3's pre-search refusals from run 49936302366 without rebuilding Spock."""
from contextlib import chdir, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import initial_discovery as d3


HERE = Path(__file__).resolve().parent
# One original stdout per model. All four invocations emitted the same bytes.
REPORTS = [json.loads(line) for line in
           (HERE / "fixtures/d3_unsupported.jsonl").read_text().splitlines()]


def normalized(row: dict) -> dict:
    report = row.copy()
    del report["seconds"]
    return report


def replay(binary: Path, spec: str, model: str, vm: bool, output: Path) -> tuple[int, dict]:
    """Use the archived per-engine, per-binary result if supplied, else the frozen sample."""
    if archive := os.environ.get("D3_ARCHIVE"):
        backend = "vm1" if vm else "jit4"
        report, = Path(archive).glob(
            f"d3-{backend}-?-49936302366-1/{backend}/{binary.name}/{spec}/{model}.jsonl")
        return int(report.with_suffix(".exit").read_text()), normalized(json.loads(report.read_text()))
    row, = (r for r in REPORTS if (r["spec"], r["model"]) == (spec, model))
    return 150, normalized(row)


class Unsupported(unittest.TestCase):
    def test_six_refusals_earn_no_matches(self):
        cases = [(row["spec"], row["model"]) for row in REPORTS]
        self.assertEqual(len(set(cases)), 6)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before, after = root / "before", root / "after"
            before.touch()
            after.touch()
            for engine in ("jit4", "vm1"):
                # Replay the external binary boundary on just the six cases.
                log = StringIO()
                with (patch.object(d3, "shard_cases", return_value={"additional": cases}),
                      patch.object(d3, "check", replay), redirect_stdout(log)):
                    result = d3.main(before, after, root, engine, 0)
                self.assertEqual(result, 0, log.getvalue())
                summary = json.loads((root / "summary.json").read_text())
                self.assertEqual(summary["backend"], engine)
                self.assertEqual(summary["totals"]["additional"], {"excluded": 6})
                self.assertCountEqual(summary["excluded"], [
                    dict(spec=r["spec"], model=r["model"], message=r["outcome"]["message"])
                    for r in REPORTS])
        if archive := os.environ.get("D3_ARCHIVE"):
            self.check_archived_shards(Path(archive))

    def check_archived_shards(self, archive: Path):
        # Pin the 293-model experiment in its replay only. The repository-wide
        # regression suite must allow unrelated additions to the live corpus.
        with chdir(HERE.parent / "spock"):
            shards = [d3.shard_cases(i) for i in (0, 1)]
        for i, shard in enumerate(shards):
            for backend in ("jit4", "vm1"):
                folder = archive / f"d3-{backend}-{i}-49936302366-1"
                expected = json.loads((folder / "inventory.json").read_text())
                if i == 0:
                    expected["additional"].append(["specs/history_read_index.spock", "flat"])
                self.assertEqual(json.loads(json.dumps(shard)), expected)

    def test_identical_wrong_diagnostics_and_stale_exclusions_fail(self):
        row = normalized(REPORTS[0])
        spec, model = row["spec"], row["model"]
        for change in [
            {"model": "other"}, {"spec": "other.spock"}, {"version": 2},
            {"outcome": dict(row["outcome"], message="unsupported generic functions")},
            {"outcome": dict(row["outcome"], location=None)},
            {"distinct": 1}, {"generated": False}, {"trace": [{}]}, {"passed": True},
        ]:
            reply = (150, dict(row, **change))
            with self.subTest(change=change), self.assertRaises(ValueError):
                d3.compare(spec, model, reply, reply)
        ok = (0, dict(row, outcome={"kind": "ok"}, passed=True, distinct=1, generated=1))
        for left, right in [(ok, ok), ((150, row), ok), (ok, (150, row)), ((20, row), (20, row)),
                            ((150, row), (150, dict(row, depth=1)))]:
            with self.assertRaises(ValueError):
                d3.compare(spec, model, left, right)

    def test_no_file_or_diagnostic_wide_exception(self):
        row = normalized(REPORTS[0])
        for spec, model in [(row["spec"], "other"), ("other.spock", row["model"])]:
            reply = (150, dict(row, spec=spec, model=model))
            with self.assertRaises(ValueError):
                d3.compare(spec, model, reply, reply)
            ok = (0, dict(reply[1], outcome={"kind": "ok"}, passed=True, distinct=1, generated=1))
            self.assertIsNone(d3.compare(spec, model, ok, ok))
        library = (150, dict(row, spec="examples/effects/ring_spec.spock", model=None,
                             outcome={"kind": "error", "message": "this file has no model"}))
        self.assertIsNone(d3.compare(library[1]["spec"], "", library, library))
