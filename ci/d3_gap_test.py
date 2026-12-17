import json
from pathlib import Path
import tempfile
import unittest

from d3_gap import compare


class GapComparison(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        golden = Path(__file__).resolve().parents[1] / "spock/crates/spock/tests/golden/budget_stop.json"
        self.row = json.loads(golden.read_text())["report"]
        self.args = self.folder, self.row["spec"], self.row["model"], 5
        for seconds, side in enumerate(("base", "head"), 1):
            path = self.folder / side
            path.mkdir()
            (path / "rss_kib").write_text("100")
            (path / "run.json").write_text('{"exit":20}')
            (path / "report.json").write_text(json.dumps(dict(self.row, seconds=seconds)))
        self.head = self.folder / "head/report.json"

    def test_only_the_requested_budget_stop_matches(self):
        self.assertEqual(compare(*self.args), "bounded match")
        for bound in (None, 4, 6):
            with self.assertRaises(ValueError):
                compare(*self.args[:-1], bound)

    def test_empty_missing_or_failed_results_cannot_match(self):
        self.head.write_text("")
        with self.assertRaises(ValueError):
            compare(*self.args)
        self.head.unlink()
        with self.assertRaises(FileNotFoundError):
            compare(*self.args)
        for side in ("base", "head"):
            path = self.folder / side
            (path / "run.json").write_text('{"exit":150}')
            (path / "report.json").write_text(json.dumps(dict(self.row, seconds=1)))
        with self.assertRaises(ValueError):
            compare(*self.args)

    def test_counts_and_nested_trace_fields_are_compared(self):
        for change in ({"generated": 7}, {"trace": [{"seconds": 1}]}):
            self.head.write_text(json.dumps(dict(self.row, seconds=1, **change)))
            self.assertEqual(compare(*self.args), "mismatch")
