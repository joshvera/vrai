"""Tests of the census guard independent of Lean. Run python3 ci/test_property_census.py."""
import contextlib
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import elabdiff


class PropertyCensusTest(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)
        ledger = self.work / "expected"
        ledger.write_text("# fixture\na/b.spock m | x: holds, p: not modelled: past, q: not modelled: time\n")
        self.args = SimpleNamespace(pipeline="", ast="", spock="", work=self.work, props_expected=ledger)
        self.output = io.StringIO()

    def census(self, *names):
        row = dict(spec="src/a_b.json", model="m", ok=True, typed={"ok": True}, ignored=["properties"],
                   unmodelled=[dict(property=n, reason="past") for n in names])
        with patch.object(elabdiff, "census_lines", return_value=[row]), contextlib.redirect_stdout(self.output):
            elabdiff.census(self.args)

    def test_reports_each_property_once(self):
        self.census("q", "p")
        summary = json.loads((self.work / "census.json").read_text())["summary"]
        self.assertEqual(summary["properties_unmodelled"], 2)
        self.assertEqual(summary["models_with_unmodelled_properties"], 1)
        self.assertIn("WARNING: a_b__m p not modelled: past", self.output.getvalue())

    def test_new_stale_replaced_and_duplicate(self):
        for names in [("p", "q", "r"), ("q",), ("p", "r"), ("p", "p", "q")]:
            with self.subTest(names=names), self.assertRaisesRegex(SystemExit, "unmodelled properties differ"):
                self.census(*names)


if __name__ == "__main__":
    unittest.main()
