"""Binary-free checks of verdict comparison for Gate discovery."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import elabdiff as diff


class Initialization(unittest.TestCase):
    def compare(self, verdict, plain, vm, reduce, floor=0):
        outcomes = {"plain": plain, "vm": vm, "reduce": reduce}

        def report(binary, cwd, spec, model, flags, timeout, env):
            mode = "vm" if env.get("SPOCK_VM") else "reduce" if "--reduce" in flags else "plain"
            outcome = outcomes[mode]
            return dict(outcome=outcome, distinct=0, generated=0, depth=0) if outcome else outcome

        line = dict(model="m", verdict=verdict, distinct=0, generated=0, depth=0)
        if verdict == "missing":
            line = dict(verdict="empty_init")
        lean = subprocess.CompletedProcess([], int(line["verdict"] == "empty_init"), json.dumps(line))
        with tempfile.TemporaryDirectory() as work, \
                patch.object(diff, "census_lines", return_value=[dict(spec="s", model="m", ok=True)]), \
                patch.object(diff, "run", return_value=lean), \
                patch.object(diff, "spock_report", side_effect=report), \
                patch.object(sys, "argv", ["diff", "verdicts", "p", work, "s", work, "--min-agree", str(floor)]):
            code = 0
            try:
                diff.main()
            except SystemExit as e:
                code = e.code
            result = json.loads((Path(work) / "verdicts.json").read_text())
            row, = result["models"]
            return code, row, result["summary"]

    def test_disagreements(self):
        error = dict(kind="error", cause="internal", message="no initial state was generated")
        ok = dict(kind="ok")
        for verdict, reports in [
            ("safe", (error, None, ok)),
            ("empty_init", (error, None, ok)),
            ("empty_init", (None, dict(error, message="other"), error)),
            ("empty_init", (error, {}, None)),
            ("safe", (error, error, error)),
            ("empty_init", (ok, ok, ok)),
        ]:
            with self.subTest(verdict=verdict, reports=reports):
                code, row, summary = self.compare(verdict, *reports)
                self.assertEqual(row["class"], "disagree")
                self.assertEqual(code, 1)
                self.assertEqual(summary["disagree"], 1)
                modes = ("plain", "vm", "reduce")
                timeouts = [mode for mode, report in zip(modes, reports) if report is None]
                if timeouts:
                    self.assertEqual(row["timeouts"], timeouts)
                    self.assertEqual(summary["spock_timeout"], 1)

    def test_timeout_without_disagreement_is_not_agreement(self):
        ok = dict(kind="ok")
        code, row, summary = self.compare("safe", ok, None, ok)
        self.assertEqual(code, 0)
        self.assertEqual(row["class"], "spock_timeout")
        self.assertEqual(row["timeouts"], ["vm"])
        self.assertEqual(row["plain"]["outcome"], ok)
        self.assertEqual(summary["agree"], 0)
        self.assertEqual(summary["spock_timeout"], 1)

    def test_missing_model_cannot_meet_agreement_floor(self):
        code, row, _ = self.compare("missing", None, None, None, floor=1)
        self.assertEqual(code, 1)
        self.assertEqual(row["class"], "lean_unknown")


if __name__ == "__main__":
    unittest.main()
