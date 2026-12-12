"""Regression tests for the lowercheck ledgers. Run python3 ci/test_lowercheck.py."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import lowercheck


class CoverageTest(unittest.TestCase):
    def run_gate(self, models, only=None):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "proved").write_text("x__good\n")
            (root / "expected").write_text("x__bad | lift_refused\n")
            for model in ("good", "bad"):
                (root / f"x__{model}.json").touch()
            args = ["lowercheck", "pipeline", "graphs", d, str(root / "out"),
                    "--expected", str(root / "expected"), "--proved", str(root / "proved")]
            if only:
                args.extend(["--only", only])

            def pipeline(cmd, **kwargs):
                if cmd[1] == "trcensus":
                    rows = [dict(spec="x.spock", model=m, ok=True) for m in models]
                    return subprocess.CompletedProcess(cmd, 0, "\n".join(map(json.dumps, rows)))
                if cmd[4] == "bad":
                    return subprocess.CompletedProcess(cmd, 3, '{"lift":"refused","proved":{"checked":false}}')
                return subprocess.CompletedProcess(cmd, 0, '{"ok":true,"proved":{"checked":true}}')

            with patch.object(sys, "argv", args), patch.object(subprocess, "run", pipeline), redirect_stdout(StringIO()):
                try:
                    lowercheck.main()
                except SystemExit as e:
                    return e.code
                return 0

    def test_incomplete(self):
        for models in ([], ["good"], ["bad"], ["good", "bad", "missing_ir"]):
            with self.subTest(models=models):
                self.assertNotEqual(self.run_gate(models), 0)

    def test_full_and_filtered(self):
        self.assertEqual(self.run_gate(["good", "bad"]), 0)
        self.assertEqual(self.run_gate(["good", "bad"], only="good"), 0)
        self.assertNotEqual(self.run_gate(["good", "bad"], only="absent"), 0)


if __name__ == "__main__":
    unittest.main()
