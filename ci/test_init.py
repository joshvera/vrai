"""Run from the repository root with the verdicts workflow's binaries."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import elabdiff as diff

PIPELINE = os.getenv("PIPELINE", "formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path(os.getenv("SPOCK_BIN_DIR", "spock/target/release"))
EMPTY = "empty via_spec excluded temporal".split()
UNSAFE = "violated invalid broken contradiction false_only".split()
SAFE = "base partial_init zero only".split()


class Initialization(unittest.TestCase):
    def test_sources(self):
        with tempfile.TemporaryDirectory() as work:
            ast = Path(work) / "src"
            files = ["../ci/init/roots.spock", "../ci/init/zero.spock"]
            self.assertCountEqual(diff.dump_graphs(BIN / "examples/ast_dump", ast, files, "spock"), files)
            result = subprocess.run([sys.executable, "ci/elabdiff.py", "verdicts", PIPELINE,
                                     ast, BIN / "spock", work, "--timeout", "120", "--jobs", "4",
                                     "--min-agree", str(len(SAFE + UNSAFE))])
            rows = json.loads((Path(work) / "verdicts.json").read_text())["models"]
            self.assertCountEqual([r["model"] for r in rows], EMPTY + UNSAFE + SAFE)
            for row in rows:
                m = row["model"]
                with self.subTest(model=m):
                    self.assertEqual(row["lean"]["verdict"],
                                     "empty_init" if m in EMPTY else "unsafe" if m in UNSAFE else "safe")
                    self.assertEqual(row["class"], "empty_init" if m in EMPTY else "agree")
                    if m in EMPTY:
                        self.assertEqual(row["plain"]["generated"], 2 if m == "excluded" else 0)
                    if m in SAFE:
                        self.assertTrue(row["counts_compared"])
            self.assertEqual(result.returncode, 0)
            graph = ast / (diff.stem(files[0]) + ".json")
            props = subprocess.run([PIPELINE, "props", graph, "temporal"], capture_output=True, text=True)
            self.assertEqual(props.returncode, 1)
            prop, = json.loads(props.stdout)["properties"]
            self.assertEqual(prop["verdict"], "not shown")

    def test_disagreements(self):
        error = dict(kind="error", cause="internal", message="no initial state was generated")
        cases = [
            ("safe", error, "disagree"),
            ("empty_init", dict(kind="ok"), "disagree"),
            ("empty_init", dict(error, message="other"), "disagree"),
            ("empty_init", {}, "disagree"),
            ("empty_init", None, "spock_timeout"),
            ("missing", error, "lean_unknown"),
        ]
        for verdict, outcome, expected in cases:
            report = dict(outcome=outcome, distinct=0, generated=0, depth=0) if outcome else outcome
            line = dict(model="m", verdict=verdict) if verdict != "missing" else dict(verdict="empty_init")
            lean = subprocess.CompletedProcess([], 0, json.dumps(line))
            with self.subTest(outcome=outcome), tempfile.TemporaryDirectory() as work, \
                    patch.object(diff, "census_lines", return_value=[dict(spec="s", model="m", ok=True)]), \
                    patch.object(diff, "run", return_value=lean), \
                    patch.object(diff, "spock_report", return_value=report), \
                    patch.object(sys, "argv", ["diff", "verdicts", "p", work, "s", work, "--min-agree", "1"]):
                with self.assertRaises(SystemExit) as exit_code:
                    diff.main()
                self.assertEqual(exit_code.exception.code, 1)
                row, = json.loads((Path(work) / "verdicts.json").read_text())["models"]
                self.assertEqual(row["class"], expected)


if __name__ == "__main__":
    unittest.main()
