"""Run the F0020 driver with a stand-in for the compiled Lean executable."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class LowercheckTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pipeline = self.root / "pipeline"
        # Replay trcensus rows from the graph fixture and lowercheck results from the IR.
        self.pipeline.write_text("""#!/usr/bin/env python3
import sys
from pathlib import Path
command, graphs, *args = sys.argv[1:]
if command == "trcensus":
    print(Path(graphs).read_text())
elif command == "lowercheck":
    spec, model, ir = args
    print(Path(ir).read_text())
    sys.exit(3 if model == "refused" else 0)
""")
        self.pipeline.chmod(0o755)
        self.graphs = self.root / "graphs.jsonl"
        self.ir = self.root / "ir"
        self.ir.mkdir()
        self.out = self.root / "out.json"
        self.expected = self.root / "expected"
        self.expected.write_text("specs_demo__refused | lift_refused\n")
        self.proved = self.root / "proved"
        self.proved.write_text("specs_demo__proved\n")
        self.write_graphs("proved", "refused")
        (self.ir / "specs_demo__proved.json").write_text('{"ok":true,"proved":{"checked":true}}')
        (self.ir / "specs_demo__refused.json").write_text('{"lift":"unsupported","proved":{"checked":false}}')

    def write_graphs(self, *models):
        self.graphs.write_text("\n".join(
            json.dumps(dict(spec="specs/demo.spock", model=m, ok=True)) for m in models))

    def check(self, *flags):
        return subprocess.run(
            [sys.executable, "ci/lowercheck.py", self.pipeline, self.graphs, self.ir, self.out,
             "--expected", self.expected, "--proved", self.proved, *flags],
            capture_output=True, text=True)

    def assert_missing(self, model, reason):
        result = self.check()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("specs_demo__" + model, result.stdout)
        self.assertIn(reason, result.stdout)
        subset = self.check("--subset")
        self.assertEqual(subset.returncode, 0, subset.stdout + subset.stderr)
        self.assertIn("subset", subset.stdout.lower())
        report = json.loads(self.out.read_text())
        self.assertTrue(report["subset"])
        self.assertEqual(len(report["models"]), 1)

    def test_complete_run(self):
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(self.out.read_text())["summary"], {"match": 1, "lift_refused": 1})

    def test_missing_proved_ir(self):
        (self.ir / "specs_demo__proved.json").unlink()
        self.assert_missing("proved", "IR")

    def test_missing_expected_ir(self):
        (self.ir / "specs_demo__refused.json").unlink()
        self.assert_missing("refused", "IR")

    def test_missing_proved_graph(self):
        self.write_graphs("refused")
        self.assert_missing("proved", "graph")

    def test_missing_expected_graph(self):
        self.write_graphs("proved")
        self.assert_missing("refused", "graph")

    def test_missing_graph_file(self):
        self.graphs.unlink()
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("trcensus failed", result.stderr)
        self.assertIn("specs_demo__proved", result.stdout)
        self.assertIn("specs_demo__refused", result.stdout)

    def test_only_requires_subset(self):
        result = self.check("--only", "proved")
        self.assertEqual(result.returncode, 2)
        self.assertIn("--subset", result.stderr)

    def test_missing_unlisted_ir(self):
        self.write_graphs("proved", "refused", "extra")
        result = self.check()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("specs_demo__extra", result.stdout)

    def test_subset_still_checks_results(self):
        self.proved.write_text("")
        result = self.check("--subset", "--only", "proved")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("specs_demo__proved", result.stdout)


if __name__ == "__main__":
    unittest.main()
