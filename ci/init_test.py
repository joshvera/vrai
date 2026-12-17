"""Run from the repository root with the verdicts workflow's binaries."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import elabdiff as diff

PIPELINE = os.getenv("PIPELINE", "formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path(os.getenv("SPOCK_BIN_DIR", "spock/target/release"))
EMPTY = "empty via_spec excluded temporal imported_empty aliased_empty".split()
EMPTY += ["expected_empty", "expected_excluded", "unchecked_empty"]
UNSAFE = "violated invalid broken contradiction false_only unexpected_assumption unexpected_error".split()
SAFE = "base partial_init zero only imported_running aliased_running unexpected_root".split()


class Initialization(unittest.TestCase):
    def test_no_states_is_reserved_for_assumptions(self):
        # elabdiff normalizes no_states to safe/unsafe. Inspect the original
        # verdict so a stateful refusal cannot be mistaken for an assumption.
        with tempfile.TemporaryDirectory() as work:
            spec = "../ci/init/roots.spock"
            diff.dump_graphs(BIN / "examples/ast_dump", Path(work), [spec], "spock")
            graph = Path(work) / (diff.stem(spec) + ".json")
            markers = {row["model"]: row["assumptions_only"]
                       for row in diff.census_lines(PIPELINE, work, "spock") if row["ok"]}
            for model, expected in [
                ("empty", ("empty_init", 150, None)),
                ("excluded", ("empty_init", 150, None)),
                ("only", ("no_states", 0, True)),
                ("false_only", ("no_states", 0, False)),
            ]:
                with self.subTest(model=model):
                    result = diff.run([PIPELINE, "verdict", graph, model], timeout=120)
                    line = diff.last_json(result)
                    self.assertEqual(line["model"], model)
                    self.assertIs(markers[model], expected[0] == "no_states")
                    self.assertEqual((line["verdict"], result.returncode, line.get("assumptions")),
                                     expected)

    def test_filtered_initial_states(self):
        # Both generate 0 and 1. Only the constraint differs. Check process status
        # as well as the verdict so a JSON error with a successful exit cannot pass.
        with tempfile.TemporaryDirectory() as work:
            spec = "../ci/init/roots.spock"
            diff.dump_graphs(BIN / "examples/ast_dump", Path(work), [spec], "spock")
            graph = Path(work) / (diff.stem(spec) + ".json")
            for model, verdict, rust_exit, lean_exit in [
                ("excluded", "empty_init", 150, 150),
                ("partial_init", "safe", 0, 0),
            ]:
                with self.subTest(model=model):
                    rust = diff.run([BIN / "spock", "check", "--json", "--no-cache",
                                     "--model", model, "ci/init/roots.spock"], timeout=120)
                    lean = diff.run([PIPELINE, "verdict", graph, model], timeout=120)
                    report = diff.last_json(rust)
                    self.assertEqual(report["model"], model)
                    self.assertEqual(diff.spock_class(report), verdict)
                    self.assertEqual(rust.returncode, rust_exit, rust.stdout)
                    self.assertEqual(diff.last_json(lean)["verdict"], verdict)
                    self.assertEqual(lean.returncode, lean_exit, lean.stdout)

    def test_expected_empty_init_preserves_the_raw_verdict(self):
        with tempfile.TemporaryDirectory() as work:
            spec = "../ci/init/roots.spock"
            diff.dump_graphs(BIN / "examples/ast_dump", Path(work), [spec], "spock")
            graph = Path(work) / (diff.stem(spec) + ".json")
            for model, verdict, graded_exit, raw_exit in [
                ("expected_empty", "empty_init", 0, 150),
                ("expected_excluded", "empty_init", 0, 150),
                ("unchecked_empty", "empty_init", 150, 150),
                ("unexpected_root", "safe", 1, 0),
                ("unexpected_assumption", "unsafe", 1, 10),
                ("unexpected_error", "unsafe", 150, 150),
            ]:
                with self.subTest(model=model):
                    lean = diff.run([PIPELINE, "verdict", graph, model], timeout=120)
                    line = diff.last_json(lean)
                    self.assertEqual((line["model"], line["verdict"]), (model, verdict))
                    self.assertEqual(lean.returncode, 150 if verdict == "empty_init" else 0)
                    self.assertIn("expect", line["ignored"])
                    for raw in (False, True):
                        cmd = [BIN / "spock", "check", "--no-cache", "--json", "--model", model]
                        if raw:
                            cmd.append("--ignore-expect")
                        rust = diff.run([*cmd, "ci/init/roots.spock"], timeout=120)
                        report = diff.last_json(rust)
                        self.assertEqual(rust.returncode, raw_exit if raw else graded_exit, report)
                        self.assertEqual(report["expected"], "empty_init")
                        self.assertEqual(diff.spock_class(report), verdict)
                        self.assertIs(report["expectation_matched"], graded_exit == 0)
                        self.assertIs(report["passed"], rust.returncode == 0)

    def test_sources(self):
        with tempfile.TemporaryDirectory() as work:
            ast = Path(work) / "src"
            files = [f"../ci/init/{name}.spock" for name in ("roots", "zero", "entry", "alias")]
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
                        self.assertEqual(row["plain"]["generated"], 2 if m in ("excluded", "expected_excluded") else 0)
                    if m in SAFE:
                        self.assertTrue(row["counts_compared"])
                    if m in ("imported_running", "aliased_running"):
                        self.assertEqual(row["lean"]["distinct"], 1)
            self.assertEqual(result.returncode, 0)
            graph = ast / (diff.stem(files[0]) + ".json")
            props = subprocess.run([PIPELINE, "props", graph, "temporal"], capture_output=True, text=True)
            self.assertEqual(props.returncode, 1)
            prop, = json.loads(props.stdout)["properties"]
            self.assertEqual(prop["verdict"], "not shown")


if __name__ == "__main__":
    unittest.main()
