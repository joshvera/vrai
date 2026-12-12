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
UNSAFE = "violated invalid broken contradiction false_only".split()
SAFE = "base partial_init zero only imported_running aliased_running".split()


class Initialization(unittest.TestCase):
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
                        self.assertEqual(row["plain"]["generated"], 2 if m == "excluded" else 0)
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
