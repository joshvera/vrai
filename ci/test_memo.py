"""Exercise the workflows' actual memo arguments against small, real Git trees."""
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import unittest


def keys(repo, workflow):
    # Accept either a single line or a folded scalar with --exclude continuations.
    text = Path(f".github/workflows/{workflow}.yml").read_text()
    command, = re.findall(r"python3 ci/memo\.py lookup ([^\n]+(?:\n +--[^\n]+)*)", text)
    args = shlex.split(command)
    # --filters names gate.yml in this checkout; the fixture repository has none.
    args = [str(Path(a).resolve()) if i and args[i - 1] == "--filters" else a for i, a in enumerate(args)]
    suites = [args[i + 1] for i, arg in enumerate(args) if arg == "--suite"]
    output = subprocess.check_output(
        [sys.executable, Path("ci/memo.py").resolve(), "key", *args], cwd=repo, text=True)
    return dict(zip(suites, output.splitlines()))


class MemoTest(unittest.TestCase):
    def test_pipeline(self):
        self.check_keys("pipeline", "pipeline", [
            "formal/Surface/Surface/Syntax.lean",
            "tools/surface/cases/case0001.spock",
        ], ["tlc/run.sh", "docs/STATUS.md",
            "formal/Discipline/Discipline.lean",
            "formal/Interop/Veil/InteropVeil.lean"])

    def test_gate(self):
        self.check_keys("gate", "tree-sitter", [
            "research/pure-traits/effect_attempt.spock", "docs/new.spock", "paper/new.spock",
        ], ["research/notes.md"])

    def test_gate_paths(self):
        # The spock suite reads only what its gate filter lists: another merge into main
        # that touches Lean leaves its key, and so its memo, as it was.
        self.check_keys("gate", "spock", [
            "spock/crates/spock_engine/src/lib.rs", "ci/determinism.py", ".github/workflows/spock.yml",
            "README.md", "docs/readme/lost_update_run.jsonl", "tools/spock/ir_dump.rs",
        ], ["formal/Pipeline/Pipeline.lean", "ci/elabdiff.py", "docs/STATUS.md"])

    def test_proof_cert_inputs(self):
        # proof_certs.sh runs from spock/. Include sibling modules imported by
        # the dynamically selected ranking specs, not just literal filenames.
        script = Path("ci/proof_certs.sh")
        inputs = {str(script)}
        for directory in re.findall(r"\.\./(ci/[\w/-]+)/[^\s]*\.spock", script.read_text()):
            inputs.update(str(path) for path in Path(directory).glob("*.spock"))
        self.assertIn("ci/rank/sfr.spock", inputs)
        self.check_keys("gate", "spock", sorted(inputs), [])

    def check_keys(self, workflow, suite, inputs, excluded):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            def git(*args):
                subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
                                "-c", "commit.gpgsign=false", *args], cwd=repo, check=True)

            def commit():
                git("add", "-f", ".")
                git("commit", "-qm", "fixture")

            paths = inputs + excluded
            git("init", "-q")
            for path in paths:
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text("before")
            commit()
            before = keys(repo, workflow)[suite]
            for path in paths:
                (repo / path).write_text("after")
                commit()
                after = keys(repo, workflow)[suite]
                with self.subTest(path=path, suite=suite):
                    if path in inputs:
                        self.assertNotEqual(before, after)
                    else:
                        self.assertEqual(before, after)
                before = after


if __name__ == "__main__":
    unittest.main()
