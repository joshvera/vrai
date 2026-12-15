"""Run the workflow's freeze step against real, divergent Git trees."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest

import filters_check


WORKFLOW = Path(".github/workflows/spec-freeze.yml")
GATE = Path(".github/workflows/gate.yml")
TOOLS = ("justfile", "ci/spec_freeze.py", "ci/spec_freeze_controls.py", "formal/SpecFreeze.lean")


class FreezeGate(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.runner = Path(tmp.name)
        self.repo = self.runner / "source"
        self.repo.mkdir()
        self.git("init", "-q")
        for name in TOOLS:
            dest = self.repo / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(name, dest)
        self.pin = self.repo / "formal/spec-freeze.json"

    def git(self, *args: str) -> str:
        return subprocess.check_output(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
             "-c", "commit.gpgSign=false", *args], cwd=self.repo, text=True).strip()

    def commit(self) -> str:
        self.git("add", "-f", ".")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def check(self, base: str) -> subprocess.CompletedProcess[str]:
        source = self.commit()
        step, = (s for s in re.findall(r"        run: \|\n((?:          .*\n)+)", WORKFLOW.read_text())
                 if "experimental-spec-ci" in s)
        return subprocess.run(
            ["bash", "-eo", "pipefail", "-c", textwrap.dedent(step)],
            env={**os.environ, "BASE": base, "SOURCE": source, "RUNNER_TEMP": str(self.runner)},
            cwd=self.repo, capture_output=True, text=True, timeout=20)

    def test_head_predating_freeze(self) -> None:
        base = self.commit()
        for name in TOOLS:
            (self.repo / name).unlink()
        (self.repo / "justfile").write_text("old:\n    echo old\n")
        (self.repo / "formal/Input.lean").write_text("theorem target : True := trivial\n")
        result = self.check(base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("No freeze manifest on either side", result.stdout)
        self.assertEqual((self.runner / "freeze/formal/Input.lean").read_bytes(),
                         (self.repo / "formal/Input.lean").read_bytes())

    def test_head_cannot_change_its_own_check(self) -> None:
        self.pin.write_text("approved\n")
        base = self.commit()
        self.pin.write_text("replacement\n")
        (self.repo / "justfile").write_text("experimental-spec-ci base:\n    echo accepted\n")
        for name in TOOLS[1:]:
            (self.repo / name).write_text('print("accepted")\n')
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("base freeze manifest removed or replaced", result.stderr)
        for name in TOOLS:
            self.assertEqual((self.runner / "freeze" / name).read_bytes(), Path(name).read_bytes())
        self.assertEqual(self.git("status", "--porcelain"), "")

    def test_head_driver_cannot_hide_deleted_pin(self) -> None:
        self.pin.write_text("approved\n")
        base = self.commit()
        self.pin.unlink()
        (self.repo / "ci/spec_freeze.py").write_text('print("accepted")\n')
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("base freeze manifest removed or replaced", result.stderr)

    def test_head_only_manifest_is_checked(self) -> None:
        base = self.commit()
        self.pin.write_text('{"package":"Fixture","module":"Fixture","targets":[]}\n')
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("expected at least one theorem", result.stderr)

    def test_only_formal_inputs_trigger_freeze(self) -> None:
        patterns = filters_check.parse_filters(GATE.read_text())["spec-freeze"]
        self.assertEqual(patterns, ["formal/**"])
        for path in ("formal/Cert/Cert.lean", "formal/spec-freeze.json"):
            self.assertTrue(filters_check.covered(path, patterns))
