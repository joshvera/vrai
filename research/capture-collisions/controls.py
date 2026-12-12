"""Negative controls for the experimental capture recipes. Run after build."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

TEST = "relocated_flush_failure_agrees_with_batch"


def substitute_diagnostic() -> None:
    """Forward the actual CLI exchange, changing only rewind/R's done message."""
    args = [os.environ["M1_BINARY"], *sys.argv[1:]]
    if "--capture" not in args:
        os.execv(args[0], args)
    answers = sys.stdin.buffer.read()
    run = subprocess.run(args, input=answers, stdout=subprocess.PIPE, timeout=30)
    lines = run.stdout.splitlines(keepends=True)
    reply = json.loads(answers.splitlines()[1])
    if reply.get("saw") == [{"x": 0}] and reply["state"] == {"x": 0}:
        terminal = json.loads(lines[-1])
        terminal["done"]["message"] = "adapter I/O failure"
        lines[-1] = (json.dumps(terminal) + "\n").encode()
    sys.stdout.buffer.writelines(lines)
    sys.exit(run.returncode)


class Controls(unittest.TestCase):
    def setUp(self) -> None:
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.env = os.environ.copy()
        for name in ("REPLAY_TEST_CLI", "REPLAY_TEST_LOCK", "REPLAY_EVIDENCE"):
            self.env.pop(name, None)

    def recipe(self, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["just", f"m1={m1}", f"fixtures={fixtures}", *args],
            cwd=cwd or recipes, env=self.env, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=300,
        )

    def test_cli_override_is_unused(self) -> None:
        marker = self.root / "invoked"
        other = self.root / "other"
        other.write_text('#!/bin/sh\necho invoked > "$MARKER"\nexec "$M1_BINARY" "$@"\n')
        other.chmod(0o700)
        self.env.update(REPLAY_TEST_CLI=str(other), MARKER=str(marker),
                        M1_BINARY=str(target / "debug/spock"))
        result = self.recipe("seal", str(target))
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertFalse(marker.exists(), "seal used the inherited CLI")

    def test_lock_override_is_unused(self) -> None:
        self.env["REPLAY_TEST_LOCK"] = str(self.root / "missing.lock")
        result = self.recipe("seal", str(target))
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_no_matching_test_fails_seal(self) -> None:
        # Make the filter stale in a private copy. Cargo still runs the real test binary.
        source = (recipes / "justfile").read_text()
        self.assertIn(TEST, source)
        (self.root / "justfile").write_text(source.replace(TEST, TEST + "_absent"))
        result = self.recipe("seal", str(target), cwd=self.root)
        self.assertIn("running 0 tests", result.stdout)
        self.assertNotEqual(result.returncode, 0, "seal accepted zero tests")

    def test_unrelated_runtime_error_fails_rewind(self) -> None:
        (self.root / "base").symlink_to(target / "base")
        (self.root / "debug").mkdir()
        proxy = self.root / "debug/spock"
        proxy.write_text("#!/usr/bin/env python3\n" + Path(__file__).read_text())
        proxy.chmod(0o700)
        self.env["M1_BINARY"] = str(target / "debug/spock")
        result = self.recipe("matrix", str(self.root))
        self.assertIn("adapter I/O failure", result.stdout)
        self.assertNotEqual(result.returncode, 0, "matrix accepted an unrelated runtime error")
        self.assertIn("AssertionError: rewind/R", result.stdout)


if __name__ == "__main__":
    if Path(sys.argv[0]).name == "spock":
        substitute_diagnostic()
    recipes, target, m1, fixtures = map(Path, sys.argv[1:])
    unittest.main(argv=[sys.argv[0]], verbosity=2)
