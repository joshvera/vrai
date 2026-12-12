"""Exercise the actual just capture entry point in disposable scratch."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class CaptureTest(unittest.TestCase):
    def setUp(self) -> None:
        self.release = Path(os.environ["WALK_SCRATCH"]).resolve()
        self.runner = Path(os.environ.get("WALK_RUNNER", ".")).resolve()
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.scratch = Path(temp.name)
        (self.scratch / "clean").symlink_to(self.release / "clean")
        self.binary = self.scratch / "target/release/spock"
        self.binary.parent.mkdir(parents=True)
        self.original = self.release / "target/release/spock"
        self.receipt = self.scratch / "release.json"
        self.receipt.write_bytes((self.release / "release.json").read_bytes())

    def capture(self) -> subprocess.CompletedProcess[bytes]:
        result = subprocess.run(
            ["just", "capture", self.scratch, "--experimental"],
            cwd=self.runner,
            capture_output=True,
            timeout=1200,
            env={
                **os.environ,
                "MARKER": str(self.scratch / "started"),
                "ORIGINAL": str(self.original),
            },
        )

        print(
            f"capture exit {result.returncode}, stdout {len(result.stdout)} bytes",
            file=sys.stderr,
        )
        return result

    def test_rejects_forwarding_wrapper_before_execution(self) -> None:
        marker = self.scratch / "started"
        self.binary.write_text('#!/bin/sh\ntouch "$MARKER"\nexec "$ORIGINAL" "$@"\n')
        self.binary.chmod(0o700)
        result = self.capture()
        self.assertNotEqual(
            result.returncode,
            0,
            f"accepted {len(result.stdout.splitlines())} JSONL rows",
        )
        self.assertEqual(result.stdout, b"")
        self.assertIn(b"release receipt mismatch", result.stderr)
        self.assertFalse(marker.exists())

    def test_missing_receipt(self) -> None:
        self.binary.symlink_to(self.original)
        self.receipt.unlink()
        result = self.capture()
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertIn(b"release.json", result.stderr)

    def test_wrong_source(self) -> None:
        self.binary.symlink_to(self.original)
        receipt = json.loads(self.receipt.read_bytes())
        receipt["vrai"] = "0" * 40
        self.receipt.write_text(json.dumps(receipt))
        result = self.capture()
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        self.assertIn(b"release receipt mismatch", result.stderr)

    def test_late_failure_emits_no_rows(self) -> None:
        # Trust this fault injector only inside the disposable test directory.
        self.binary.write_text(
            """#!/bin/sh
case "$*" in
  *kvs.spock*"--seed 200000000"*) echo "injected late failure" >&2; exit 42 ;;
esac
exec "$ORIGINAL" "$@"
"""
        )
        self.binary.chmod(0o700)
        receipt = json.loads(self.receipt.read_bytes())
        receipt["binary_sha256"] = hashlib.sha256(self.binary.read_bytes()).hexdigest()
        self.receipt.write_text(json.dumps(receipt))
        result = self.capture()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b"injected late failure", result.stderr)
        self.assertEqual(result.stdout, b"")

    def test_original_reproduces_capture(self) -> None:
        self.binary.symlink_to(self.original)
        result = self.capture()
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        expected = Path("walks.jsonl").read_bytes().splitlines()
        header = json.loads(expected[0])
        header.update(json.loads(self.receipt.read_bytes()))
        actual = result.stdout.splitlines()
        self.assertEqual(json.loads(actual[0]), header)
        self.assertEqual(actual[1:], expected[1:])
