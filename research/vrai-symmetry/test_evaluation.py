"""Hosted regression using the two different public V3 driver binaries."""
from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent


@unittest.skipUnless(os.environ.get("PUBLIC_V3_ARCHIVE"), "requires public V3 artifacts")
class FrozenEvaluation(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(os.environ["PUBLIC_V3_ARCHIVE"]).resolve()
        self.clean = self.root / "clean-evidence"
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.work = Path(scratch.name)
        self.out = self.work / "results"
        self.out.mkdir()
        self.model = self.work / "keep_protocol.spock"
        shutil.copyfile(HERE / self.model.name, self.model)
        for name in ("clean", "driver"):
            shutil.copyfile(self.clean / name, self.out / name)

    def invoke(self, script: Path, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, "-ISB", script, self.clean / "normalized.json", *args],
                              env={**os.environ, "GITHUB_SHA": (self.clean / "revision").read_text().strip()},
                              cwd=self.work, text=True, capture_output=True, timeout=45)

    def test_verified_clean_bundle(self) -> None:
        result = self.invoke(HERE / "evaluation.py", "--check-only")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("verified 68 frozen entries", result.stdout)
        self.assertFalse((self.out / "evaluation.jsonl").exists())

    def test_changed_archived_adapter_fails_before_import(self) -> None:
        adapter = self.root / "candidate/research/vrai-symmetry/adapter.py"
        original = adapter.read_bytes()
        try:
            adapter.write_bytes(b'raise RuntimeError("loaded unchecked adapter")')
            result = self.invoke(HERE / "evaluation.py", "--check-only")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("digest mismatch: candidate/research/vrai-symmetry/adapter.py", result.stderr)
        finally:
            adapter.write_bytes(original)

    def test_original_entry_admits_both_drivers(self) -> None:
        # In the original launcher the exclusive log open follows every
        # input check. A pre-existing log stops execution before seed 10000.
        (self.out / "evaluation.jsonl").touch()
        original = self.root / "research/vrai-symmetry/evaluation.py"
        for folder in ("clean-evidence", "history-evidence"):
            with self.subTest(folder=folder):
                shutil.copyfile(self.root / folder / "driver", self.out / "driver")
                proc = subprocess.run([sys.executable, "-B", original, self.clean / "normalized.json"],
                                      env={**os.environ, "GITHUB_SHA": (self.clean / "revision").read_text().strip()},
                                      cwd=self.work, text=True, capture_output=True, timeout=45)
                self.assertIn("FileExistsError", proc.stderr)
                self.assertIn("evaluation.jsonl", proc.stderr)
                self.assertTrue((self.out / "BothBad.spock").is_file())
                self.assertEqual((self.out / "evaluation.jsonl").stat().st_size, 0)

    def test_other_frozen_driver_fails_before_any_seed(self) -> None:
        shutil.copyfile(self.root / "history-evidence/driver", self.out / "driver")
        result = self.invoke(HERE / "evaluation.py")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("digest mismatch: clean-evidence/driver", result.stderr)
        self.assertFalse((self.out / "evaluation.jsonl").exists())
        self.assertFalse((self.out / "BothBad.spock").exists())

    def test_reject_changed_model_candidate_or_fixture(self) -> None:
        for name, path in (("keep_protocol.spock", self.model), ("clean", self.out / "clean"),
                           ("BothGood.spock", self.out / "BothGood.spock")):
            with self.subTest(name=name):
                saved = path.with_suffix(".saved")
                if path.exists():
                    path.rename(saved)
                try:
                    path.write_bytes(b"substituted")
                    result = self.invoke(HERE / "evaluation.py", "--check-only")
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("digest mismatch:", result.stderr)
                    self.assertIn(name, result.stderr)
                finally:
                    path.unlink()
                    if saved.exists():
                        saved.rename(path)
