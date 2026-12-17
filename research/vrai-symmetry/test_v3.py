"""Evidence-boundary checks. No engine, hosted minutes or private data required."""
from __future__ import annotations

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from evaluation import CANDIDATE, REFERENCE
from faults import replay_evidence
from freeze import artifact_hashes, sha
from timing import COLD, pair
from v1 import save


class Evidence(unittest.TestCase):
    def setUp(self) -> None:
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.left = Path(temp.name) / "control"
        self.right = Path(temp.name) / "contract"
        for folder, run, arm, start, end in (
                (self.left, 11, "cold_control", "10:00:00", "10:02:00"),
                (self.right, 12, "cold_contract", "10:03:00", "10:25:00")):
            folder.mkdir()
            save(folder / "run.json", {"databaseId": run, "attempt": 1, "status": "completed",
                 "conclusion": "success", "headSha": "same", "url": f"https://example.org/{run}",
                 "createdAt": "2026-12-17T" + start + "Z", "updatedAt": "2026-12-17T" + end + "Z"})
            save(folder / "cold.json", {"run": run, "arm": arm, "pair_id": "cold-11",
                 "controller": "same", "candidate": CANDIDATE, "runner": "ubuntu-24.04",
                 "memory": "12g", "cache": COLD})
        save(self.right / "v2.json", {"sha": CANDIDATE, "normalized_sha256": REFERENCE,
                                     "baseline": CANDIDATE + ":" + REFERENCE})

    def test_replay_preserves_counts_and_observations_but_ignores_elapsed_seconds(self) -> None:
        # Hosted development run 50062904520, M2 at the fifth input line.
        first = ("keep_protocol: a behavior matches 4 of 5 states of the trace "
                 "(at most 1 candidate state, 14 generated in 0.43 s)")
        second = first.replace("0.43", "0.42")
        raw = {"drive": {"message": first, "replay": second, "step": 4}, "engine": [1]}
        repeat = {"drive": {"message": second, "replay": first, "step": 4}, "engine": [1]}
        self.assertNotEqual(raw, repeat)
        self.assertEqual(replay_evidence(raw), replay_evidence(repeat))
        self.assertEqual(raw["drive"]["message"], first)
        for key, value in (("message", second.replace("14 generated", "15 generated")),
                           ("replay", first.replace("4 of 5", "3 of 5")), ("step", 5)):
            changed = {**repeat, "drive": {**repeat["drive"], key: value}}
            self.assertNotEqual(replay_evidence(raw), replay_evidence(changed))
        self.assertNotEqual(replay_evidence(raw), replay_evidence({**repeat, "engine": [2]}))

    def test_inclusive_limit_uses_whole_workflow(self) -> None:
        measured = pair(self.left, self.right)
        self.assertEqual(measured["delta_seconds"], 1200)
        self.assertTrue(measured["passed"])
        path = self.right / "run.json"
        path.write_text(path.read_text().replace("10:25:00", "10:25:01"))
        self.assertFalse(pair(self.left, self.right)["passed"])

    def test_refuse_wrong_pair_cache_or_controller(self) -> None:
        path = self.right / "cold.json"
        original = json.loads(path.read_text())
        for key, value in (("pair_id", "cold-12"), ("cache", {**COLD, "candidate_target": True}),
                           ("controller", "other"), ("run", 11)):
            with self.subTest(key=key):
                save(path, {**original, key: value})
                with self.assertRaises(ValueError):
                    pair(self.left, self.right)

    def test_refuse_missing_duplicate_or_changed_artifact(self) -> None:
        source = self.left / "cold.json"
        index = self.left / "SHA256SUMS"
        record = f"{sha(source)}  ./cold.json\n"
        index.write_text(record)
        artifact_hashes(self.left, index.name, [source])
        for invalid in ("", record + record, record.replace(sha(source), "0" * 64)):
            index.write_text(invalid)
            with self.assertRaises(ValueError):
                artifact_hashes(self.left, index.name, [source])
