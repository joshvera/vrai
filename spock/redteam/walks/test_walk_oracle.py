"""STOP at the step budget, including the scheduled seed 16054 finding."""
import os
import tempfile
import unittest
from unittest.mock import patch

import walk_oracle as oracle


class ScheduledWalk(unittest.TestCase):
    def test_sink_on_last_step_is_not_an_early_stop(self) -> None:
        with tempfile.TemporaryDirectory() as root, patch.dict(os.environ, SPOCK_CACHE_DIR=root):
            findings, stats = oracle.one(os.environ["SPOCK"], root, 16054, 10)
        self.assertEqual(findings, [])
        self.assertEqual(stats["walks"], 10)

    def test_trap_on_last_step_still_violates(self) -> None:
        with tempfile.TemporaryDirectory() as root, patch.dict(os.environ, SPOCK_CACHE_DIR=root):
            findings, stats = oracle.one(os.environ["SPOCK"], root, 16004, 1, budget=32)
        self.assertEqual(findings, [])
        self.assertEqual((stats["steps"], stats["violated"]), (32, 1))


class StopReason(unittest.TestCase):
    def test_same_edge_to_sink_at_and_before_budget(self) -> None:
        self.assertIsNone(oracle.stop_error(1, 1, "limit", None, {}))
        self.assertIsNone(oracle.stop_error(1, 2, "no_moves", None, {}))
        self.assertIsNotNone(oracle.stop_error(1, 1, "no_moves", None, {}))
        self.assertIsNotNone(oracle.stop_error(1, 2, "limit", None, {}))

    def test_movable_endpoint_requires_exhausted_budget(self) -> None:
        moves = {"State::a0": 1}
        self.assertIsNone(oracle.stop_error(1, 1, "limit", None, moves))
        for label in ("limit", "no_moves", "violated"):
            with self.subTest(label=label):
                self.assertIsNotNone(oracle.stop_error(1, 2, label, None, moves))

    def test_invalid_label_or_overrun(self) -> None:
        for label in ("unknown", "violated", None):
            with self.subTest(label=label):
                self.assertIsNotNone(oracle.stop_error(1, 1, label, None, {"State::a0": 1}))
        self.assertIsNotNone(oracle.stop_error(2, 1, "limit", None, {}))

    def test_first_violation_wins_even_at_a_sink(self) -> None:
        self.assertIsNone(oracle.stop_error(1, 1, "violated", 1, {}))
        for label in ("limit", "no_moves"):
            with self.subTest(label=label):
                self.assertIsNotNone(oracle.stop_error(1, 1, label, 1, {}))
        self.assertIsNotNone(oracle.stop_error(2, 2, "violated", 1, {}))
