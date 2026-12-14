"""STOP at the step budget, including the scheduled seed 16054 finding."""
from __future__ import annotations

import json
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


class ReportedWalk(unittest.TestCase):
    """Inject reports the CLI must never produce, using the real graph for seed 16070."""

    def check_path(self, path: list[int], budget: int, stopped: str, *,
                   mode: str = "", field: str = "", value: object = None) -> list[str]:
        action = "State::a0"
        # From 1, a0(9) moves but a0(1) stutters. From 27 only a0(27) is enabled.
        moves = {0: 2, 1: 1, 9: 2, 27: 0}

        def report(args: list[str], env: dict[str, str] | None = None) -> tuple[int, str]:
            if args[0] == "walk":
                trace = [{"state": {"at": 0, "b": False}}]
                trace.extend({"action": action, "args": [d], "state": {"at": d, "b": False}} for d in path)
                walk = dict(trace=trace, steps=budget, taken=len(path), stopped=stopped)
                if mode == "walk":
                    walk[field] = value
                return 0, json.dumps(walk)
            if "--walk-seeds" not in args:
                return 0, '{"coverage":{"guards":[]}}'
            variant = "brief" if "--walk-brief" in args else "full"
            if env:
                variant = "vm" if "SPOCK_VM" in env else "nogates"
            steps = [{"taken": action, "offered": [{"action": action, "moves": moves[s]}] if moves[s] else []}
                     for s in [0, *path[:-1]]]
            walk = dict(steps=steps, max_steps=budget, taken=len(path), stopped=stopped)
            if mode == variant:
                if field == "moves":
                    steps[0]["offered"][0]["moves"] = value
                else:
                    walk[field] = value
            return 0, json.dumps({"walk": walk, "outcome": {"kind": "ok"}})

        with tempfile.TemporaryDirectory() as root, patch.object(oracle.Seed, "run", side_effect=report):
            findings, stats = oracle.one("unused", root, 16070, 1, budget=budget)
        self.assertEqual(stats["walks"], 1)
        return findings

    def test_stutters_cannot_fill_the_budget(self) -> None:
        self.assertEqual(self.check_path([1, 9, 27], 4, "no_moves"), [])
        for path in ([1, 1, 9, 27], [1, 9, 27, 27]):
            with self.subTest(path=path):
                self.assertIn("stutter", " ".join(self.check_path(path, 4, "limit")))

    def test_counters_are_json_integers_in_each_report(self) -> None:
        self.assertEqual(self.check_path([1], 1, "limit"), [])
        for mode in ("full", "brief", "nogates", "vm", "walk"):
            budget = "steps" if mode == "walk" else "max_steps"
            for field, value in (("taken", True), (budget, 1.0), ("moves", 2.0)):
                if field == "moves" and mode == "walk":
                    continue
                with self.subTest(mode=mode, field=field, value=value):
                    findings = self.check_path([1], 1, "limit", mode=mode, field=field, value=value)
                    self.assertTrue(findings, "accepted a non-integer counter")
