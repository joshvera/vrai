"""Exercise the experimental budget against a selected runner."""

import sys
import unittest

sys.path.insert(0, sys.argv.pop(1))
from budget import audit_zeros, cell, repeat


def walk(seed: int, limit: int, length: int = 60) -> dict:
    steps = min(limit, 60)
    taken = min(steps, length)
    return dict(
        seed=seed,
        steps=steps,
        taken=taken,
        inputs=[["move", [i]] for i in range(taken)],
    )


class BudgetTest(unittest.TestCase):
    def test_successive_seeds(self):
        rows = cell(100000000, walk)
        self.assertEqual([r["seed"] for r in rows], list(range(100000000, 100000010)))

    def test_restart_on_early_stop(self):
        rows = cell(1, lambda s, n: walk(s, n, 12))
        self.assertEqual(sum(len(r["inputs"]) for r in rows), 600)

    def test_clip_final_request(self):
        rows = cell(1, lambda s, n: walk(s, n, 47))
        self.assertEqual(rows[-1]["steps"], 36)

    def test_exhaustion(self):
        with self.assertRaisesRegex(ValueError, "999 empty"):
            cell(1, lambda s, n: walk(s, n, 0))

    def test_empty_costs_seed_only(self):
        rows = cell(1, lambda s, n: walk(s, n, 0 if s <= 989 else 60))
        self.assertEqual(len(rows), 999)
        self.assertEqual(sum(r["taken"] for r in rows), 600)

    def test_miscount(self):
        with self.assertRaisesRegex(ValueError, "accounting"):
            cell(1, lambda s, n: dict(walk(s, n), taken=59))

    def test_order(self):
        row = walk(1, 60)
        with self.assertRaisesRegex(ValueError, "unstable"):
            repeat([row], [dict(row, inputs=row["inputs"][::-1])])

    def test_zero_requires_no_positive_move(self):
        frozen = dict(
            seed=1,
            weights={"State::add": 1, "State::rollback_tx": 0},
            inputs=[["State::rollback_tx", ["t1"]]],
            zero_steps=[1],
        )
        state = dict(tx=["t1"], snapshot_store=[["t1", [["k1", "None"]]]])
        with self.assertRaisesRegex(ValueError, "zero picked"):
            audit_zeros([dict(state=state)], frozen)

    def test_positive_requires_enabled_guard(self):
        frozen = dict(
            seed=1,
            weights={"State::phase1b": 1},
            inputs=[["State::phase1b", ["a1", 0]]],
            zero_steps=[],
        )
        state = dict(phase1a=[0], max_bal=[["a1", 0]])
        with self.assertRaisesRegex(ValueError, "positive pick"):
            audit_zeros([dict(state=state)], frozen)

    def test_zero_positions(self):
        frozen = dict(
            seed=1,
            weights={"State::add": 1, "State::open_tx": 0},
            inputs=[["State::open_tx", ["t1"]]],
            zero_steps=[],
        )
        with self.assertRaisesRegex(ValueError, "positions"):
            audit_zeros([dict(state=dict(tx=[], snapshot_store=[]))], frozen)

    def test_no_cases(self):
        with self.assertRaisesRegex(ValueError, "empty"):
            repeat([], [])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(BudgetTest)
    if (
        not suite.countTestCases()
        or not unittest.TextTestRunner().run(suite).wasSuccessful()
    ):
        sys.exit(1)
