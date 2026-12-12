"""Failure controls for experimental S60 capture."""

import json
import tempfile
import unittest
from pathlib import Path

import s60


class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.source = """    action init() -> State {
    action z(self) -> State {
    action a(self) -> State {
    action b(self) -> State {
    action next(self) -> State {
        any { self.b(), self.a(), self.z() }
"""
        self.coverage = dict(
            complete=True,
            guards=[{}],
            actions=[dict(action="State::b", trace=[dict(action="State::b")])],
            unreachable=["State::a"],
            unreachable_within_constraints=["State::z"],
        )

    def test_declarations_determine_order_including_unreachable(self):
        self.assertEqual(
            s60.declarations(self.source, self.coverage),
            ["State::z", "State::a", "State::b"],
        )

    def test_missing_extra_duplicate_or_incomplete_inventory(self):
        for change in [
            dict(actions=[]),
            dict(unreachable=["State::extra"]),
            dict(unreachable=["State::a", "State::b"]),
            dict(complete=False),
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                s60.declarations(self.source, self.coverage | change)

    def test_empty_inventory(self):
        with self.assertRaises(ValueError):
            s60.declarations(
                "",
                dict(
                    complete=True,
                    guards=[{}],
                    actions=[],
                    unreachable=[],
                    unreachable_within_constraints=[],
                ),
            )


class WalkTests(unittest.TestCase):
    def setUp(self):
        self.weights = {"State::a": 0, "State::b": 5}
        self.report = dict(
            weights=dict(scheme="given", weights=self.weights),
            steps=259,
            taken=1,
            stopped="no_moves",
            ambiguous=[],
            trace=[dict(action=None), dict(action="State::a", args=[1])],
        )

    def test_zero_pick_preserved(self):
        result = s60.record(self.report, self.weights, 259)
        self.assertEqual(result["zero_steps"], [1])
        self.assertEqual(result["inputs"], [["State::a", [1]]])

    def test_policy_substitution_or_missing_zero(self):
        for policy in [
            dict(scheme="uniform"),
            dict(scheme="inverse", weights=self.weights),
            dict(scheme="given", weights={"State::b": 5}),
            dict(scheme="given", weights=self.weights, fallback="failed"),
        ]:
            with (
                self.subTest(policy=policy),
                self.assertRaisesRegex(ValueError, "policy"),
            ):
                s60.record(self.report | dict(weights=policy), self.weights, 259)

    def test_wrong_length_or_stop(self):
        for change in [dict(steps=60), dict(taken=2), dict(stopped="limit")]:
            with (
                self.subTest(change=change),
                self.assertRaisesRegex(ValueError, "length"),
            ):
                s60.record(self.report | change, self.weights, 259)

    def test_sampler_redraw_and_full_mask_first(self):
        self.assertEqual(s60.reference(1, 0), ([True], [1], 293))
        self.assertEqual(
            s60.reference(4, 200000000),
            ([False, True, False, True], [0, 11, 0, 10], 70),
        )


class ReceiptTests(unittest.TestCase):
    def test_substitution_even_with_rewritten_receipt(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            pins = json.loads(s60.DISPATCH.read_bytes().splitlines()[0])
            binary = root / "target/release/spock"
            binary.parent.mkdir(parents=True)
            binary.write_bytes(b"replacement")
            receipt = root / "release.json"
            for sha, message in [
                (pins["binary_sha256"], "digest"),
                (s60.digest(binary.read_bytes()), "receipt"),
            ]:
                receipt.write_text(
                    json.dumps(dict(vrai=pins["vrai"], binary_sha256=sha))
                )
                with self.assertRaisesRegex(ValueError, message):
                    s60.verify_release(root, pins)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(__import__(__name__))
    if not suite.countTestCases():
        raise SystemExit("no S60 tests discovered")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
