"""Regression tests for the walk document boundary in backenddiff."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import backenddiff as diff


class WalkValues(unittest.TestCase):
    def test_plants_cross_record_scalars_without_mutating_their_payloads(self):
        scalars = [
            {"Rational": {"num": 1, "den": 3}},
            {"Float": {"ty": "F32", "bits": 0}},
            {"BitVec": {"type": "u8", "value": "7"}},
            {"String": "OK"}, {"Char": "O"},
        ]
        fields = [{"Struct": [0, scalars + [{"Set": [{"Int": 1}, {"Int": 2}]}]]}]
        base = {"walks": [{"states": [{"fields": []}, {"fields": fields}]}]}
        for plant, expected in [(diff.plant_value, [2, 2]), (diff.plant_set_order, [2, 1])]:
            with self.subTest(plant=plant.__name__):
                other = copy.deepcopy(base)
                self.assertTrue(plant(other))
                changed = other["walks"][0]["states"][1]["fields"][0]["Struct"][1]
                self.assertEqual(changed[:-1], scalars)
                self.assertEqual(changed[-1], {"Set": [{"Int": i} for i in expected]})
                self.assertEqual(diff.compare(base, other)["class"], "differ")

    def test_scalar_payload_differences_still_count(self):
        a = {"Float": {"ty": "F32", "bits": 0}}
        b = {"Float": {"ty": "F32", "bits": 1}}
        self.assertEqual(diff.first_difference(a, b), "$.Float.bits")
        self.assertIsNone(diff.first_scalar([a, b]))

    def test_invalid_value_envelope_still_fails(self):
        with self.assertRaises(ValueError):
            diff.first_scalar({"Int": 1, "Bool": True})


class RefusalBudget(unittest.TestCase):
    def test_only_the_named_matching_refusal_is_separate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for side in ("base", "other"):
                (root / side).mkdir()
                (root / side / "ok.json").write_text(json.dumps({"walks": [{"states": [{}]}]}))

            def run(name, reason):
                for side in ("base", "other"):
                    (root / side / "case.json").write_text(json.dumps({"walks": [{"refused": reason}]}))
                return subprocess.run(
                    [sys.executable, "-B", diff.__file__, "base", "other", "work",
                     "--expect-constrained", name, "--max-refused", "0", "--min-compared", "1"],
                    cwd=root, text=True, capture_output=True)

            good = run("case", "constraints")
            self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
            summary = json.loads((root / "work/summary.json").read_text())
            self.assertEqual(summary["classes"], {"same": 1, "refused": 1})
            for name, reason in [("other", "constraints"), ("case", "symmetry")]:
                result = run(name, reason)
                self.assertEqual(result.returncode, 1)
                self.assertIn("more than the ceiling", result.stdout)
                self.assertIn("expected matching constraints", result.stdout)
