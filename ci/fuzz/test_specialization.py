"""Negative controls for the experimental specialization comparison."""
import json
import tempfile
import unittest
from pathlib import Path

from specialization import WRONG_LAYOUT, differences, families, read_results


class Comparison(unittest.TestCase):
    def setUp(self) -> None:
        self.rows = {}
        self.results = {}
        for name, types, values in [
            ("Bool-alone", ["Bool"], [1]), ("Int-alone", ["Int"], [-1]),
            ("Bool-combined", ["Bool", "Int"], [1, -1]),
        ]:
            key = "layout-" + name
            expected = {"value": values[0], "verdict": "safe", "refused": values[0] < 0}
            self.rows[key] = dict(expected=expected, rust=expected, known=len(types) > 1,
                                  requests=[dict(owner="Box", ty=t) for t in types], provider=values)
            self.results[key] = dict(current=expected, bodies=values, provider=values)
        self.key = "layout-Bool-combined"

    def test_only_the_known_translation_refusal_is_exempt(self) -> None:
        observed = self.results[self.key]
        self.assertEqual(differences(self.rows, self.results), (set(), []))
        observed.update(current=WRONG_LAYOUT, bodies=[WRONG_LAYOUT, -1])
        self.assertEqual(differences(self.rows, self.results), (set(), [self.key]))
        for sibling in ("fault", 1, WRONG_LAYOUT):
            observed["bodies"] = [WRONG_LAYOUT, sibling]
            self.assertEqual(differences(self.rows, self.results)[0], {self.key})

    def test_each_observation_matters(self) -> None:
        observed = self.results[self.key]
        baseline = observed["current"]
        for change in [dict(value=0), dict(verdict="unsafe"), dict(refused=True),
                       dict(fault=True), dict(rejected="another translation error")]:
            with self.subTest(change=change):
                observed["current"] = {**baseline, **change} if change.keys() <= baseline.keys() else change
                self.assertEqual(differences(self.rows, self.results)[0], {self.key})

    def test_dropped_and_repeated_rows_fail(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Original"
            path.mkdir()
            for count in (0, 2):
                (path / "observed.jsonl").write_text((json.dumps({"key": self.key}) + "\n") * count)
                with self.assertRaises(ValueError):
                    read_results(Path(tmp), "Original", {self.key: {}})

    def test_seed_range_replays_independently(self) -> None:
        batch = list(families(40, 4))
        self.assertEqual(batch[-1], list(families(43, 1))[-1])
        self.assertEqual(batch[:-4], list(families(0, 0)))


if __name__ == "__main__":
    unittest.main()
