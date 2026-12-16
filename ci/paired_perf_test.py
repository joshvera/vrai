import unittest

from paired_perf import report, summarize


class NoiseBand(unittest.TestCase):
    def test_uses_paired_changes_and_unscaled_mad(self):
        row = summarize("example", [2, 4, 8, 4, 2], [3, 3, 8, 5, 1], 5)
        self.assertEqual(row["paired_delta_pct"], [50, -25, 0, 25, -50])
        self.assertEqual(row["delta_pct"], {"min": -50, "max": 50, "median": 0, "mad": 25})
        self.assertEqual(row["base"], {"min": 2, "max": 8, "median": 4, "mad": 2})
        self.assertIn("0.00 [-50.00, 50.00] ± 25.00", report([row])[-1])

    def test_does_not_drop_unpaired_or_invalid_measurements(self):
        for head in ([1], [0, 1]):
            with self.assertRaises(ValueError):
                summarize("example", [1, 2], head, 2)
