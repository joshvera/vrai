from pathlib import Path
import random
import tempfile
import subprocess
import unittest

import analysis
import measure


class Measurement(unittest.TestCase):
    def test_timer_in_all_pinned_sources(self):
        for sha in measure.REVS.values():
            source = subprocess.check_output(["git", "--no-replace-objects", "show", f"{sha}:{measure.LOWER}"], text=True)
            patched = measure.instrument(source)
            self.assertEqual(patched.count(measure.MARK), 1)
            self.assertEqual(patched.replace(measure.TIMER, ""), source)
            self.assertLess(patched.index(measure.MARK), patched.index("let (base_model, bindings"))

    def test_sum_and_reject_missing_timer(self):
        self.assertEqual(measure.lowering("lower70_ns=10\nother\nlower70_ns=15"), 25e-9)
        for text in ("", "lower70_ns=0", "lower70_ns=bad"):
            with self.assertRaises(ValueError):
                measure.lowering(text)

    def test_hashes_each_arm_and_refuses_missing_build(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for arm in ("A", "M", "B"):
                path = measure.binary(root, arm)
                path.parent.mkdir(parents=True)
                path.write_bytes(arm.encode())
            self.assertEqual(measure.executable_digests(root), {
                "A": "559aead08264d5795d3909718cdd05abd49572e84fe55590eef31a88a08fdffd",
                "B": "df7e70e5021544f4834bbee64a9e3789febc4be81470df629cad6ddb03320a5c",
                "M": "08f271887ce94707da822d5263bae19d5519cb3614e0daedc4c7ce5dab7473f1",
            })
            path.unlink()
            with self.assertRaises(FileNotFoundError):
                measure.executable_digests(root)

    def test_order(self):
        for arm in ("B", "M"):
            warm, *pairs = measure.schedule(arm)
            self.assertEqual(warm, (-1, ("A", arm)))
            self.assertEqual([i for i, _ in pairs], list(range(10)))
            self.assertEqual("".join("".join(order) for _, order in pairs), f"A{arm}{arm}A" * 5)

    def test_paired_scale_is_constant_despite_baseline_drift(self):
        pairs = [((i, i, i), (2*i, i, i)) for i in range(1, 11)]
        base, ratios, shifts = next(analysis.bootstrap(pairs, random.Random(70)))
        self.assertEqual(base, 5.5)
        self.assertEqual(analysis.interval(ratios), (2, 2))
        self.assertEqual(shifts[0], 5.5)
        self.assertEqual(analysis.interval(list(range(10001))), (250, 9750))

    def test_joint_thresholds(self):
        self.assertEqual(analysis.gate((1.2, 1.3, 1.15), (.1, .25, .25)), analysis.CLEAR)
        self.assertEqual(analysis.gate((1.2, 1.3, 1.15), (.2, .3, .25)), analysis.UNCERTAIN)
        self.assertEqual(analysis.gate((1.2, 1.3, 1.1), (17, 18, 16)), analysis.REGRESSION)
        self.assertEqual(analysis.gate((1.05, 1.06, 1.05)), analysis.UNCERTAIN)

    def test_aggregate_detects_small_wall_regression_only_for_merge(self):
        base = (.001, 1, 100)
        cells = {(arm, i, workers): [(base, (.002, wall, 110))] * 10
                 for arm, wall in [("B", 1), ("M", 1.06)]
                 for i in range(14) for workers in (1, 4)}
        previous = analysis.DRAWS
        self.addCleanup(setattr, analysis, "DRAWS", previous)
        analysis.DRAWS = 80
        result = analysis.report(cells)
        self.assertTrue(result.startswith("# regression"))
        self.assertIn("B/A, no detectable regression", result)
        self.assertIn("M/A, regression", result)
        self.assertIn("lower s has no eligible cells", result)
        cells.popitem()
        with self.assertRaises(ValueError):
            analysis.report(cells)
