from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import random
import tempfile
import subprocess
import sys
import unittest
from unittest.mock import patch

import analysis
import measure


class CheckLoop(unittest.TestCase):
    valid = {"outcome": {"kind": "ok"}, "distinct": 1, "generated": 2, "depth": 1, "trace": []}

    def run_loop(self, response):
        # Keep perf.one's real JSON decoding and common-answer projection.
        def run(command, env, timeout):
            return {"code": 0, "out": json.dumps(response(command)), "err": "lower70_ns=100",
                    "wall": 1.0, "rss_mb": 32}

        self.raw = io.StringIO()
        with tempfile.TemporaryDirectory() as directory, patch.object(sys, "path", sys.path.copy()):
            root = Path(directory)
            (root / "B").mkdir()
            (root / "B/spock").symlink_to(Path("spock").resolve())
            sys.path.insert(0, str(root / "B/spock/bench/perf"))
            import perf
            with patch.object(perf, "run", run), redirect_stdout(io.StringIO()):
                return measure.measure(root, self.raw)

    def test_complete_success(self):
        cells = self.run_loop(lambda cmd: self.valid)
        self.assertEqual(len(cells), 56)
        self.assertTrue(all(len(pairs) == 10 for pairs in cells.values()))
        records = [json.loads(line) for line in self.raw.getvalue().splitlines()]
        self.assertEqual(len(records), 1232)
        self.assertEqual(sum(r["pair"] == -1 for r in records), 112)

    def test_consistent_zero_exit_error_rejected_at_first_warmup(self):
        def response(cmd):
            if cmd[-1].endswith("/tcommit.spock") and cmd[cmd.index("--workers") + 1] == "1":
                return dict(self.valid, outcome={"kind": "error"})
            return self.valid

        with self.assertRaisesRegex(ValueError, "failed check"):
            self.run_loop(response)
        record = json.loads(self.raw.getvalue())
        self.assertEqual(record["pair"], -1)
        self.assertIs(record["run"]["common"]["passed"], False)

    def test_missing_or_malformed_fields_never_establish_a_baseline(self):
        invalid = [{k: v for k, v in self.valid.items() if k != missing} for missing in self.valid]
        invalid.extend(dict(self.valid, outcome=value) for value in ("ok", {}, {"kind": 1}))
        invalid.extend(dict(self.valid, trace=value) for value in (None, {}, [1]))
        for field, bits in (("distinct", 64), ("generated", 64), ("depth", 32)):
            for value in (True, 1.0, "1", None, -1, 2**bits):
                invalid.append(dict(self.valid, **{field: value}))
        for answer in invalid:
            with self.subTest(answer=answer), self.assertRaisesRegex(ValueError, "failed check"):
                self.run_loop(lambda cmd: answer)

    def test_timed_candidate_rejects_boolean_equal_to_valid_count(self):
        # True == 1 in Python, so agreement alone cannot validate a timed answer.
        answers = iter([self.valid] * 3 + [dict(self.valid, distinct=True)])
        with self.assertRaisesRegex(ValueError, "failed check"):
            self.run_loop(lambda cmd: next(answers, self.valid))
        record = json.loads(self.raw.getvalue().splitlines()[-1])
        self.assertEqual((record["pair"], record["arm"]), (0, "B"))


class StderrCapture(unittest.TestCase):
    """Use the pinned archives, perf.run, wait4 and real child stderr."""

    warning = "warning: symmetry over Read and Write\n" * 100

    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        # Skip only compilation. Stand-in checkers below emit controlled byte streams.
        run = subprocess.run

        def prepare_command(cmd, **kwargs):
            if cmd[0] != "cargo":
                return run(cmd, **kwargs)

        with patch.object(subprocess, "run", prepare_command):
            measure.prepare(cls.root)

    def checker(self, arm, stderr, answer=CheckLoop.valid):
        path = measure.binary(self.root, arm)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("#!/bin/sh\n"
                        f"printf '%s' '{stderr}' >&2\n"
                        f"printf '%s' '{json.dumps(answer)}'\n")
        path.chmod(0o755)

    def collect(self):
        self.raw = io.StringIO()
        # Another test may have imported the checkout's uninstrumented perf.py.
        with patch.dict(sys.modules), patch.object(sys, "path", sys.path.copy()), redirect_stdout(io.StringIO()):
            sys.modules.pop("perf", None)
            return measure.measure(self.root, self.raw)

    def test_verbose_warmups_and_timed_pairs_preserve_every_marker(self):
        first = "lower70_ns=100\n"
        both = first + self.warning + "lower70_ns=250\n"
        self.checker("A", first + self.warning)
        self.checker("B", both)
        self.checker("M", self.warning + first)
        cells = self.collect()
        self.assertEqual(len(cells), 56)
        for (candidate, model, workers), pairs in cells.items():
            self.assertEqual(len(pairs), 10)
            for a, x in pairs:
                self.assertEqual(a[0], 100e-9)
                self.assertEqual(x[0], 350e-9 if candidate == "B" else 100e-9)
        records = [json.loads(line) for line in self.raw.getvalue().splitlines()]
        self.assertEqual(len(records), 1232)
        self.assertEqual(records[1]["run"]["err"], both)
        hosted = records[704]
        self.assertEqual((hosted["model"], hosted["workers"], hosted["arm"], hosted["pair"]),
                         ("multi_paxos", 1, "A", -1))
        self.assertEqual(hosted["run"]["err"], first + self.warning)

    def test_separated_markers_survive_even_when_next_answer_fails(self):
        both = "lower70_ns=100\n" + self.warning + "lower70_ns=250\n"
        self.checker("A", both)
        self.checker("B", both, dict(CheckLoop.valid, outcome={"kind": "error"}))
        with self.assertRaisesRegex(ValueError, "failed check"):
            self.collect()
        a, b = [json.loads(line) for line in self.raw.getvalue().splitlines()]
        self.assertEqual(measure.lowering(a["run"]["err"]), 350e-9)
        self.assertIs(b["run"]["common"]["passed"], False)

    def test_later_marker_cannot_mask_invalid_first_marker(self):
        # Stop at B if a truncated A is mistakenly accepted.
        self.checker("B", "lower70_ns=50\n", dict(CheckLoop.valid, outcome={"kind": "error"}))
        for value in ("0", "bad", "-1"):
            with self.subTest(value=value):
                self.checker("A", f"lower70_ns={value}\n" + self.warning + "lower70_ns=50\n")
                with self.assertRaises(ValueError):
                    self.collect()
                self.assertEqual(len(self.raw.getvalue().splitlines()), 1)

    def test_verbose_missing_or_invalid_secondary_timer_fails_closed(self):
        for stderr in (self.warning, "lower70_ns=50\n" + self.warning + "lower70_ns=bad\n"):
            with self.subTest(tail=stderr[-20:]):
                self.checker("A", stderr)
                with self.assertRaises(ValueError):
                    self.collect()
                self.assertEqual(len(self.raw.getvalue().splitlines()), 1)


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

    def test_median_of_paired_ratios_discriminates_against_ratio_of_medians(self):
        # Both arms have median 2, but six of ten paired ratios are 2.
        pairs = [((a,), (x,)) for a, x in [(1, 2)] * 3 + [(2, 4)] * 3 + [(4, 1)] * 4]
        _, ratios, _ = next(analysis.bootstrap(pairs, random.Random(70)))
        self.assertEqual(ratios[0], 2)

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
