from argparse import Namespace
from pathlib import Path
import tempfile
from unittest.mock import patch
import perf
import rq1
import unittest

from paired_perf import report, searches, summarize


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


class PairOrder(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.log = self.root / "order"
        self.binaries = (str(self.root / "base"), str(self.root / "head"))
        for binary in self.binaries:
            path = Path(binary)
            path.write_text(f"""#!/bin/sh
if [ "$4" = "--ir-json" ]; then echo '{{}}' > "$5"; exit 0; fi
echo '{path.name}' >> '{self.log}'
echo '{{"model":"m","outcome":{{"kind":"ok"}},"seconds":1,"distinct":1,"depth":1,"generated":1}}'
""")
            path.chmod(0o700)

    def test_perf_alternates_pairs_after_warmup(self):
        args = Namespace(workers=[1], repeats=3, warmup=True, timeout=5, answer_keys=perf.ANSWER_KEYS)
        engines = [perf.parse_engine(f"{Path(b).name}={b}") for b in self.binaries]
        perf.measure(args, engines, [dict(name="bench", model="m", spec="model.spock", args=[])])
        self.assertEqual(self.log.read_text().splitlines(), ["base", "head"] * 2 +
                         ["head", "base", "base", "head"])

    def test_rq1_alternates_every_variant_after_warmup(self):
        (self.root / "model.spock").write_text("model m {}")
        benches = [("bench", "model.spock", "m", "model.spock", "m", {})]
        with patch.object(rq1, "ROOT", self.root), patch.object(rq1, "BENCHES", benches):
            searches(self.binaries, "jit", 3, self.root)
        self.assertEqual(self.log.read_text().splitlines(), ["base", "head"] * 6 +
                         ["head", "base"] * 3 + ["base", "head"] * 3)
