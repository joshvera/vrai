"""Offline controls for the experimental rule mutation job."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import rule_mutation as rules


class RuleMutation(unittest.TestCase):
    def test_real_rules_and_unique_ids(self):
        rows = rules.inventory(rules.ROOT)
        self.assertEqual(rows, rules.inventory(rules.ROOT))
        self.assertEqual(len(rows), len({m.id for m in rows}))
        self.assertEqual({m.shard for m in rows}, set(rules.SHARDS))
        self.assertTrue({"lt-le", "add-sub", "negate", "plus-one", "minus-one",
                         "swap-branches", "drop-conjunct"} <= {m.op for m in rows})
        for m in rows:
            src = (rules.ROOT / m.path).read_text()
            self.assertNotEqual(m.before, m.after)
            self.assertEqual(src.splitlines()[m.line-1].strip(), m.before)
            self.assertEqual(len([1 for a, b in zip(src.splitlines(), m.apply(src).splitlines())
                                  if a != b]), 1)

    def test_ignore_prose_preserve_id_fail_on_drift(self):
        m = next(m for m in rules.inventory(rules.ROOT) if m.id == "expr.add-sub")
        self.assertIn("Tm.sub a b", m.after)
        prefix = "-- " + m.before + "\n"
        src = prefix + "   " + m.before + "\n"
        self.assertEqual(m.apply(src), prefix + "   " + m.after + "\n")
        for bad in [prefix, src+src]:
            with self.assertRaises(ValueError):
                m.apply(bad)

    def test_capture_operands_from_the_source(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for path in {m.path for m in rules.inventory(rules.ROOT)}:
                dest = root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text((rules.ROOT / path).read_text())
            expr = root / rules.EXPR
            expr.write_text("\n" + expr.read_text().replace("Tm.ite c a b", "Tm.ite flag yes no"))
            branch = next(m for m in rules.inventory(root) if m.id == "expr.swap-branches")
            self.assertIn("Tm.ite flag no yes", branch.after)
            expr.write_text(expr.read_text() + branch.before + "\n")
            with self.assertRaises(ValueError):
                rules.inventory(root)

    def test_executable_does_not_precompile_proof_library(self):
        # Lake otherwise runs native_decide proofs on the mutant before diff.
        import tomllib
        with tempfile.TemporaryDirectory() as d:
            package = Path(d)
            config = package / "lakefile.toml"
            original = (rules.ROOT / rules.PIPELINE / config.name).read_text()
            config.write_text(original)
            rules.executable_only(package)
            before = tomllib.loads(original)
            before["lean_lib"][0]["precompileModules"] = False
            self.assertEqual(tomllib.loads(config.read_text()), before)
            with self.assertRaises(ValueError):
                rules.executable_only(package)

    def test_only_evidenced_diff_counts(self):
        good = dict(agree=3, mismatched=0, mismatches=[], states=1, sampled=0,
                    truncated=False, inconclusive=0, skipped=[])
        self.assertIsNone(rules.pointwise(good, 0))
        bad = dict(good, mismatched=1, mismatches=["state 1"])
        self.assertEqual(rules.pointwise(bad, 1), "state 1")
        for report, rc in [(dict(bad, mismatches=[""]), 1), (dict(good, agree=True), 0),
                           (dict(good, states=-1), 0), (good, 1), (bad, 0), ({"rejected": "bad"}, 2),
                           (dict(bad, mismatches=[]), 1), (dict(good, agree=0), 0),
                           (dict(good, inconclusive=1), 0), ({}, 0)]:
            with self.assertRaises(ValueError):
                rules.pointwise(report, rc)

    def test_survivor_ledger_is_exact(self):
        ids = {"expr.add-sub", "walk.add-sub"}
        text = "expr.add-sub missing boundary in the corpus\n"
        expected = rules.ledger(text, ids)
        for bad in [text+text, "expr.add-sub", "absent reason", "expr.add-sub # comment"]:
            with self.assertRaises(ValueError):
                rules.ledger(bad, ids)
        self.assertTrue(rules.passes("expr.add-sub", "survived", expected))
        self.assertTrue(rules.passes("walk.add-sub", "killed", expected))
        self.assertFalse(rules.passes("expr.add-sub", "killed", expected))
        self.assertFalse(rules.passes("walk.add-sub", "survived", expected))
        for status in ["timeout", "error", "build-error"]:
            for name in ids:
                self.assertFalse(rules.passes(name, status, expected))

    def test_isolation_and_failed_build(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            m = rules.inventory(rules.ROOT)[0]
            file = path / m.path
            file.parent.mkdir(parents=True)
            file.write_text(m.before+"\n")
            def attempt():
                self.assertEqual(file.read_text(), m.after+"\n")
                subprocess.run([sys.executable, "-c", "raise SystemExit(1)"], check=True)
            status, _ = rules.trial(path, m, attempt)
            self.assertEqual(status, "error")
            self.assertEqual(file.read_text(), m.before+"\n")
            for evidence, want in [("state mismatch", "killed"), (None, "survived")]:
                self.assertEqual(rules.trial(path, m, lambda: evidence)[0], want)
                self.assertEqual(file.read_text(), m.before+"\n")
            def hang():
                rules.command(path, [sys.executable, "-c", "import time;time.sleep(60)"], 0.1)
            self.assertEqual(rules.trial(path, m, hang)[0], "timeout")
            self.assertEqual(file.read_text(), m.before+"\n")

    def test_packed_parity_requires_named_comparison(self):
        name = "parity_inline_violations_and_features"
        ok = f"test {name} ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 8 filtered out"
        self.assertIsNone(rules.parity(ok, 0))
        failed = f"test {name} ... FAILED\nassertion `left == right` failed: inline/int_auto_widen_300: counts mismatch (CPU vs PackedCpu)\ntest result: FAILED. 0 passed; 1 failed; 0 ignored;"
        self.assertIn("counts mismatch", rules.parity(failed, 101))
        for text, code in [(ok+"\n"+failed, 0), (ok.replace("1 passed", "0 passed"), 0), (ok, 101),
                           (failed.replace("counts mismatch", "compiler panic"), 101)]:
            with self.assertRaises(ValueError):
                rules.parity(text, code)


if __name__ == "__main__":
    unittest.main()
