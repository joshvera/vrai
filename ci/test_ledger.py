"""From formal/Pipeline with surface_ast_dump and spock on PATH:
lake env python3 ../../ci/test_ledger.py
"""
from pathlib import Path
import subprocess
import tempfile
import unittest

import ledger
from test_props import LAW

CMD = ["lean", "--run", "Main.lean"]


class Ledger(unittest.TestCase):
    def check(self, entry, code, *flags):
        run = subprocess.run([*CMD, "ledger", entry, *flags], text=True, capture_output=True)
        self.assertEqual(run.returncode, code, (run.stderr, run.stdout[:1200]))
        out = ledger.decode(run.stdout)
        self.assertEqual(out["schema"], ledger.SCHEMA)
        return out

    def test_complete(self):
        out = self.check("scripts/ledger.spock", 0, "--engine", "spock")
        self.assertEqual(out["engine_outcome"], "engine_complete")
        row = out["models"]["full"]
        self.assertIn("bindings=", row["bindings"])
        self.assertEqual([q["kind"] for q in row["claims"]],
                         ["invariant", "step_property", "temporal"])

    def test_incomplete(self):
        out = self.check("scripts/ledger-view.spock", 15)
        self.assertEqual(out["outcome"], "incomplete")
        self.assertEqual(out["models"]["projected"]["safety"], "unsupported")

    def test_subset(self):
        out = self.check("scripts/temporal.spock", 15, "--model", "supported")
        self.assertEqual(out["models"]["supported"]["outcome"], "complete")
        self.assertEqual(out["scope"], "subset")
        self.assertEqual(out["excluded"]["mixed"]["status"], "unchecked")
        self.assertNotIn("engine_outcome", out)

    def test_reviewed_partial_still_exits_15(self):
        out = self.check("scripts/ledger-partial.spock", 15)
        self.assertEqual(out["outcome"], "partial_safety")
        self.assertEqual(out["models"]["safety_only"]["mandatory"]["closure"]["status"],
                         "unsupported")

    def test_mixed(self):
        rows = self.check("scripts/temporal.spock", 1)["models"]
        self.assertEqual(rows["refuted"]["safety"], "refuted")
        self.assertEqual(rows["refuted"]["claims"][0]["lean"]["status"], "unchecked")
        for name, status in (("ignored", "unsupported"), ("unclosed", "unknown"),
                             ("unproved", "unknown"), ("mixed", "unsupported")):
            self.assertEqual(rows[name]["claims"][-1]["lean"]["status"], status)
            self.assertEqual(rows[name]["outcome"], "partial_safety")

    def test_violation(self):
        out = self.check("scripts/temporal.spock", 15, "--model", "unproved", "--engine", "spock")
        row = out["models"]["unproved"]
        self.assertEqual(row["claims"][-1]["rust"]["status"], "unknown")
        self.assertEqual(row["engine"]["raw"][1]["outcome"]["kind"], "property")

    def test_empty(self):
        rows = self.check("scripts/ledger-empty.spock", 1)["models"]
        for name in ["empty", "excluded"]:
            self.assertEqual(rows[name]["safety"], "refuted")

    def test_law_and_refinement(self):
        law = self.check("scripts/ledger-law.spock", 0)["models"]
        self.assertIn("simple_laws", law)
        self.assertEqual(law["simple"]["claims"][0]["kind"], "law")
        ref = self.check("scripts/ledger-ref.spock", 0)["models"]["ref"]
        self.assertEqual(ref["claims"][0]["target"]["index"], 0)

    def test_over_limit_and_constraints(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "partial.spock"
            path.write_text(LAW.replace("0..=2", "0..=1000"))
            rows = self.check(str(path), 15)["models"]
            self.assertEqual(rows["mc"]["claims"][0]["lean"]["status"], "unchecked")
            path.write_text(Path("scripts/ledger.spock").read_text().replace(
                " properties =", " constraints = [State::off]; properties ="))
            row = self.check(str(path), 15)["models"]["full"]
            self.assertEqual(row["safety"], "proved")
            self.assertEqual(row["claims"][-1]["lean"]["status"], "unsupported")

    def test_errors(self):
        self.check("scripts/ledger.spock", 150, "--model", "missing")
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "bad.spock"
            original = Path("scripts/ledger.spock").read_text()
            for value in ["State::off, State::off", "State::missing"]:
                path.write_text(original.replace("[State::off]", f"[{value}]"))
                self.check(str(path), 150)
            bad = Path(tmp).resolve().relative_to(Path.cwd()) / "bad-engine"
            bad.write_text('#!/bin/sh\necho {}\n')
            bad.chmod(0o700)
            out = self.check("scripts/ledger.spock", 150, "--engine", str(bad))
            self.assertEqual(out["models"]["full"]["safety"], "proved")
        with self.assertRaises(ValueError):
            ledger.decode('{"key":1,"key":2}')
        with self.assertRaises(ValueError):
            ledger.exact("keys", ["a", "b"], ["a"])
        with self.assertRaisesRegex(ValueError, "fairness"):
            ledger.model(None, {"settings": []}, b"", True)

    def test_aggregation(self):
        for s, expected in [("unknown", "incomplete"), ("proved", "complete")]:
            base = ledger.result(s, "test")
            self.assertEqual(ledger.aggregate(base, []), expected)
            self.assertEqual(ledger.aggregate(base, [ledger.result("refuted", "test")]), "failure")


if __name__ == "__main__":
    unittest.main()
