"""Process-boundary controls. Only the CLI is replaced, with a small synthetic trace."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from verify import check_parent, run_parent


class ParentCheck(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        self.cli = self.out / "spock"
        self.trace = [{"state": {"step": i}, "action": "advance", "args": []} for i in range(20)]
        canonical = json.dumps(self.trace, sort_keys=True, separators=(",", ":")).encode()
        self.sha = hashlib.sha256(canonical).hexdigest()

    def verify(self, exit_code=12, **changes):
        report = dict(model="small", distinct=42, unchecked=[], depth=20, trace=self.trace,
                      outcome={"kind": "invariant", "name": "State::linearizable"})
        report.update(changes)
        self.cli.write_text(f"#!/bin/sh\ncat <<'END'\n{json.dumps(report)}\nEND\nexit {exit_code}\n")
        self.cli.chmod(0o700)
        status = run_parent(self.cli, self.out, b"fixture")
        self.assertEqual(status, exit_code)
        self.assertEqual(json.loads((self.out / "exit.json").read_text()), {"cli": exit_code})
        self.assertEqual(json.loads((self.out / "scaled.json").read_text()), report)
        check_parent(self.out, status, self.sha)

    def test_expected_violation(self):
        self.verify()

    def test_abnormal_exit_after_complete_report(self):
        with self.assertRaisesRegex(ValueError, "exited 137"):
            self.verify(exit_code=137)

    def test_wrong_model(self):
        with self.assertRaisesRegex(ValueError, "wrong parent model"):
            self.verify(model="mc")

    def test_zero_distinct(self):
        with self.assertRaisesRegex(ValueError, "distinct"):
            self.verify(distinct=0)

    def test_unchecked_property(self):
        with self.assertRaisesRegex(ValueError, "unchecked"):
            self.verify(unchecked=["State::linearizable"])

    def test_other_invariant(self):
        with self.assertRaisesRegex(ValueError, "wrong parent failure"):
            self.verify(outcome={"kind": "invariant", "name": "State::type_ok"})

    def test_different_trace_of_same_depth(self):
        self.trace[13]["state"]["step"] = 12
        with self.assertRaisesRegex(ValueError, "different parent CLI witness"):
            self.verify()

    def test_truncated_trace(self):
        with self.assertRaisesRegex(ValueError, "depth"):
            self.verify(trace=self.trace[:-1])
