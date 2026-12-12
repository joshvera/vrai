"""Exercise the experimental acceptance checks on real driver and Spock output."""

import sys
import unittest
from copy import deepcopy
from pathlib import Path

from replay import collect, validate


class Replay(unittest.TestCase):
    def setUp(self) -> None:
        self.cases = deepcopy(clean)
        self.first = self.cases[0]

    def test_empty(self) -> None:
        with self.assertRaisesRegex(ValueError, "inventory"):
            validate([])

    def test_duplicate(self) -> None:
        self.cases[-1] = self.first
        with self.assertRaisesRegex(ValueError, "inventory"):
            validate(self.cases)

    def test_input_order(self) -> None:
        t = self.first.trace
        t[1], t[2] = t[2], t[1]
        with self.assertRaisesRegex(ValueError, "inputs"):
            validate(self.cases)

    def test_input_type(self) -> None:
        self.first.trace[1]["args"][0] = True
        with self.assertRaisesRegex(ValueError, "inputs"):
            validate(self.cases)

    def test_lost_tail(self) -> None:
        self.first.trace.pop()
        with self.assertRaisesRegex(ValueError, "length"):
            validate(self.cases)

    def test_bad_reset(self) -> None:
        self.first.trace[0]["state"] = self.first.trace[1]["state"]
        with self.assertRaisesRegex(ValueError, "reset"):
            validate(self.cases)

    def test_partial_observation(self) -> None:
        del self.first.trace[2]["state"]["phase1a"]
        with self.assertRaisesRegex(ValueError, "observation"):
            validate(self.cases)

    def test_wrong_model(self) -> None:
        self.first.report["model"] = "three_acceptors"
        with self.assertRaisesRegex(ValueError, "model"):
            validate(self.cases)

    def test_short_match(self) -> None:
        self.first.report["matched"] -= 1
        with self.assertRaisesRegex(ValueError, "incomplete"):
            validate(self.cases)

    def test_short_behavior(self) -> None:
        self.first.report["behavior"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            validate(self.cases)

    def test_control_accepted(self) -> None:
        self.first.altered_code = 0
        self.first.altered = self.first.report
        with self.assertRaisesRegex(ValueError, "control"):
            validate(self.cases)

    def test_wrong_divergence(self) -> None:
        self.first.altered["outcome"]["line"] = 3
        with self.assertRaisesRegex(ValueError, "control"):
            validate(self.cases)


if __name__ == "__main__":
    _, flag, scratch, binary, sha = sys.argv
    if flag != "--experimental":
        raise SystemExit("experimental tests require --experimental")
    clean = collect(Path(scratch).resolve(), Path(binary).resolve(), sha)
    validate(clean)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Replay)
    if not suite.countTestCases():
        raise SystemExit("no cases")
    sys.exit(not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful())
