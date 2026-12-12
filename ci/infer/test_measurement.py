"""Regression tests for L0, using the source models and the frozen learner records."""
import unittest
from pathlib import Path

import corpus

ROOT = Path(__file__).resolve().parents[2]


class LiftTests(unittest.TestCase):
    def test_integer_with_digit_separators_is_a_variant(self):
        text = (ROOT / "spock/specs/sums_even.spock").read_text()
        self.assertEqual(corpus.own_bindings(text, "mc"), [("MAX_NAT", 1_000_000)])
        lifted = corpus.lifted_text(text, "mc", "MAX_NAT", 1_000_000, 2**62)
        self.assertNotIn("const MAX_NAT =", lifted)

    def test_lift_preserves_other_settings_on_the_same_line(self):
        text = (ROOT / "spock/specs/history_idioms.spock").read_text()
        lifted = corpus.lifted_text(text, "clean", "MAXREV", 2, 2**62)
        block = corpus.model_blocks(lifted)["clean"]
        self.assertIn("const GHOST = true;", block)
        self.assertNotIn("const MAXREV =", block)


if __name__ == "__main__":
    unittest.main()
