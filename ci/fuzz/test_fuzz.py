#!/usr/bin/env python3
"""Offline tests of the fuzzer: the generator is deterministic and size-bounded and reaches the
constructs of the four families, and the shrinker's candidates are smaller programs."""
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fuzz  # noqa: E402
import gen  # noqa: E402

SAMPLE = [gen.generate(s) for s in range(1, 301)]

FAMILIES = {
    "match with constructor patterns": r"match .*\bWrap\(",
    "qualified constructor": r"V::(Wrap|Pair|Leaf)",
    "guard": r"\bif [^{}]*=>",
    "or-pattern": r"\) \| \S+\(",
    "let tuple pattern": r"let \(\(?\w+, \w+",
    "constructor-named let binder": r"let \((Wrap|Pair|Leaf)\b|let \(\w+, (Wrap|Pair|Leaf)\)",
    "require let": r"require let Some\(",
    "?": r"chk\(.*\)\?;",
    "all": r"\ball \w+ in",
    "exists": r"\bexists \w+ in",
    "nested set comprehension": r"\{ [^{}]* for \w+ in \{ [^{}]* for ",
    "two-generator comprehension": r"for \w+ in [^,{}]+, \w+ in",
    "struct spread": r"\{ \.\.\w+, ",
    "nested record": r"O \{ r: R \{",
    "named-field variant": r"Tag \{ a:",
    "record pattern": r"R \{ a[:,]",
}


class Generator(unittest.TestCase):
    def test_deterministic(self):
        self.assertEqual(gen.generate(7), gen.generate(7))
        self.assertNotEqual(gen.generate(7), gen.generate(8))

    def test_size_bounded(self):
        longest = max(len(p) for p in SAMPLE)
        self.assertLess(longest, 20000, longest)

    def test_every_construct_is_reached(self):
        for name, rx in FAMILIES.items():
            hits = sum(bool(re.search(rx, p)) for p in SAMPLE)
            self.assertGreater(hits, 0, f"{name} never generated in 300 programs")

    def test_features_can_be_turned_off(self):
        for p in (gen.generate(s, ("try", "guards")) for s in range(1, 60)):
            self.assertNotIn("?;", p)
            self.assertNotRegex(p, r"\bif [^{}]*=>")


class Shrinker(unittest.TestCase):
    def test_candidates_are_strictly_smaller_or_simpler(self):
        line = "    let (a, Wrap) = (Wrap(2), match (1, 2) { (x, y) => x, _ => 0 });"
        cands = fuzz.candidates(line)
        self.assertTrue(cands)
        self.assertNotIn(line, cands)
        self.assertTrue(any("match" not in c for c in cands))
        self.assertTrue(any("_ => 0" in c and "(x, y) => x" not in c for c in cands))

    def test_pairs_match_brackets(self):
        self.assertEqual(fuzz.pairs("a(b{c}d)"), [(1, 7), (3, 5)])


if __name__ == "__main__":
    unittest.main()
