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


class Readers(unittest.TestCase):
    """Synthetic output in the formats of Census.lean and trirdiff."""

    SUMMARY = '{"accepted":0,"accepted_spock_refuses":%d,"models":0,"spock_refuses":1}'

    def test_translator_accepting_a_model_spock_refuses_is_found(self):
        # Census prints this line and no per-model row for a model spock refuses.
        out = "accepted, and spock refuses it: p.spock m: bad\n" + self.SUMMARY % 1 + "\n"
        self.assertEqual(fuzz.census_outcome(out, "", False, "bad")[0], "tr-wider")
        # the count alone is enough
        self.assertEqual(fuzz.census_outcome(self.SUMMARY % 1 + "\n", "", False, "bad")[0], "tr-wider")

    def test_translator_refusing_what_spock_refuses_is_not(self):
        self.assertEqual(fuzz.census_outcome(self.SUMMARY % 0 + "\n", "", False, "bad")[0], "rust-reject")
        self.assertEqual(fuzz.census_outcome("", "crash", False, "bad")[0], "tool-error")

    def test_rows_of_models_spock_accepts(self):
        ok = '{"ignored":[],"model":"m","ok":true,"spec":"p"}\n'
        no = '{"model":"m","ok":false,"spec":"p","error":"translator: x"}\n'
        self.assertEqual(fuzz.census_outcome(ok, "", True, None)[0], "ok")
        self.assertEqual(fuzz.census_outcome(no, "", True, None), ("tr-refused", "translator: x"))
        self.assertEqual(fuzz.census_outcome("", "", True, None)[0], "tool-error")

    def test_a_rejected_ir_comparison_is_a_disagreement_not_agreement(self):
        self.assertEqual(fuzz.ir_outcome({"rejected": "no such model"})[0], "tr-ir")
        self.assertEqual(fuzz.ir_outcome({"foo": 1})[0], "tool-error")
        self.assertEqual(fuzz.ir_outcome({"agree": 3, "mismatched": 0})[0], "ok")
        self.assertEqual(fuzz.ir_outcome({"agree": 3, "mismatched": 1, "mismatches": ["m"]}), ("tr-ir", "m"))


class FakeTools:
    """The tool layer of `classify` with canned output; every other behaviour is the real code."""

    timeout = 5
    surface = "surface"
    pipeline = "pipeline"

    def exe(self, name):
        return name


def run_classify(responses, lowered):
    import json
    import subprocess
    import tempfile

    def fake_sh(cmd, timeout, cwd=None):
        key = cmd[1] if cmd[0] in ("pipeline", "surface") else os.path.basename(cmd[0])
        out, rc = responses.get(key, ("", 1))
        if key == "ir_dump":
            os.makedirs(cmd[1], exist_ok=True)
            open(os.path.join(cmd[1], "p__m.json"), "w").write("{}")
        return subprocess.CompletedProcess(cmd, rc, out, "")

    graph = json.dumps({"lowered": lowered})
    responses = {"surface_ast_dump": (graph + "\n", 0), "d0": ("models: 1\n", 0), **responses}
    saved = fuzz.sh, fuzz.elabdiff.spock_report
    fuzz.sh = fake_sh
    fuzz.elabdiff.spock_report = lambda *a, **k: None
    try:
        with tempfile.TemporaryDirectory() as work:
            src = os.path.join(work, "p.spock")
            open(src, "w").write("x")
            return fuzz.classify(src, FakeTools(), work)
    finally:
        fuzz.sh, fuzz.elabdiff.spock_report = saved


class Differential(unittest.TestCase):
    def test_translator_accepting_a_model_spock_refuses_is_a_disagreement(self):
        census = ("accepted, and spock refuses it: p.spock m: bad\n"
                  '{"accepted":0,"accepted_spock_refuses":1,"models":0,"spock_refuses":1}\n')
        res = run_classify({"trcensus": (census, 0)}, {"m": "bad"})
        self.assertEqual(res["class"], "tr-wider")

    def test_translator_refusing_too_is_not_a_disagreement(self):
        census = '{"accepted":0,"accepted_spock_refuses":0,"models":0,"spock_refuses":1}\n'
        res = run_classify({"trcensus": (census, 0)}, {"m": "bad"})
        self.assertEqual(res["class"], "rust-reject")

    def test_rejected_ir_comparison_is_not_agreement(self):
        row = '{"ignored":[],"model":"m","ok":true,"spec":"p"}\n'
        res = run_classify({"trcensus": (row, 0), "trirdiff": ('{"rejected":"unsupported"}\n', 2),
                            "verdict": ('{"verdict":"safe"}\n', 0)}, {"m": None})
        self.assertNotEqual(res["class"], "agree")


def one_program_report(responses, lowered):
    """The report `run` prints for a one-program run whose tools answer as given."""
    import argparse
    import contextlib
    import io
    import tempfile

    res = run_classify(responses, lowered)
    saved = fuzz.Tools, fuzz.classify_text
    fuzz.Tools = lambda a: FakeTools()
    fuzz.classify_text = lambda text, t, name="p.spock": res
    try:
        with tempfile.TemporaryDirectory() as out:
            a = argparse.Namespace(seeds="1:2", out=out, jobs=1, shrink=False, max_shrink=0, budget=1,
                                   known=None, strict=False, time_limit=0, summary=None, without=[])
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                fuzz.run(a)
            return buf.getvalue()
    finally:
        fuzz.Tools, fuzz.classify_text = saved


class Report(unittest.TestCase):
    def test_a_program_spock_rejects_is_not_counted_as_accepted(self):
        census = ("accepted, and spock refuses it: p.spock m: bad\n"
                  '{"accepted":0,"accepted_spock_refuses":1,"models":0,"spock_refuses":1}\n')
        out = one_program_report({"trcensus": (census, 0)}, {"m": "bad"})
        self.assertIn("tr-wider", out)
        self.assertIn("spock accepted 0;", out)

    def test_a_rejected_ir_comparison_is_not_reported_as_compared_to_ir(self):
        row = '{"ignored":[],"model":"m","ok":true,"spec":"p"}\n'
        out = one_program_report({"trcensus": (row, 0), "trirdiff": ('{"rejected":"unsupported"}\n', 2),
                                  "verdict": ('{"verdict":"safe"}\n', 0)}, {"m": None})
        self.assertIn("spock accepted 1;", out)
        self.assertNotIn("compared-to-ir", out.split("furthest stage reached:")[1].splitlines()[0])
        self.assertIn("ir-rejected 1", out)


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
