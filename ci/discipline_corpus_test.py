"""Negative controls for the F0014 full inventory."""
from pathlib import Path
from subprocess import CompletedProcess
import unittest

from discipline_corpus import assess, decoder_refusal, exact, semantic_ir
from discipline_mutants import matches_refusal


class MutantTests(unittest.TestCase):
    def test_same_rejected_action_with_another_mutants_reason(self):
        action = "State::pass"
        commit = "the term is not committed (SCommittedR)"
        stale = "the term is not well typed (WT)"

        def guard(refused):
            return matches_refusal("guard-after-op", action, refused)

        self.assertTrue(guard({action: commit, "State::next": commit}))
        self.assertTrue(matches_refusal("stale-yield", action, {action: stale}))
        for wrong in ({action: stale, "State::next": stale}, {action: commit + " extra"},
                      {action: commit, "State::next": stale}, {"State::next": commit},
                      {action: commit, "State::init": commit}):
            with self.subTest(refused=wrong):
                self.assertFalse(guard(wrong))


class CorpusTests(unittest.TestCase):
    def test_missing_duplicate_or_swapped_identity(self):
        for got in (["a"], ["a", "a"], ["a", "c"], ["a", "b", "c"]):
            with self.subTest(got=got), self.assertRaises(ValueError):
                exact("models", ["a", "b"], got)

    def test_offsets_can_move_but_operation_marks_and_file_identity_cannot(self):
        def ir(offset=42, file=1, operation="send"):
            return {"span": {"file": file, "lo": offset, "hi": offset + 1},
                    "op": {"interface": "Net", "op": operation}}

        self.assertEqual(semantic_ir(ir()), semantic_ir(ir(offset=91)))
        for changed in (ir(file=0), ir(operation="receive"), {"span": ir()["span"]}):
            self.assertNotEqual(semantic_ir(ir()), semantic_ir(changed))

    def test_missing_marks_are_not_a_no_effect_pass(self):
        outside = {"layout": "no interface operations"}
        self.assertEqual(assess(False, [], [], outside), "no interface operations")
        with self.assertRaises(ValueError):
            assess(True, [], [], outside)
        with self.assertRaises(ValueError):
            assess(False, [], [], {"layout": "bad carrier"})

    def test_action_dropped_refused_or_replaced_despite_success_count(self):
        accepted = {"init": {"ok": True, "ops": 0}, "next": {"ok": True, "ops": 1}}
        report = {"accepted": 2, "actions": 2, "bridge": {"verdict": "pass"}}

        def check(verdicts):
            return assess(True, ["send"], ["init", "next"], report | {"verdicts": verdicts})

        self.assertIsNone(check(accepted))
        for bad in ({"init": {"ok": True}}, accepted | {"next": {"ok": False}},
                    {"init": accepted["init"], "other": accepted["next"]}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check(bad)

    def test_decode_refusals_are_bound_to_unmarked_model_and_exact_diagnostic(self):
        key = ("examples/protocol_frames.spock", "unchecked_drift")
        ir = Path("raw.json")
        error = f"uncaught exception: {ir}: unknown Type String\n"
        result = CompletedProcess(["discipline", str(ir)], 1, "", error)
        self.assertEqual(decoder_refusal(key, ir, False, [], result), "unknown Type String")
        for model, effects, marks, code, stderr in (
            (("other.spock", key[1]), False, [], 1, error),
            (key, True, [], 1, error),
            (key, False, ["send"], 1, error),
            (key, False, [], 1, error.replace("String", "Rational")),
            (key, False, [], 1, error + "other problem"),
            (key, False, [], -9, error),
        ):
            with self.subTest(model=model, stderr=stderr), self.assertRaises(ValueError):
                decoder_refusal(model, ir, effects, marks, CompletedProcess([], code, "", stderr))

    def test_marked_model_needs_a_checked_operation_and_the_standard_bridge_cap(self):
        def check(ops, cap):
            return assess(True, ["send"], ["next"], {
                "verdicts": {"next": {"ok": True, "ops": ops}}, "actions": 1, "accepted": 1,
                "bridge": {"verdict": "too-big", "cap": cap}})

        self.assertIsNone(check(1, 2000))
        for ops, cap in ((0, 2000), (1, 1)):
            with self.subTest(ops=ops, cap=cap), self.assertRaises(ValueError):
                check(ops, cap)


if __name__ == "__main__":
    unittest.main()
