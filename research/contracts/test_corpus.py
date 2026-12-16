"""Fail-closed controls for F0026 accounting. Run via just corpus-test."""
import unittest

from corpus import EXTRA, ORDER, WIRE, Observation, check_declarations, check_surface, classify, require_exact


class CorpusTests(unittest.TestCase):
    def test_dropped_declaration_cannot_be_reported_as_no_requests(self):
        model = {"name": {"text": "m"}, "entries": []}
        graph = {"entry": "case", "files": [{"ast": {"items": [{"Model": model}]}}]}
        check_declarations(graph, ["m[Net=A]", "m[Net=B]"])
        with self.assertRaisesRegex(ValueError, "missing"):
            check_declarations(graph, [])
        model["entries"].append({"Set": {"key": {"text": "contracts"}}})
        with self.assertRaisesRegex(ValueError, "contracts"):
            check_declarations(graph, ["m"])

    def test_identity_substitution_and_duplication(self):
        for got in (["a", "a"], ["a", "c"], ["a"], ["a", "b", "c"]):
            with self.subTest(got=got), self.assertRaises(ValueError):
                require_exact("models", ["a", "b"], got)

    def test_same_count_different_surface_gap_is_a_failure(self):
        messages = "".join(f"msg {k}: lower.rs: {r} | check: {l}\n"
                           for k, (r, l) in EXTRA.items() if r and r != l)
        d0 = messages + (f"wider {WIRE} shared_wire_order_sym: lower.rs rejects: {ORDER}\n"
              f"wider {WIRE} shared_wire_sym: lower.rs rejects: {ORDER}\n"
              "models: 347 agree (7 rejected by both, 1 with the same first message), "
              "2 accepted only by check, 0 rejected only by check (D0 failures); "
              "0 entries the parser rejected\n")
        check_surface(Observation(0, d0, ""), 349)
        for changed in (d0.replace("shared_wire_sym", "other"), d0.replace(ORDER, "other"),
                        d0.replace("347 agree", "346 agree"), d0.replace("leaked_fee", "other")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                check_surface(Observation(0, changed, ""), 349)

    def test_front_end_refusal_must_match_the_model_in_every_mode(self):
        rust = Observation(150, "", "model has no contracts\n")
        reason = EXTRA["examples/fee_split_rational.spock exact_split"][1]
        lean = Observation(150, "", "there's no type Rational\n")
        outputs = {"lean-off": lean}
        for mode in ("feasibility", "provider", "public-feasibility", "public-provider"):
            outputs["lean-" + mode] = lean
            outputs["rust-" + mode] = rust
        classify(0, b"ir", b"ir", outputs, surface_reason=reason)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"ir", outputs)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"ir", outputs | {"lean-provider": rust}, surface_reason=reason)

    def test_only_the_expected_refusal_is_compatible(self):
        refusal = Observation(150, "", "model has no contracts\n")
        outputs = {"lean-off": refusal}
        for checker in ("lean", "rust"):
            for mode in ("feasibility", "provider", "public-feasibility", "public-provider"):
                outputs[f"{checker}-{mode}"] = refusal
        self.assertEqual(classify(0, b"ir", b"ir", outputs), "model has no contracts")
        for wrong in (Observation(0, "", ""), Observation(150, "", "parser error"),
                      Observation(150, "admitted=0", refusal.stderr),
                      Observation(150, "", "extra\n" + refusal.stderr),
                      Observation(20, "", refusal.stderr), Observation(-9, "", "")):
            for mode in outputs:
                with self.subTest(mode=mode, wrong=wrong), self.assertRaises(ValueError):
                    classify(0, b"ir", b"ir", outputs | {mode: wrong})
        with self.assertRaises(ValueError):
            classify(1, b"ir", b"ir", outputs)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"changed", outputs)
        with self.assertRaises(ValueError):
            classify(0, b"ir", b"ir", {})


if __name__ == "__main__":
    unittest.main()
