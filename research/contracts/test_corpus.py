"""Fail-closed controls for F0026 accounting. Run via just corpus-test."""
import unittest

from corpus import (FLAG_REQUIRED, ORDER, WIRE, Observation, check_contracts,
                    check_declarations, check_surface, classify, require_exact)


class CorpusTests(unittest.TestCase):
    def test_empty_window_requires_exhaustion_in_both_modes(self):
        spec = "bench/contracts/counter.spock"
        line = "empty_window (advance, closed, successor) empty checked=256 admitted=0 witness=none"
        outputs = {"lean-off": Observation(150, "", FLAG_REQUIRED + "\n")}
        for checker in ("lean", "rust"):
            for prefix in ("", "public-"):
                outputs[f"{checker}-{prefix}feasibility"] = Observation(1, line + "\n", "")
                outputs[f"{checker}-{prefix}provider"] = Observation(1, line + " returns=0\n", "")
        self.assertEqual(check_contracts(spec, "empty_window", 1, outputs), "rejected")
        for wrong in (Observation(1, line.replace("256", "255") + "\n", ""),
                      Observation(0, line + "\n", ""), Observation(150, "", FLAG_REQUIRED + "\n")):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                check_contracts(spec, "empty_window", 1, outputs | {"lean-feasibility": wrong})

    def test_feasible_provider_must_fail_at_the_right_byte_and_promise(self):
        spec = "bench/contracts/frames.spock"
        name = "corrupt_frame (corrupt, allowed, intact)"
        feasible = Observation(0, f"{name} feasible checked=256 admitted=256 witness=0\n", "")
        bad = f"{name} postcondition failed input=255 result=0u8\n"
        outputs = {"lean-off": Observation(150, "", FLAG_REQUIRED + "\n")}
        for checker, path in (("lean", ""), ("rust", spec + ":")):
            for prefix in ("", "public-"):
                outputs[f"{checker}-{prefix}feasibility"] = feasible
                outputs[f"{checker}-{prefix}provider"] = Observation(
                    1, bad, f"postcondition at {path}404-420\n")
        self.assertEqual(check_contracts(spec, "corrupt_frame", 1, outputs), "rejected")
        for key, wrong in (("lean-public-provider", feasible),
                           ("rust-provider", Observation(1, bad, "postcondition at 404-420\n")),
                           ("lean-provider", Observation(1, bad.replace("255", "254"),
                                                         "postcondition at 404-420\n")),
                           ("rust-public-feasibility", Observation(1, bad, ""))):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_contracts(spec, "corrupt_frame", 1, outputs | {key: wrong})

    def test_both_queue_requests_are_required_in_order(self):
        spec = "bench/contracts/queue.spock"
        outputs = {"lean-off": Observation(150, "", FLAG_REQUIRED + "\n")}
        for mode in ("feasibility", "provider"):
            status, tail = ("feasible", "") if mode == "feasibility" else ("enumerated", " returns=2")
            result = (f"queue (enqueue, space, grew) {status} checked=256 admitted=2 witness=0{tail}\n"
                      f"queue (dequeue, occupied, shrank) {status} checked=256 admitted=2 witness=1{tail}\n")
            for checker in ("lean", "rust"):
                for prefix in ("", "public-"):
                    outputs[f"{checker}-{prefix}{mode}"] = Observation(0, result, "")
        self.assertEqual(check_contracts(spec, "queue", 2, outputs), "passed")
        with self.assertRaisesRegex(ValueError, "expected 2 requests"):
            check_contracts(spec, "queue", 1, outputs)
        key = "lean-public-provider"
        first, second = outputs[key].stdout.splitlines(keepends=True)
        for wrong in (first, second + first, first + first):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                check_contracts(spec, "queue", 2, outputs | {key: Observation(0, wrong, "")})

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
        d0 = (f"wider {WIRE} shared_wire_order_sym: lower.rs rejects: {ORDER}\n"
              f"wider {WIRE} shared_wire_sym: lower.rs rejects: {ORDER}\n"
              "models: 318 agree (0 rejected by both, 0 with the same first message), "
              "2 accepted only by check, 0 rejected only by check (D0 failures); "
              "0 entries the parser rejected\n")
        check_surface(Observation(0, d0, ""), 320)
        for changed in (d0.replace("shared_wire_sym", "other"), d0.replace(ORDER, "other"),
                        d0.replace("318 agree", "317 agree")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                check_surface(Observation(0, changed, ""), 320)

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
