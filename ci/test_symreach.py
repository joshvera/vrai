"""Exercise the symmetry gate using small stand-ins for Spock and Lean."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class Symreach(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        lean = self.root / "lean"
        lean.write_text("""#!/usr/bin/env python3
import json, sys
if "eight_sym" in sys.argv[2]:
    print('{"plain":{"capped":true}}')
else:
    print(json.dumps(dict(plain=dict(invariant=False, states=1), closure=dict(open=0),
        reduced=dict(error=False, invariant=False), reduced_plain_steps=dict(states=1),
        orbits=2 if sys.argv[2].endswith(("a__m.json", "bad__three_sym.json")) else 1, group=1)))
""")
        lean.chmod(0o755)
        spock = self.root / "spock"
        spock.write_text("""#!/usr/bin/env python3
import json, os, sys, time
assert "--json" in sys.argv and "--ignore-expect" in sys.argv
model = sys.argv[sys.argv.index("--model") + 1]
if model == "lowest_sym":
    mode = sys.argv[sys.argv.index("--model") - 1].split("/")[-1]
    if mode == "empty":
        sys.exit(1)
    if mode == "timeout" and os.getenv("SPOCK_VM"):
        time.sleep(5)
    message = "unrelated error" if mode == "wrong" else "this `choose` has several matches"
    print(json.dumps(dict(model=model, distinct=1, warnings=[dict(code="symmetry-choose")],
                          outcome=dict(kind="error", message=message))))
    sys.exit(150)
print(json.dumps(dict(model=model, distinct=1, warnings=[], outcome=dict(kind="ok"))))
""")
        spock.chmod(0o755)

    def check_gate(self, mode, expect="{spec}:a good\n{spec}:lowest_sym choose_tie\n{spec}:eight_sym capped\n",
                   models=("a", "lowest_sym", "eight_sym")):
        options = []
        if expect is not None:
            (self.root / "expect").write_text(expect.format(spec=mode))
            options = ["--expect", "expect"]
        for model in models:
            (self.root / f"spec__{model}.json").write_text(json.dumps(
                dict(model=dict(name=model, symmetry=True), files=[mode])))
        return subprocess.run(
            [sys.executable, Path(__file__).with_name("symreach.py").resolve(),
             "./spock", "./lean", ".", ".", *options, "--vm",
             "--timeout", "1"],
            cwd=self.root, capture_output=True, text=True, timeout=10)

    def two_phase(self, bad=None, missing=None):
        for path in self.root.glob("*.json"):
            path.unlink()
        rows = []
        for variant in ("two_phase", "two_phase_inline"):
            spec = f"bench/effects/{variant}.spock"
            for model, verdict in (("three_sym", "good"), ("eight_sym", "capped")):
                rows.append(f"{spec}:{model} {verdict}\n")
                if variant == missing and model == "three_sym":
                    continue
                prefix = "bad" if variant == bad and model == "three_sym" else variant
                (self.root / f"{prefix}__{model}.json").write_text(json.dumps(
                    dict(model=dict(name=model, symmetry=True), files=[spec])))
        return self.check_gate("tie", expect="".join(rows), models=())

    def test_both_two_phase_specs_compare_independently(self):
        result = self.two_phase()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("VM: 2 models answered", result.stdout)

    def test_either_two_phase_spec_can_fail(self):
        for variant in ("two_phase", "two_phase_inline"):
            with self.subTest(variant=variant):
                result = self.two_phase(bad=variant)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{variant}.spock:three_sym': ('good', 'unsound')", result.stderr)

    def test_missing_two_phase_comparison_fails(self):
        result = self.two_phase(missing="two_phase_inline")
        self.assertEqual(result.returncode, 1)
        self.assertIn("two_phase_inline.spock:three_sym': ('good', None)", result.stderr)
        self.assertNotIn("two_phase.spock:three_sym", result.stderr)

    def test_capped_model_cannot_stand_in_for_its_suffix(self):
        result = self.check_gate("two_phase.spock", models=("three_sym", "legacy__eight_sym"),
                                 expect="{spec}:three_sym good\n{spec}:eight_sym capped\n")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("two_phase.spock:eight_sym': ('capped', None)", result.stderr)
        self.assertIn("two_phase.spock:legacy__eight_sym': (None, 'capped')", result.stderr)

    def test_engine_uses_ir_name_even_when_filename_disagrees(self):
        (self.root / "spec__other.json").write_text(json.dumps(
            dict(model=dict(name="lowest_sym", symmetry=True), files=["tie"])))
        result = self.check_gate("tie", expect="tie:a good\ntie:lowest_sym choose_tie\n", models=("a",))
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_unsound_spec_cannot_be_hidden_without_expectations(self):
        for prefix, spec in (("a", "two_phase.spock"), ("b", "two_phase_inline.spock")):
            (self.root / f"{prefix}__m.json").write_text(json.dumps(
                dict(model=dict(name="m", symmetry=True), files=[spec])))
        result = self.check_gate("tie", expect=None, models=())
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("two_phase.spock:m': 'unsound'", result.stderr)

    def test_good_result_cannot_hide_an_unsound_result(self):
        ir = json.dumps(dict(model=dict(name="m", symmetry=True), files=["tie"]))
        (self.root / "a__m.json").write_text(ir)
        alone = self.check_gate("tie", expect=None, models=())
        self.assertEqual(alone.returncode, 1)
        self.assertIn("unsound", alone.stderr)
        (self.root / "b__m.json").write_text(ir)
        both = self.check_gate("tie", expect=None, models=())
        self.assertEqual(both.returncode, 1, both.stdout)
        self.assertIn("duplicate", both.stderr)

    def test_duplicate_good_results_fail_even_with_matching_expectation(self):
        (self.root / "b__m.json").write_text(json.dumps(dict(model=dict(name="m", symmetry=True), files=["tie"])))
        result = self.check_gate("tie", expect="tie:m good\n", models=("m",))
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("duplicate", result.stderr)

    def test_duplicate_expectations_cannot_overwrite_each_other(self):
        result = self.check_gate("tie", expect="tie:m unsound\ntie:m good\n", models=("m",))
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("duplicate", result.stderr)

    def test_refusal_and_skip_are_expected_but_neither_is_a_verdict(self):
        ok = self.check_gate("tie")
        self.assertEqual(ok.returncode, 0, ok.stderr)
        self.assertIn("VM: 2 models answered", ok.stdout)

    def test_every_listed_model_must_be_run(self):
        result = self.check_gate("tie", models=("lowest_sym", "eight_sym"))
        self.assertEqual(result.returncode, 1)
        self.assertIn("'tie:a': ('good', None)", result.stderr)

    def test_a_run_with_only_refusals_and_skips_fails(self):
        result = self.check_gate("tie", expect="{spec}:lowest_sym choose_tie\n{spec}:eight_sym capped\n",
                                 models=("lowest_sym", "eight_sym"))
        self.assertEqual(result.returncode, 1)
        self.assertIn("no model compared", result.stderr)
        self.assertIn("lists no compared verdict", result.stderr)

    def test_an_empty_run_fails(self):
        result = self.check_gate("tie", expect="", models=())
        self.assertEqual(result.returncode, 1)
        self.assertIn("no model compared", result.stderr)

    def test_unrelated_failure_cannot_satisfy_the_refusal(self):
        for mode in ["empty", "wrong"]:
            with self.subTest(mode=mode):
                result = self.check_gate(mode)
                self.assertEqual(result.returncode, 1)
                self.assertIn("lowest_sym machine", result.stderr)

    def test_vm_timeout_even_when_machine_refuses(self):
        result = self.check_gate("timeout")
        self.assertEqual(result.returncode, 1)
        self.assertIn("lowest_sym VM", result.stderr)
        self.assertIn("timed out", result.stderr)


if __name__ == "__main__":
    unittest.main()
