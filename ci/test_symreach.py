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
        orbits=1, group=1)))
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

    def check_gate(self, mode, expect="a good\nlowest_sym choose_tie\neight_sym capped\n",
                   models=("a", "lowest_sym", "eight_sym")):
        (self.root / "expect").write_text(expect)
        for model in models:
            (self.root / f"spec__{model}.json").write_text(json.dumps(
                dict(model=dict(symmetry=True), files=[mode])))
        return subprocess.run(
            [sys.executable, Path(__file__).with_name("symreach.py").resolve(),
             "./spock", "./lean", ".", ".", "--expect", "expect", "--vm",
             "--timeout", "1"],
            cwd=self.root, capture_output=True, text=True, timeout=10)

    def test_refusal_and_skip_are_expected_but_neither_is_a_verdict(self):
        ok = self.check_gate("tie")
        self.assertEqual(ok.returncode, 0, ok.stderr)
        self.assertIn("VM: 2 models answered", ok.stdout)

    def test_every_listed_model_must_be_run(self):
        result = self.check_gate("tie", models=("lowest_sym", "eight_sym"))
        self.assertEqual(result.returncode, 1)
        self.assertIn("'a': ('good', None)", result.stderr)

    def test_a_run_with_only_refusals_and_skips_fails(self):
        result = self.check_gate("tie", expect="lowest_sym choose_tie\neight_sym capped\n",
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
