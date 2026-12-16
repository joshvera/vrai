"""Offline controls. Only the external CLI boundary returns synthetic JSON."""
import json
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

import verify


def error_report(case: verify.Case, message: str) -> subprocess.CompletedProcess[str]:
    report = {
        "version": 1, "spec": case.source + ".spock", "model": case.model,
        "outcome": {"kind": "error", "message": message, "location": None},
        "distinct": 0, "generated": 0, "depth": 0, "unchecked": [], "trace": [],
    }
    return subprocess.CompletedProcess([], 150, json.dumps(report), "")


class ParityControls(unittest.TestCase):
    def test_local_target_for_both_search_modes(self) -> None:
        case = next(c for c in verify.CASES if c.model == "arity")
        reply = error_report(case, "a predicate takes one state, or two for a step")
        for exact in (False, True):
            with self.subTest(exact=exact), patch.object(subprocess, "run", return_value=reply) as run:
                verify.verify(Path("spock"), case, excluded=False, exact=exact)
                command = run.call_args.args[0]
                self.assertEqual(command[1:3], ["check", "--local"])
                self.assertNotIn("--cloud", command)
                self.assertEqual("--exact" in command, exact)

    def test_diagnostic_must_explain_the_rejection(self) -> None:
        cases = {case.model: case for case in verify.CASES}
        for model, excluded, good, bad in (
            ("ordered", True, "unsupported action match guards", "unsupported syntax in guards.spock"),
            ("pair", True, "predicate patterns are not supported", "unsupported syntax in pattern.spock"),
            ("tuple_arity", False, "the tuple has 2 components", "unknown model tuple_arity"),
            ("arity", False, "a predicate takes one state, or two for a step", "unknown predicate in arity.spock"),
            ("annotation", False, "expected `Int`, found `Bool`", "unknown model IntBool"),
            ("guard_type", False, "expected `Bool`, found `Int`", "unknown name BoolInt"),
        ):
            with self.subTest(model=model, bad=bad):
                case = cases[model]
                with patch.object(subprocess, "run", return_value=error_report(case, good)):
                    verify.verify(Path("spock"), case, excluded, exact=False)
                with patch.object(subprocess, "run", return_value=error_report(case, bad)):
                    with self.assertRaisesRegex(ValueError, "diagnostic|feature refusal"):
                        verify.verify(Path("spock"), case, excluded, exact=False)

    def test_empty_inventory_fails_before_launch(self) -> None:
        with (patch.object(verify, "CASES", ()),
              patch.object(sys, "argv", ["verify.py", "--experimental", sys.executable]),
              patch.object(subprocess, "run") as run):
            with self.assertRaisesRegex(SystemExit, "empty.*inventory"):
                verify.main()
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
