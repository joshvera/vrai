"""Binary-free checks of verdict comparison for Gate discovery."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import elabdiff as diff


class Initialization(unittest.TestCase):
    def compare(self, verdict, plain, vm, reduce, floor=0, *, lean_exit=None,
                stateless=False, assumptions=True, distinct=None):
        outcomes = {"plain": plain, "vm": vm, "reduce": reduce}

        def report(binary, cwd, spec, model, flags, timeout, env):
            mode = "vm" if env.get("SPOCK_VM") else "reduce" if "--reduce" in flags else "plain"
            outcome = outcomes[mode]
            return dict(outcome=outcome, **counts) if outcome else outcome

        if distinct is None:
            distinct = 1 if verdict == "safe" else 0
        # A filtered initializer may generate candidates but admit none.
        generated = 2 if verdict == "safe" and distinct == 0 else distinct
        counts = dict(distinct=distinct, generated=generated, depth=distinct)
        census = dict(spec="s", model="m", ok=True, assumptions_only=stateless)
        line = dict(model="m", verdict=verdict)
        if verdict == "safe":
            line.update(counts)
        if verdict == "missing":
            line = dict(verdict="empty_init")
        if verdict == "no_states":
            line["assumptions"] = assumptions
        if lean_exit is None:
            lean_exit = 150 if line["verdict"] == "empty_init" else 0
        lean = subprocess.CompletedProcess([], lean_exit, json.dumps(line))
        with tempfile.TemporaryDirectory() as work, \
                patch.object(diff, "census_lines", return_value=[census]), \
                patch.object(diff, "run", return_value=lean), \
                patch.object(diff, "spock_report", side_effect=report), \
                patch.object(sys, "argv", ["diff", "verdicts", "p", work, "s", work, "--min-agree", str(floor)]):
            code = 0
            try:
                diff.main()
            except SystemExit as e:
                code = e.code
            result = json.loads((Path(work) / "verdicts.json").read_text())
            row, = result["models"]
            return code, row, result["summary"]

    def test_stateful_success_requires_an_admitted_root(self):
        ok = dict(kind="ok")
        for verdict in ("no_states", "safe"):
            for reports in [(ok, ok, ok), (None, None, None)]:
                with self.subTest(verdict=verdict, reports=reports):
                    code, row, summary = self.compare(verdict, *reports, distinct=0)
                    self.assertEqual(row["class"], "protocol_error")
                    self.assertEqual(code, 1)
                    self.assertEqual(summary["agree"], 0)
                    self.assertEqual(summary["protocol_error"], 1)

    def test_no_states_requires_an_explicit_marker_and_boolean_result(self):
        ok = dict(kind="ok")
        for stateless, assumptions in [(None, True), (True, "false")]:
            with self.subTest(stateless=stateless, assumptions=assumptions):
                code, row, _ = self.compare("no_states", ok, ok, ok, stateless=stateless,
                                            assumptions=assumptions)
                self.assertEqual(row["class"], "protocol_error")
                self.assertEqual(code, 1)

    def test_assumption_only_verdicts_preserve_both_truth_values(self):
        for holds, kind, verdict in [(True, "ok", "safe"), (False, "assumption", "unsafe")]:
            outcome = dict(kind=kind)
            with self.subTest(holds=holds):
                code, row, _ = self.compare("no_states", outcome, outcome, outcome, floor=1,
                                            stateless=True, assumptions=holds)
                self.assertEqual(code, 0)
                self.assertEqual(row["class"], "agree")
                self.assertEqual(row["lean"]["verdict"], verdict)

    def test_disagreements(self):
        error = dict(kind="error", cause="empty_init", message="no initial state was generated")
        ok = dict(kind="ok")
        for verdict, reports in [
            ("safe", (error, None, ok)),
            ("empty_init", (error, None, ok)),
            ("empty_init", (None, dict(error, cause="internal"), error)),
            ("empty_init", (error, {}, None)),
            ("safe", (error, error, error)),
            ("empty_init", (ok, ok, ok)),
        ]:
            with self.subTest(verdict=verdict, reports=reports):
                code, row, summary = self.compare(verdict, *reports)
                self.assertEqual(row["class"], "disagree")
                self.assertEqual(code, 1)
                self.assertEqual(summary["disagree"], 1)
                modes = ("plain", "vm", "reduce")
                timeouts = [mode for mode, report in zip(modes, reports) if report is None]
                if timeouts:
                    self.assertEqual(row["timeouts"], timeouts)
                    self.assertEqual(summary["spock_timeout"], 1)

    def test_wrong_lean_exit_fails_even_without_agreement_floor(self):
        ok = dict(kind="ok")
        for verdict, status in [("empty_init", 0), ("empty_init", 1), ("safe", 150),
                                ("unsafe", 1), ("no_states", 1)]:
            with self.subTest(verdict=verdict, status=status):
                code, row, summary = self.compare(verdict, ok, ok, ok, floor=0, lean_exit=status,
                                                  stateless=verdict == "no_states")
                self.assertEqual(code, 1)
                self.assertEqual(row["class"], "protocol_error")
                self.assertEqual(summary["protocol_error"], 1)
                self.assertEqual(summary["lean_unknown"], 0)
                for mode in ("plain", "vm", "reduce"):
                    self.assertEqual(row[mode]["outcome"], ok)

    def test_unknown_is_inconclusive(self):
        code, row, summary = self.compare("unknown", None, None, None)
        self.assertEqual(code, 0)
        self.assertEqual(row["class"], "lean_unknown")
        self.assertEqual(summary["lean_unknown"], 1)

    def test_timeout_without_disagreement_is_not_agreement(self):
        ok = dict(kind="ok")
        code, row, summary = self.compare("safe", ok, None, ok)
        self.assertEqual(code, 0)
        self.assertEqual(row["class"], "spock_timeout")
        self.assertEqual(row["timeouts"], ["vm"])
        self.assertEqual(row["plain"]["outcome"], ok)
        self.assertEqual(summary["agree"], 0)
        self.assertEqual(summary["spock_timeout"], 1)

    def test_missing_model_cannot_meet_agreement_floor(self):
        code, row, _ = self.compare("missing", None, None, None, floor=1)
        self.assertEqual(code, 1)
        self.assertEqual(row["class"], "lean_unknown")

    def test_empty_init_depends_on_the_cause_not_the_message(self):
        error = dict(kind="error", cause="empty_init", message="different wording")
        code, row, summary = self.compare("empty_init", error, error, error)
        self.assertEqual(row["class"], "empty_init")
        self.assertEqual(code, 0)
        self.assertEqual(summary["agree"], 0)
        internal = dict(kind="error", cause="internal", message="no initial state was generated")
        code, row, _ = self.compare("empty_init", internal, internal, internal)
        self.assertEqual(row["class"], "disagree")
        self.assertEqual(code, 1)


if __name__ == "__main__":
    unittest.main()
