"""Regression tests for the experimental fragment run and required check."""

import json
import os
from pathlib import Path
import re
import subprocess
import textwrap
import unittest
from unittest.mock import patch

import fragment
import fragment_push


HEAD = "a" * 40
OTHER = "b" * 40


class FragmentGate(unittest.TestCase):
    def required(self, result: str | None, checked: str = HEAD, other: str = "skipped") -> bool:
        gate = Path(".github/workflows/gate.yml").read_text()
        block = gate.split("\n  required:\n")[1].split("\n  remember:\n")[0]
        script, = re.findall(r"        run: \|\n((?:          .*\n)+)", block)
        needs = {"changes": {"result": "success"}, "spock": {"result": other}}
        if result:
            needs["fragment"] = {"result": result, "outputs": {"checked": checked}}
        completed = subprocess.run(
            ["bash", "-eo", "pipefail", "-c", textwrap.dedent(script)],
            env={**os.environ, "NEEDS": json.dumps(needs), "EXPECTED": HEAD},
            capture_output=True, text=True)
        self.assertIn(completed.returncode, (0, 1), completed.stderr)
        return completed.returncode == 0

    def test_exact_head_with_path_skips(self):
        self.assertTrue(self.required("success"))
        self.assertFalse(self.required("success", other="failure"))

    def test_no_missing_or_skipped_fragment(self):
        for result in (None, "skipped", "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required(result))

    def test_no_empty_or_stale_success(self):
        for sha in ("", OTHER):
            with self.subTest(sha=sha):
                self.assertFalse(self.required("success", sha))


class PushEvidence(unittest.TestCase):
    def setUp(self):
        self.run = dict(id=7, run_number=2, run_attempt=3, status="completed",
                        conclusion="success", path=".github/workflows/fragment.yml",
                        event="push", head_repository=dict(full_name="owner/repo"),
                        head_branch="codex/nested/lane", head_sha=HEAD)
        self.step = dict(name="Check complete experimental fragment", conclusion="success")
        self.job = dict(name="build", conclusion="success", head_sha=HEAD, steps=[self.step])

    def check(self, runs: list[dict], jobs: list[dict]) -> bool | None:
        responses = {
            f"actions/runs?event=push&branch=codex%2Fnested%2Flane&head_sha={HEAD}&per_page=100":
                dict(total_count=len(runs), workflow_runs=runs),
            "actions/runs/7/attempts/3/jobs?per_page=100": dict(jobs=jobs),
        }
        with patch.object(fragment_push, "api", side_effect=responses.__getitem__):
            return fragment_push.passed("owner/repo", "codex/nested/lane", HEAD)

    def test_exact_attempt_only(self):
        self.assertTrue(self.check([self.run], [self.job]))
        self.assertIsNone(self.check([], []))
        self.assertIsNone(self.check([dict(self.run, path=".github/workflows/gate.yml")], []))
        old = dict(self.run, run_number=1)
        pending = dict(self.run, status="queued", conclusion=None)
        self.assertFalse(self.check([old, pending], [self.job]))
        for conclusion in ("failure", "cancelled", "skipped", "neutral"):
            with self.subTest(conclusion=conclusion), self.assertRaises(SystemExit):
                self.check([old, dict(self.run, conclusion=conclusion)], [self.job])

    def test_wrong_push_identity(self):
        for change in (dict(head_sha=OTHER), dict(event="pull_request"), dict(head_branch="claude/lane"),
                       dict(head_repository=dict(full_name="fork/repo"))):
            with self.subTest(change=change), self.assertRaises(SystemExit):
                self.check([dict(self.run, **change)], [self.job])

    def test_workflow_success_cannot_hide_a_missing_or_unsuccessful_execution(self):
        for jobs in ([], [dict(self.job, head_sha=OTHER)], [dict(self.job, conclusion="skipped")],
                     [dict(self.job, steps=[])],
                     [dict(self.job, steps=[dict(self.step, conclusion="skipped")])],
                     [dict(self.job, steps=[dict(self.step, conclusion="failure")])]):
            with self.subTest(jobs=jobs), self.assertRaises(SystemExit):
                self.check([self.run], jobs)


class Transcript(unittest.TestCase):
    def setUp(self):
        self.exporter = "/work/spock/target/release/examples/surface_ast_dump"
        self.command = ("lake env lean -j1 --run scripts/FragmentTest.lean --experimental-fragment "
                        f"'{self.exporter}' 'complete'")
        self.names = ["Pipeline.Surface.Tr.Fragment.wellFormed_file", "Surface.Check.Ty.beq_iff_eq"]
        self.log = "\n".join([
            "info: 'TypedTLA.type_soundness' depends on axioms: [propext, Quot.sound]",
            self.command,
            f"{self.names[0]}: [propext, Classical.choice, Quot.sound]",
            f"{self.names[1]}: [propext]",
            Path("ci/fragment_expected.txt").read_text(),
        ])

    def test_complete_only(self):
        self.assertEqual(len(fragment.check(self.log, self.exporter, self.names)), 2)
        for bad in (self.log.replace("complete", "controls"), self.log.replace(self.exporter, "old"),
                    self.log.replace(self.command, ""), self.command + "\n" + self.log,
                    "effect threaded accept ok\n" + self.log):
            with self.assertRaises(ValueError):
                fragment.check(bad, self.exporter, self.names)

    def test_trust_and_audit_identity(self):
        for bad in (self.log.replace("propext, Quot.sound", "unsafeAxiom"),
                    self.log.replace("[propext]", "[native_decide]"),
                    self.log.replace(self.names[1], self.names[0]),
                    "declaration uses 'sorry'\n" + self.log, "sorryAx\n" + self.log):
            with self.assertRaises(ValueError):
                fragment.check(bad, self.exporter, self.names)

    def test_changed_controls_even_with_same_count(self):
        for control in ("rejected depth 17", "bounds valid", "same-type E[0]", "bare Some Front.run",
                        "effect threaded accept ok", "effect receiver trFx refused"):
            with self.subTest(control=control), self.assertRaises(ValueError):
                fragment.check(self.log.replace(control, "rejected keyword"), self.exporter, self.names)
        with self.assertRaises(ValueError):
            fragment.check(self.log + "rejected depth 17\n", self.exporter, self.names)
