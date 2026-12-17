"""Exercise the pipeline's actual result check before a passing memo is written."""

import json
import os
import subprocess
import unittest

from test_workflow_env import workflows


class Pipeline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = workflows()[".github/workflows/pipeline.yml"]["jobs"]

    def test_all_checks_are_required(self):
        self.assertIn("pipeline-required", self.jobs)
        required = self.jobs["pipeline-required"]
        self.assertEqual(set(required["needs"]), self.jobs.keys() - {"pipeline-required", "scan-logs"})
        for job in set(required["needs"]) - {"memo", "build"}:
            self.assertEqual(self.jobs[job]["needs"], "build", job)
            self.assertNotIn("if", self.jobs[job], job)

    def test_only_complete_success_can_write_a_memo(self):
        required = self.jobs["pipeline-required"]
        steps = required["steps"]
        guard, = [step for step in steps if "NEEDS" in step.get("env", {})]
        self.assertLess(steps.index(guard), next(i for i, s in enumerate(steps) if "memo.txt" in s.get("run", "")))
        needs = {job: {"result": "success"} for job in required["needs"]}
        needs["memo"]["outputs"] = {"hit": "false"}

        def accepts():
            result = subprocess.run(["bash", "-eo", "pipefail", "-c", guard["run"]],
                                    env={**os.environ, "NEEDS": json.dumps(needs)}, capture_output=True)
            return result.returncode == 0

        self.assertTrue(accepts())
        for job, data in needs.items():
            for result in ("failure", "cancelled", "skipped"):
                with self.subTest(job=job, result=result):
                    data["result"] = result
                    self.assertFalse(accepts())
            data["result"] = "success"
