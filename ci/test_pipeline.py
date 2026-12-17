"""Exercise the pipeline's cache boundaries and passing memo guard."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_workflow_env import workflows


class Pipeline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        files = workflows()
        cls.jobs = files[".github/workflows/pipeline.yml"]["jobs"]
        cls.lean = files[".github/actions/lean/action.yml"]["runs"]["steps"]

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True)

    def output(self, step, **env):
        path = self.root / "outputs"
        path.write_text("")
        subprocess.run(["bash", "-eo", "pipefail", "-c", step["run"]], cwd=self.root,
                       env={**os.environ, "GITHUB_OUTPUT": str(path), **env}, check=True)
        return path.read_text().strip()

    def test_pipeline_restore_scope(self):
        scope, = [step for step in self.lean if step.get("id") == "scope"]
        clients = [step for step in self.lean if step.get("uses", "").startswith("actions/cache")]
        self.assertEqual(len(clients), 2)
        for step in clients:
            self.assertEqual(step["with"]["restore-keys"], "${{ steps.scope.outputs.prefix }}")
            self.assertTrue(step["with"]["key"].startswith(step["with"]["restore-keys"]))
            self.assertTrue("inputs.save == 'true'" in step["if"] or "inputs.save != 'off'" in step["if"])

        self.git("init", "-q")
        package = self.root / "formal/Pipeline"
        package.mkdir(parents=True)

        def prefix(name):
            (package / name).write_text("changed")
            self.git("add", "formal")
            return self.output(scope, PACKAGE="pipeline")

        previous = self.output(scope, PACKAGE="pipeline")
        self.assertEqual(prefix("Proof.lean"), previous)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            current = prefix(name)
            self.assertNotEqual(previous, current, name)
            previous = current
        self.assertEqual(self.output(scope, PACKAGE="surface"), "prefix=lake-surface-")

    def test_release_only_reuses_matching_build_inputs(self):
        steps = self.jobs["build"]["steps"]
        key, = [step for step in steps if step.get("id") == "release-key"]
        cache, = [step for step in steps if step.get("id") == "release"]
        self.assertEqual(cache["with"]["key"], "${{ steps.release-key.outputs.key }}")
        self.assertNotIn("restore-keys", cache["with"])
        self.assertEqual(set(cache["with"]["path"].splitlines()), {
            "spock/target/release/spock", "spock/target/release/examples/walk_dump"})

        self.git("init", "-q")
        # The key only queries the compiler version. Don't install a toolchain for this test.
        compiler = self.root / "rustc"
        compiler.write_text('#!/bin/sh\necho "$VERSION"\n')
        compiler.chmod(0o755)

        def release(version="1.97"):
            return self.output(key, PATH=f"{self.root}:{os.environ['PATH']}", VERSION=version,
                               ImageOS="ubuntu", ImageVersion="1", RUNNER_ARCH="X64")

        def change(name):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("changed")
            self.git("add", name)
            self.git("-c", "user.name=CI", "-c", "user.email=ci@example.org",
                     "-c", "commit.gpgSign=false", "commit", "-qm", name)
            return release()

        previous = change("spock/Cargo.lock")
        self.assertEqual(change("formal/Pipeline/Proof.lean"), previous)
        self.assertNotEqual(release("1.98"), previous)
        for name in ("spock/src/lib.rs", "tools/spock/walk_dump.rs", ".cargo/config.toml",
                     ".github/workflows/pipeline.yml"):
            current = change(name)
            self.assertNotEqual(previous, current, name)
            previous = current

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
