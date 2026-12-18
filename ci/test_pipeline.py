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
        cls.build = files[".github/actions/pipeline-build/action.yml"]
        cls.lean_full = files[".github/workflows/lean-full.yml"]["jobs"]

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

    def test_release_build_runs_after_dependency_restore(self):
        steps = self.jobs["build"]["steps"]
        cache, = [s for s in steps if s.get("uses", "").startswith("Swatinem/rust-cache@")]
        self.assertEqual(cache["with"]["cache-workspace-crates"], "false")
        self.assertEqual(cache["with"]["cache-bin"], "false")
        build, = [s for s in steps if "cargo +1.97 build --locked --release -p spock-cli" in s.get("run", "")]
        self.assertLess(steps.index(cache), steps.index(build))
        self.assertNotIn("if", build)
        self.assertIn("cargo +1.97 build --locked --release -p spock_engine --example walk_dump", build["run"])

    def test_packaging_rejects_each_substituted_release_binary(self):
        steps = self.jobs["build"]["steps"]
        record, = [s for s in steps if "> \"$RUNNER_TEMP/release.sha256\"" in s.get("run", "")]
        package, = [s for s in steps if "tar -cf pipeline.tar" in s.get("run", "")]

        def run(step):
            return subprocess.run(["bash", "-eo", "pipefail", "-c", step["run"]], cwd=self.root,
                                  env={**os.environ, "RUNNER_TEMP": str(self.root)},
                                  capture_output=True, text=True)

        for name in ("ast", "ir", "src"):
            (self.root / name).mkdir()
        for name in ("specs.txt", "graphs.jsonl", "corpus.tar"):
            (self.root / name).write_text("fixture")
        release = self.root / "spock/target/release"
        targets = [release / "spock", release / "examples/walk_dump"]
        for path in [*targets, self.root / "formal/Pipeline/.lake/build/bin/pipeline",
                     *(release / "examples" / name for name in ("ast_dump", "ir_dump", "surface_ast_dump"))]:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("#!/bin/sh\necho original\n")
            path.chmod(0o755)

        run(record).check_returncode()
        run(package).check_returncode()
        archive = self.root / "pipeline.tar"
        archive.unlink()
        for path in targets:
            with self.subTest(binary=path.name):
                original = path.read_bytes()
                # Same permissions, size and version output, different contents.
                path.write_bytes(original.replace(b"echo ", b"echo\t"))
                result = run(package)
                path.write_bytes(original)
                self.assertNotEqual(result.returncode, 0, f"packaged substituted {path.name}")
                self.assertIn(f"{path.name}: FAILED", result.stdout)
                self.assertFalse(archive.exists())

    def step(self, fragment, action=None):
        steps = (action or self.build)["runs"]["steps"]
        step, = [step for step in steps if fragment in step.get("name", "")]
        return step

    def test_heavy_steps_run_unless_heavy_is_false(self):
        # pipeline.yml passes no `heavy`, so the default must keep every nightly check on.
        self.assertEqual(self.build["inputs"]["heavy"]["default"], "true")
        steps = self.build["runs"]["steps"]
        heavy = [step for step in steps if step.get("if") == "inputs.heavy != 'false'"]
        self.assertEqual(len(heavy), 3)
        runs = "\n".join(step["run"] for step in heavy)
        for command in ("lake build Pipeline.Proofs.Big Pipeline.Proofs.Nightly",
                        "lake env lean scripts/axioms_nightly.lean",
                        "scripts/proofcert_ewd998.py 4", "scripts/proofcert_model.lean",
                        "scripts/proofcert_shallow.lean ewd998", "scripts/proofcert_shallow.lean lock_hs"):
            self.assertIn(command, runs)
        light = [step for step in steps if step not in heavy]
        self.assertTrue(any("lake env lean scripts/axioms.lean" in step.get("run", "") for step in light))
        for step in light:
            self.assertNotIn("heavy", step.get("if", ""), step.get("name"))
        for job in self.jobs.values():
            for step in job.get("steps", []):
                if step.get("uses") == "./.github/actions/pipeline-build":
                    self.assertNotIn("heavy", step.get("with", {}))

    def run_step(self, fragment, files, build_output="", action=None):
        """Run an action step's script in a scratch package with a recording `lake` stub."""
        package = self.root / "package"
        (package / "scripts").mkdir(parents=True)
        for name in files:
            (package / name).write_text("")
        (package / "build.log").write_text("")
        bin = self.root / "bin"
        bin.mkdir()
        stub = bin / "lake"
        stub.write_text('#!/bin/bash\necho "lake $*" >> "$CALLS"\n'
                        '[[ $1 == build ]] && printf "%s" "$BUILD_OUTPUT"\nexit 0\n')
        stub.chmod(0o755)
        script = self.step(fragment, action)["run"]
        calls = self.root / "calls"
        result = subprocess.run(
            ["bash", "-eo", "pipefail", "-c", script], cwd=package, text=True, capture_output=True,
            env={**os.environ, "PATH": f"{bin}:{os.environ['PATH']}", "CALLS": str(calls),
                 "BUILD_OUTPUT": build_output})
        return result, calls.read_text().splitlines() if calls.exists() else []

    SORRY = "warning: Pipeline/Proofs/IRLive.lean:60:2: declaration uses 'sorry'\n"
    NIGHTLY = "scripts/axioms_nightly.lean"

    def test_a_sorry_in_a_nightly_module_fails_the_heavy_step(self):
        for output, ok in (("", True), (self.SORRY, False), ("depends on axioms: [sorryAx]\n", False)):
            with self.subTest(output=output):
                self.tearDown_scratch()
                result, calls = self.run_step("the long compiled runs", [self.NIGHTLY], output)
                self.assertEqual(result.returncode == 0, ok, result.stdout + result.stderr)
                self.assertEqual("lake env lean scripts/axioms_nightly.lean" in calls, ok)

    def test_pinned_checkout_keeps_its_original_build_sequence(self):
        # Before the split axioms.lean imported Proofs.Big and there was no nightly audit.
        result, calls = self.run_step("no sorry;", [])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(calls, ["lake build Pipeline.Proofs.Big", "lake env lean scripts/axioms.lean"])
        self.tearDown_scratch()
        result, calls = self.run_step("the long compiled runs", [])
        self.assertEqual((result.returncode, calls), (0, []))
        self.tearDown_scratch()
        result, calls = self.run_step("no sorry;", [self.NIGHTLY])
        self.assertEqual(calls, ["lake env lean scripts/axioms.lean"])

    def tearDown_scratch(self):
        import shutil
        for name in ("package", "bin", "calls"):
            path = self.root / name
            if path.is_dir():
                shutil.rmtree(path)
            elif path.exists():
                path.unlink()

    def test_lane_build_skips_the_heavy_steps(self):
        steps = [step for step in self.lean_full["build"]["steps"]
                 if step.get("uses") == "./.github/actions/pipeline-build"]
        self.assertEqual([step["with"].get("heavy") for step in steps], ["false"])

    def test_every_nightly_module_is_imported_by_the_nightly_audit_and_not_by_the_default_build(self):
        package = Path("formal/Pipeline")
        root = (package / "Pipeline.lean").read_text()
        nightly = (package / "Pipeline/Proofs/Nightly.lean").read_text()
        audit = (package / "scripts/axioms_nightly.lean").read_text()
        light = (package / "scripts/axioms.lean").read_text()
        for module in ("IRLive", "IRLiveNative", "ElabRefineIRNative"):
            line = f"import Pipeline.Proofs.{module}\n"
            self.assertIn(line, nightly)
            self.assertNotIn(line, root)
        self.assertNotIn("Pipeline.Proofs.Nightly", root)
        for line in ("import Pipeline.Proofs.Big\n", "import Pipeline.Proofs.Nightly\n"):
            self.assertIn(line, audit)
            self.assertNotIn(line, light)

    def test_all_checks_are_required(self):
        self.assertIn("pipeline-required", self.jobs)
        required = self.jobs["pipeline-required"]
        # `fuzz` is a dispatch-only, continue-on-error campaign. The aggregate demands "success" of
        # every need, so a nightly run (fuzz skipped) would fail, and a fuzz finding must never
        # fail or un-memoise the required checks. scan-logs still waits for it.
        self.assertEqual(set(required["needs"]), self.jobs.keys() - {"pipeline-required", "scan-logs", "fuzz"})
        self.assertEqual(self.jobs["scan-logs"]["needs"].count("fuzz"), 1)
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
