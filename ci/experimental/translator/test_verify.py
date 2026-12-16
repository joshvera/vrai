"""Offline refusal controls. No service launch, network or Lean build."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify as v


class Limits(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.group = Path(self.tmp.name)
        (self.group / "memory.max").write_text("12884901888\n")
        (self.group / "memory.swap.max").write_text("0\n")
        (self.group / "memory.swap.current").write_text("0\n")
        (self.group / "memory.events").write_text("oom 0\noom_kill 0\n")
        self.args = [
            1001,
            "CapEff:\t0000\nNoNewPrivs:\t1\n",
            "0::/system.slice/translator-probe.service\n",
            "0 1 0:1 / /sys/fs/cgroup ro - cgroup2 cgroup ro",
            self.group,
        ]

    def test_exact_service(self) -> None:
        v.check_limits(*self.args)

    def test_wrong_service_or_privileges(self) -> None:
        for index, value in [
            (0, 0),
            (1, "CapEff: 0\nNoNewPrivs: 0"),
            (1, "CapEff: 1\nNoNewPrivs: 1"),
            (2, "0::/"),
            (3, "0 1 0:1 / /sys/fs/cgroup ro - cgroup cgroup ro"),
        ]:
            with self.subTest(index=index, value=value), self.assertRaises(ValueError):
                args = self.args.copy()
                args[index] = value
                v.check_limits(*args)

    def test_missing_limit(self) -> None:
        with self.assertRaises(FileNotFoundError):
            v.check_limits(*self.args[:-1], self.group / "missing")

    def test_limits_and_oom(self) -> None:
        for name, value in [
            ("memory.max", "max"),
            ("memory.max", "12884901889"),
            ("memory.swap.max", "1"),
            ("memory.swap.max", "max"),
            ("memory.swap.current", "1"),
            ("memory.events", "oom 1\noom_kill 0"),
        ]:
            f = self.group / name
            saved = f.read_bytes()
            f.write_text(value)
            with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                v.check_limits(*self.args)
            f.write_bytes(saved)

    def test_fail_before_work(self) -> None:
        with patch.object(v, "verify_service", side_effect=ValueError), patch.object(v, "prepare") as prep:
            with self.assertRaises(ValueError):
                v.run(self.group)
            prep.assert_not_called()


class Evidence(unittest.TestCase):
    kernel = (
        "'Probe273.concrete' does not depend on any axioms\n"
        "'Probe273.certified' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    )

    def test_service_checks_gate_each_result(self) -> None:
        # Simulate the command and service boundaries, then collect the actual summaries.
        for runtime_check, final_check, kernel, phase, confirmed in [
            (ValueError, None, self.kernel, "runtime_limits", False),
            (None, ValueError, self.kernel, "final_limits", True),
            (None, None, "", "kernel_report", True),
        ]:
            with self.subTest(phase=phase), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                work = root / "translator-work"
                work.mkdir()
                commands = []

                def invoke(*args: str) -> str:
                    commands.append(args[-1])
                    return v.RUNTIME if args[-1] == "Runtime.lean" else kernel

                with patch.object(v, "verify_service", side_effect=[runtime_check, final_check]):
                    with self.assertRaises(ValueError):
                        v.check_results(work, invoke)
                if not confirmed:
                    self.assertEqual(commands, ["Runtime.lean"])
                with contextlib.redirect_stdout(io.StringIO()):
                    v.evidence(root, "failure")
                public = root / "translator-public"
                setup = (public / "setup.log").read_text()
                self.assertIn(f"INCOMPLETE {phase}\n", setup)
                self.assertNotIn("PASS limits", setup)
                self.assertNotIn("Verified cgroup", setup)
                self.assertEqual((public / "runtime.log").read_text() == v.RUNTIME, confirmed)
                self.assertIn("unconfirmed", (public / "kernel.log").read_text())

    def test_kernel_failure_labels_preserve_only_runtime(self) -> None:
        header = b"Kernel.lean:8:55: error: "
        timeout = header + b"(kernel) deterministic timeout"
        for code, output, service, phase in [
            (1, timeout, None, "kernel_timeout_text"),
            (1, header + b"maximum recursion depth has been reached", None, "kernel_depth_text"),
            (1, header + b"(kernel) excessive memory consumption detected", None, "kernel_memory_text"),
            (1, header + b"Tactic `rfl` failed", ValueError, "final_limits"),
            (1, b"unknown", None, "kernel_exit"),
            (1, b"x" * 8192 + b"\n" + timeout, None, "kernel_exit"),
            (-9, timeout, None, "kernel_signal"),
            (1, timeout, ValueError, "final_limits"),
        ]:
            with self.subTest(phase=phase), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                work = root / "translator-work"
                work.mkdir()

                def invoke(*args: str) -> str:
                    if args[-1] == "Runtime.lean":
                        return v.RUNTIME
                    self.assertEqual(args, ("Kernel.lean",))
                    raise subprocess.CalledProcessError(code, args, output=output + b"\nprivate diagnostic")

                with patch.object(v, "verify_service", side_effect=[None, service]):
                    with self.assertRaises(service or subprocess.CalledProcessError):
                        v.check_results(work, invoke)
                with contextlib.redirect_stdout(io.StringIO()) as stream:
                    v.evidence(root, "failure")
                public = root / "translator-public"
                setup = (public / "setup.log").read_text()
                self.assertEqual(setup.splitlines()[-1], f"INCOMPLETE {phase}")
                self.assertNotIn("PASS limits", setup)
                self.assertEqual((public / "runtime.log").read_text(), v.RUNTIME)
                self.assertEqual((public / "kernel.log").read_text(), "Kernel proof unconfirmed\n")
                self.assertNotIn("private diagnostic", stream.getvalue())

    def test_outer_diagnostic_preserves_the_original_failure(self) -> None:
        controls = "'Probe273.outerControls' does not depend on any axioms\n"
        proof = "'Probe273.outerOk' does not depend on any axioms\n"
        header = b"Outer.lean:19:55: error: Tactic `rfl` failed: private diagnostic"
        boundary = controls.encode() + b"Outer.lean:19:1: error(" + b"x" * 8092 + b"): Tactic `rfl` failed"
        self.assertEqual(len(boundary), 8192)
        for result, service, diagnostic in [
            (boundary, None, "DIAGNOSTIC outer rfl error text\n"),
            (boundary + b": detail", None, "DIAGNOSTIC outer rfl error text\n"),
            (boundary + b" detail", None, "DIAGNOSTIC outer rfl error text\n"),
            (boundary + b"ness:", None, ""),
            (boundary.replace(b"error(", b"error(x"), None, ""),
            (controls + proof, None, "DIAGNOSTIC outer ok by reflexivity\n"),
            (controls.encode() + header, None, "DIAGNOSTIC outer rfl error text\n"),
            (header, None, ""),
            (controls.encode() + header.replace(b"failed:", b"failedness:"), None, ""),
            (controls.encode() + b"unrelated\n" + header, None, ""),
            (controls, None, ""),
            (OSError("private diagnostic"), None, ""),
            (proof + controls, None, ""),
            (controls + proof + "private diagnostic\n", None, ""),
            (
                controls + proof.replace("does not depend on any axioms", "depends on axioms: [sorryAx]"),
                None,
                "",
            ),
            (controls + proof, ValueError, ""),
            (controls.encode() + header, ValueError, ""),
        ]:
            with self.subTest(result=result, service=service), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                work = root / "translator-work"
                work.mkdir()
                original = subprocess.CalledProcessError(
                    1, ["Kernel.lean"], output=b"Kernel.lean:8:55: error: Tactic `rfl` failed: equality lhs"
                )
                commands = []

                def invoke(*args: str) -> str:
                    commands.append(args[-1])
                    if args[-1] == "Runtime.lean":
                        return v.RUNTIME
                    if args[-1] == "Kernel.lean":
                        raise original
                    if isinstance(result, OSError):
                        raise result
                    if isinstance(result, bytes):
                        raise subprocess.CalledProcessError(1, args, output=result)
                    return result

                with patch.object(v, "verify_service", side_effect=[None, None, service]):
                    with self.assertRaises(subprocess.CalledProcessError) as caught:
                        v.check_results(work, invoke)
                self.assertIs(caught.exception, original)
                self.assertEqual(commands, ["Runtime.lean", "Kernel.lean", "Outer.lean"])
                self.assertFalse((work / "kernel.out").exists())
                with self.assertRaises(ValueError):
                    v.summaries((work / "phase").read_text(), True, v.RUNTIME, self.kernel)
                with contextlib.redirect_stdout(io.StringIO()) as stream:
                    v.evidence(root, "failure")
                public = root / "translator-public"
                phase = "final_limits" if service else "kernel_rfl_text"
                setup = (
                    "PASS inputs\nPASS compiler\nPASS imports\nPASS controls\n" + f"INCOMPLETE {phase}\n"
                )
                self.assertEqual((public / "setup.log").read_text(), setup)
                self.assertEqual((public / "runtime.log").read_text(), v.RUNTIME)
                self.assertEqual(
                    (public / "kernel.log").read_text(), "Kernel proof unconfirmed\n" + diagnostic
                )
                self.assertNotIn("private diagnostic", stream.getvalue())

    def test_diagnostic_cannot_authorize_success_or_publish_free_text(self) -> None:
        for phase, success in [("kernel_exit", True), ("kernel_exit\nextra", False)]:
            with self.assertRaises(ValueError):
                v.summaries(phase, success, v.RUNTIME, self.kernel)

    def test_unsuccessful_service_exit_with_both_outputs(self) -> None:
        logs = v.summaries("complete", False, v.RUNTIME, self.kernel)
        self.assertIn("INCOMPLETE service exit", logs["setup.log"])
        self.assertNotIn("PASS limits", logs["setup.log"])
        self.assertEqual(logs["runtime.log"], v.RUNTIME)
        self.assertIn("unconfirmed", logs["kernel.log"])

    def test_reject_missing_or_unexpected_evidence(self) -> None:
        for runtime, kernel in [
            ("", self.kernel),
            (v.RUNTIME * 2, self.kernel),
            (v.RUNTIME, ""),
            (v.RUNTIME, self.kernel + "diagnostic\n"),
        ]:
            with self.assertRaises(ValueError):
                v.summaries("complete", True, runtime, kernel)

    def test_phase_alone_cannot_certify_runtime(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            work = root / "translator-work"
            work.mkdir()
            (work / "phase").write_text("kernel")
            with self.assertRaises(ValueError):
                v.evidence(root, "failure")

    def test_inputs(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            self.assertEqual(len(v.prepare(Path(work))), 139)
            proofs = v.ROOT / "formal/experimental/translator"
            self.assertEqual(len(list(proofs.glob("*.lean"))), 8)
            for path in proofs.glob("*.lean"):
                self.assertEqual((Path(work) / path.name).read_bytes(), path.read_bytes())
        with self.assertRaises(ValueError):
            v.pinned((v.HERE / "inputs.sha256").read_bytes() + b"\n", v.INPUTS)

    def test_graph_preserves_original_scalar_capture(self) -> None:
        # Spock 0.18 adds type_params to functions. Undo only that schema change
        # and compare with the scalar "two" capture pinned in FragmentScalarPins.
        graph = json.loads((v.HERE / "graph.json").read_bytes())
        functions = graph["files"][0]["ast"]["items"][2]["Impl"]["items"]
        for function in functions:
            self.assertEqual(function.pop("type_params", None), [])
        original = json.dumps(graph, sort_keys=True, separators=(",", ":")) + "\n"
        self.assertEqual(
            hashlib.sha256(original.encode()).hexdigest(),
            "155efd4199908098adde62a92e47144f616353667d7d022d134f6497957fd476",
        )

    def test_prepare_rejects_stale_toolchain_and_modified_inv(self) -> None:
        source = v.source
        for name, replacement in (
            ("Pipeline/lean-toolchain", b"leanprover/lean4:v4.36.0\n"),
            ("Pipeline/Pipeline/IR/Inv.lean", source("Pipeline/Pipeline/IR/Inv.lean") + b"\n"),
        ):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as work:
                with patch.object(v, "source", lambda path: replacement if path == name else source(path)):
                    with self.assertRaises(ValueError):
                        v.prepare(Path(work))

    def test_stable_compiler_identity(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "lean.tar.zst").write_bytes(b"fixture")
            with (
                patch.object(v, "LINUX", hashlib.sha256(b"fixture").hexdigest()),
                patch.object(subprocess, "run"),
                patch.object(subprocess, "check_output", side_effect=[
                    b"8ace68f13a4e75a6379035dc8cb6366221ca8c1d\n", b"Lean (version 4.37.0, fixture)",
                ]),
            ):
                self.assertEqual(v.provision(work), work / "lean-4.37.0-linux/bin/lean")

    def test_bad_release_never_reaches_tar(self) -> None:
        with tempfile.TemporaryDirectory() as work, patch.object(subprocess, "run") as command:
            (Path(work) / "lean.tar.zst").write_bytes(b"wrong archive")
            with self.assertRaises(ValueError):
                v.provision(Path(work))
            command.assert_called_once()
            self.assertEqual(command.call_args.args[0][0], "curl")

    def test_compiler_checkpoint_never_confirms_compiler(self) -> None:
        digest = hashlib.sha256(b"fixture").hexdigest()
        good_git = b"8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
        for case, error, phase in [
            ("curl", subprocess.CalledProcessError, "compiler"),
            ("missing", FileNotFoundError, "compiler_after_curl"),
            ("digest", ValueError, "compiler_after_curl"),
            ("githash", ValueError, "compiler_after_curl"),
            ("version", ValueError, "compiler_after_curl"),
        ]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                work = root / "translator-work"
                work.mkdir()
                v.begin(work, "compiler")
                if case != "missing":
                    (work / "lean.tar.zst").write_bytes(b"bad" if case == "digest" else b"fixture")
                failure = subprocess.CalledProcessError(1, "curl") if case == "curl" else None
                identity = [
                    b"wrong" if case == "githash" else good_git,
                    b"Lean (version 4.37.0-rc1, fixture)" if case == "version" else b"Lean (version 4.37.0, fixture)",
                ]
                with (
                    patch.object(v, "LINUX", digest),
                    patch.object(subprocess, "run", side_effect=failure),
                    patch.object(subprocess, "check_output", side_effect=identity),
                    self.assertRaises(error),
                ):
                    v.provision(work)
                with contextlib.redirect_stdout(io.StringIO()):
                    v.evidence(root, "failure")
                setup = (root / "translator-public/setup.log").read_text()
                self.assertEqual(setup, f"PASS inputs\nINCOMPLETE {phase}\n")
                with self.assertRaises(ValueError):
                    v.summaries(phase, True, v.RUNTIME, self.kernel)

    def test_interrupted_curl_marker_keeps_last_committed_phase(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory) / "translator-work"
            work.mkdir()
            v.begin(work, "compiler")
            (work / "lean.tar.zst").write_bytes(b"bad")
            with (
                patch.object(subprocess, "run"),
                patch.object(Path, "replace", side_effect=OSError("interrupted")),
                self.assertRaises((OSError, ValueError)) as caught,
            ):
                v.provision(work)
            self.assertEqual(str(caught.exception), "interrupted")
            with contextlib.redirect_stdout(io.StringIO()):
                v.evidence(Path(directory), "failure")
            setup = (Path(directory) / "translator-public/setup.log").read_text()
            self.assertEqual(setup, "PASS inputs\nINCOMPLETE compiler\n")

    def test_kernel_requires_both_reports(self) -> None:
        names = ("Probe273.concrete", "Probe273.certified")
        a = "'Probe273.concrete' does not depend on any axioms\n"
        b = "'Probe273.certified' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        v.check_axioms(a + b, names)
        for text in [
            a,
            b + a,
            a + a,
            a + b + b,
            a + b.replace("propext", "sorryAx"),
            a + b.replace("propext", "Lean.trustCompiler"),
            a + b + "unexpected",
        ]:
            with self.assertRaises(ValueError):
                v.check_axioms(text, names)

    def test_incomplete_or_inconsistent(self) -> None:
        for phase, success in [("runtime", True), ("kernel", True), ("complete", False), ("?", False)]:
            with self.assertRaises(ValueError):
                v.summaries(phase, success)
        self.assertIn("unconfirmed", v.summaries("runtime", False)["runtime.log"])
        self.assertIn("PASS concrete", v.summaries("complete", True, v.RUNTIME, self.kernel)["kernel.log"])

    def test_kernel_failure_preserves_runtime_only(self) -> None:
        with (
            tempfile.TemporaryDirectory() as directory,
            contextlib.redirect_stdout(io.StringIO()) as stream,
        ):
            root = Path(directory)
            work = root / "translator-work"
            work.mkdir()
            (work / "phase").write_text("kernel")
            (work / "runtime.out").write_text(v.RUNTIME)
            (work / "runtime.log").write_text("unexpected diagnostic")
            v.evidence(root, "failure")
            public = root / "translator-public"
            self.assertEqual({p.name for p in public.iterdir()}, {"setup.log", "runtime.log", "kernel.log"})
            self.assertEqual((public / "runtime.log").read_text(), v.RUNTIME)
            self.assertIn("unconfirmed", (public / "kernel.log").read_text())
            self.assertNotIn("unexpected diagnostic", stream.getvalue())


if __name__ == "__main__":
    unittest.main()
