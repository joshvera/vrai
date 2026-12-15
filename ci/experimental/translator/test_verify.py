"""Offline refusal controls. No service launch, network or Lean build."""

import contextlib
import io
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
            (1, header + b"Tactic `rfl` failed: equality lhs", None, "kernel_rfl_text"),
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
            self.assertEqual(len(list(proofs.glob("*.lean"))), 7)
            for path in proofs.glob("*.lean"):
                self.assertEqual((Path(work) / path.name).read_bytes(), path.read_bytes())
        with self.assertRaises(ValueError):
            v.pinned((v.HERE / "inputs.sha256").read_bytes() + b"\n", v.INPUTS)

    def test_bad_release_never_reaches_tar(self) -> None:
        with tempfile.TemporaryDirectory() as work, patch.object(subprocess, "run") as command:
            (Path(work) / "lean.tar.zst").write_bytes(b"wrong archive")
            with self.assertRaises(ValueError):
                v.provision(Path(work))
            command.assert_called_once()
            self.assertEqual(command.call_args.args[0][0], "curl")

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
