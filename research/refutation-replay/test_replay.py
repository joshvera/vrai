"""Exercise the experimental CLI. Retain every control for independent review."""

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "evidence"


class ReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(tempfile.mkdtemp(prefix="refutation-controls-"))
        print(f"controls in {cls.root}", flush=True)

    def setUp(self) -> None:
        self.report = json.loads((ARCHIVE / "report.json").read_bytes())
        self.manifest = json.loads((ARCHIVE / "manifest.json").read_bytes())

    def run_cli(self, directory: Path, *flags: str, checker: Path = HERE) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-B", checker / "replay.py", *flags, directory],
                              text=True, capture_output=True, timeout=10)

    def reject(self, name: str, reason: str, raw: bytes | None = None) -> None:
        directory = self.root / name
        directory.mkdir()
        if raw is None:
            raw = json.dumps(self.report).encode()
        # Recompute the seal even for semantically invalid traces.
        self.manifest["stdout_sha256"] = hashlib.sha256(raw).hexdigest()
        (directory / "report.json").write_bytes(raw)
        (directory / "manifest.json").write_text(json.dumps(self.manifest, indent=2) + "\n")
        result = self.run_cli(directory, "--experimental")
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (1, f"unknown: {reason}\n", ""))

    def test_real_observation(self) -> None:
        result = self.run_cli(ARCHIVE, "--experimental")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("witness checked", result.stdout)

    def test_resealed_wrong_property(self) -> None:
        self.report["outcome"]["name"] = "Other::error_temporal"
        self.reject("wrong-property", "property identity")

    def test_resealed_broken_step(self) -> None:
        self.report["trace"][1]["state"]["t"] = 2
        self.reject("broken-step", "advance transition")

    def test_initial_timer_must_be_zero_even_when_step_is_valid(self) -> None:
        self.report["trace"][0]["state"].update(now=2, t=1)
        self.reject("bad-init", "initial state")

    def test_hour_cannot_change_on_advance(self) -> None:
        self.report["trace"][1]["state"]["hr"] = 2
        self.reject("changed-hour", "advance transition")

    def test_timer_limit(self) -> None:
        self.report["trace"][0]["state"]["now"] = 0
        self.report["trace"][1]["state"]["t"] = 4
        self.reject("late", "advance transition")

    def test_time_cannot_go_backwards(self) -> None:
        self.report["trace"][0]["state"]["now"] = 5
        self.report["trace"][1]["state"]["t"] = -1
        self.reject("backwards", "advance transition")

    def test_valid_path_with_no_trigger(self) -> None:
        self.report["trace"][0]["state"]["now"] = 4
        self.report["trace"][1]["state"]["t"] = 0
        self.reject("no-trigger", "no violation")

    def test_valid_path_with_eventual_stability(self) -> None:
        final = self.report["trace"][1]
        final["args"] = [3]
        final["state"].update(now=3, t=2)
        self.reject("stable", "no violation")

    def test_only_final_stutter(self) -> None:
        del self.report["back_to"]
        self.reject("missing-loop", "final stutter")
        for name, index in (("negative", -1), ("out-of-range", 2), ("wrong-target", 0),
                            ("boolean", True), ("float", 1.0), ("null", None)):
            with self.subTest(name=name):
                self.report["back_to"] = index
                self.reject(name, "final stutter")
        self.report.update(back_to=1, back_step={"action": "State::advance", "args": [4]})
        self.reject("explicit-loop", "final stutter")

    def test_exact_action_and_argument(self) -> None:
        final = self.report["trace"][1]
        final["action"] = "State::tick"
        self.reject("tick", "advance label")
        final.update(action="State::advance", args=[3])
        self.reject("wrong-argument", "advance label")

    def test_strict_state(self) -> None:
        initial = self.report["trace"][0]["state"]
        initial["hr"] = True
        self.reject("boolean-hour", "state layout")
        initial["hr"] = 13
        self.reject("hour-domain", "state domain")
        del initial["hr"]
        self.reject("missing-hour", "state layout")

    def test_duplicate_even_when_value_matches(self) -> None:
        raw = (ARCHIVE / "report.json").read_bytes()
        self.reject("duplicate", "duplicate JSON key", raw.replace(b'"t":0', b'"t":0,"t":0'))

    def test_incomplete_trace(self) -> None:
        self.report["trace"].pop()
        self.reject("prefix", "two-state trace")

    def test_strict_report(self) -> None:
        for key, value in (("spec", "elsewhere.spock"), ("model", "other"), ("version", True),
                           ("unchecked", ["State::error_temporal"]), ("passed", True),
                           ("trace_kind", "branching_prefix"), ("fairness", ["weak"])):
            with self.subTest(key=key):
                self.reject(key, "unsupported or incomplete report",
                            json.dumps({**self.report, key: value}).encode())

    def test_resealed_changed_request(self) -> None:
        request = json.loads((HERE / "request.json").read_bytes())
        request["settings"]["fairness"] = ["weakly_fair(State::tick)"]
        changed = json.dumps(request).encode()
        (self.root / "different-request.json").write_bytes(changed)
        self.manifest["request_sha256"] = hashlib.sha256(changed).hexdigest()
        self.reject("different-request", "capture binding")

    def test_changed_reference_inputs(self) -> None:
        # Exercise the real filesystem boundary in an isolated copy.
        checker = self.root / "copy/research/refutation-replay"
        checker.mkdir(parents=True)
        (checker / "replay.py").write_bytes((HERE / "replay.py").read_bytes())
        request = (HERE / "request.json").read_bytes()
        (checker / "request.json").write_bytes(request)
        entry = Path("spock") / json.loads(request)["entry"]
        source = (HERE.parents[1] / entry).read_bytes()
        target = checker.parents[1] / entry
        target.parent.mkdir(parents=True)
        target.write_bytes(source.replace(b"const RHO = 1;", b"const RHO = 2;"))
        result = self.run_cli(ARCHIVE, "--experimental", checker=checker)
        self.assertEqual((result.returncode, result.stdout), (1, "unknown: source drift\n"))
        target.write_bytes(source)
        (checker / "request.json").write_bytes(request.replace(b'"workers": 1', b'"workers": 2'))
        result = self.run_cli(ARCHIVE, "--experimental", checker=checker)
        self.assertEqual((result.returncode, result.stdout), (1, "unknown: unsupported request\n"))

    def test_oversized_input(self) -> None:
        self.reject("oversized", "oversized evidence", b" " * 16385)

    def test_expected_exit_is_required(self) -> None:
        self.manifest["exit"] = 0
        self.reject("wrong-exit", "capture binding")

    def test_resealed_timing_change_has_no_archive_receipt(self) -> None:
        self.report["seconds"] = 0.5
        self.reject("new-observation", "archive receipt")

    def test_missing_evidence(self) -> None:
        result = self.run_cli(self.root / "absent", "--experimental")
        self.assertEqual((result.returncode, result.stdout), (1, "unknown: evidence inventory\n"))

    def test_flag_required_in_full(self) -> None:
        for flags in ((), ("--exp",)):
            self.assertEqual(self.run_cli(ARCHIVE, *flags).returncode, 2)
