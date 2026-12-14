"""Exercise the evidence gates without building either CLI."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from probe import CASES, EXPECTED, HERE, parity, refusal


class Evidence(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.log = Path(directory.name)

    def test_recorder_forwards_only_one_local_target(self) -> None:
        for i, targets in enumerate((
            ["--local"], [], ["--local", "--local"], ["--local", "--cloud"],
            ["--cloud"], ["--local", "--cloud=true"], ["--local=false"], ["--", "--local"],
        )):
            with self.subTest(targets=targets):
                log = self.log / str(i)
                log.mkdir()
                args = ["check", *targets, "--model", "exact", "exact.spock"]
                run = subprocess.run(
                    [sys.executable, HERE / "record.py", *args], text=True, capture_output=True,
                    env=dict(os.environ, PROBE_LOG=str(log), PROBE_CLI="/bin/echo"), timeout=5,
                )
                case = log / "exact-default"
                if targets == ["--local"]:
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertEqual(run.stdout.split(), args)
                    self.assertEqual(json.loads((case / "command.json").read_text()), ["/bin/echo", *args])
                else:
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn("exactly one --local", run.stderr)
                    self.assertFalse((case / "exit").exists())

    def test_parity_requires_every_case_and_exit(self) -> None:
        labels = []
        for case in CASES:
            for mode in ("default", "--exact"):
                labels.append(f"PASS {case.model} {mode}")
                folder = self.log / f"{case.model}-{mode.removeprefix('--')}"
                folder.mkdir()
                code = 150 if case.diagnostic else 12 if case.violation else 0
                (folder / "exit").write_text(str(code))
        output = self.log / "p2.stdout"
        output.write_text("\n".join(labels))
        self.assertEqual(parity(self.log, 0), "pass")
        with self.assertRaises(ValueError):
            parity(self.log, 1)
        output.write_text("\n".join(labels[:-1]))
        with self.assertRaises(ValueError):
            parity(self.log, 0)
        output.write_text("\n".join(labels))
        (self.log / "exact-default/exit").write_text("150")
        with self.assertRaises(ValueError):
            parity(self.log, 0)
        (self.log / "exact-default/exit").unlink()
        with self.assertRaises(FileNotFoundError):
            parity(self.log, 0)

    def test_driver_and_grading(self) -> None:
        requests = [
            {"op": "reset", "run": 0, "seed": 0, "faults": {}},
            {"op": "step", "action": "State::rollback_tx", "args": ["t1"]},
            {"op": "quit"},
        ]
        reports = []
        for name, expected in EXPECTED.items():
            run = subprocess.run(
                [sys.executable, HERE / "driver.py", name], text=True, capture_output=True,
                env=dict(os.environ, PROBE_LOG=str(self.log)), check=True, timeout=5,
                input="".join(json.dumps(req) + "\n" for req in requests),
            )
            reset, step = map(json.loads, run.stdout.splitlines())
            self.assertEqual(reset, {"state": {"tx": []}})
            self.assertEqual(step["state"]["tx"], ["t1"] if name == "mutation" else [])
            self.assertEqual(step["outcome"], "took" if name == "disabled_success" else "refused")
            reports.append(dict(name=name, mode="drive", model="single", seeds_run=1,
                                expected=expected, actual=expected, passed=True))
        output = self.log / "refusal.stdout"
        output.write_text(json.dumps(reports))
        self.assertEqual(refusal(self.log, 0), "pass")
        mutation = next(row for row in reports if row["name"] == "mutation")
        mutation.update(actual="ok", passed=False)
        output.write_text(json.dumps(reports))
        self.assertEqual(refusal(self.log, 1), "mutation got ok, expected diverges")
        mutation.update(passed=True)
        output.write_text(json.dumps(reports))
        with self.assertRaises(ValueError):
            refusal(self.log, 0)
        mutation.update(actual="diverges")
        output.write_text(json.dumps(reports))
        wire = self.log / "mutation.jsonl"
        wire.write_text(wire.read_text().replace("rollback_tx", "open_tx"))
        with self.assertRaises(ValueError):
            refusal(self.log, 0)

    def test_empty_sweep_is_not_evidence(self) -> None:
        (self.log / "refusal.stdout").write_text("[]")
        with self.assertRaises(ValueError):
            refusal(self.log, 0)
