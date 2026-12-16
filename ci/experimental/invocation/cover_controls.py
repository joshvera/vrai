"""Exercise the binding on the retained packet. No compilation or binary execution."""

import json
from pathlib import Path
import sys
import unittest

from cover import ROOT, RUN, bind
from provenance import canonical, verify


class CoverTest(unittest.TestCase):
    host: Path

    def setUp(self) -> None:
        self.payloads = verify(RUN, self.host)
        self.proof = (ROOT / "Proof.lean").read_bytes()
        self.cover = (ROOT / "candidate.json").read_bytes()

    def test_exact_capture(self) -> None:
        bind(self.payloads, self.cover, self.proof)

    def test_crossed_request_or_ir(self) -> None:
        for name in ("request_sha256", "ir_sha256"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "mismatched " + name):
                bind(
                    self.payloads,
                    canonical(dict(json.loads(self.cover), **{name: "0" * 64})),
                    self.proof,
                )

    def test_resealed_omission(self) -> None:
        cover = json.loads(self.cover)
        del cover["states"][1]
        with self.assertRaisesRegex(ValueError, "independent cover"):
            bind(self.payloads, canonical(cover), self.proof)

    def test_crossed_plan(self) -> None:
        for field, value in (
            ("instrumented_release_sha256", "0" * 64),
            ("env", {}),
            ("argv", ["other"]),
        ):
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, "mismatched " + field),
            ):
                plan = json.loads(self.payloads["plan.json"])
                plan[field] = value
                bind({**self.payloads, "plan.json": canonical(plan)}, self.cover, self.proof)

    def test_crossed_executable_path(self) -> None:
        plan = json.loads(self.payloads["plan.json"])
        plan["argv"][0] = "/other/spock"
        with self.assertRaisesRegex(ValueError, "mismatched argv"):
            bind({**self.payloads, "plan.json": canonical(plan)}, self.cover, self.proof)

    def test_changed_settings_in_both_input_and_observation(self) -> None:
        # The observer accepts other total-action lists. This invocation fixes [0].
        for name in ("input.json", "stderr.txt"):
            self.assertEqual(self.payloads[name].count(b'"total_actions":[0]'), 1)
            self.payloads[name] = self.payloads[name].replace(
                b'"total_actions":[0]', b'"total_actions":[1]'
            )
        with self.assertRaisesRegex(ValueError, "Lean input settings"):
            bind(self.payloads, self.cover, self.proof)

    def test_report_without_replayed_observation(self) -> None:
        self.payloads["result.json"] = b"{}"
        with self.assertRaisesRegex(ValueError, "observer replay"):
            bind(self.payloads, self.cover, self.proof)

    def test_crossed_lean_inputs(self) -> None:
        for name in ("raw", "values", "settings"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Lean input " + name):
                stale = self.proof.replace(f"  let {name} := ".encode(), b"  let crossed := ")
                bind(self.payloads, self.cover, stale)

    def test_correct_literals_with_guard_removed(self) -> None:
        with self.assertRaisesRegex(ValueError, "proof source"):
            bind(self.payloads, self.cover, self.proof.replace(b"#guard sameInput", b""))


if __name__ == "__main__":
    CoverTest.host = Path(sys.argv.pop(1))
    unittest.main(verbosity=2)
