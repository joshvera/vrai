"""Exercise the archived observations and both existing ledgers without writing to them."""
from collections.abc import Callable
import json
import subprocess
import sys
import unittest

from crosscheck import HERE, ROOT, capture, crosscheck
from props import expectations

LOST = "specs/lost_update.spock one_proc"
CLOCK = "specs/real_time_hour_clock.spock mc"
INVARIANT = "invariant State::no_lost_update"
TEMPORAL = "temporal State::error_temporal"


class Comparison(unittest.TestCase):
    def setUp(self) -> None:
        self.ledger = expectations(ROOT / "ci/props_expected.txt", None)
        self.snapshot = (ROOT / "ci/props_inventory.txt").read_text()

    def compare(self, pilot: str, files: dict[str, bytes] | None = None) -> str:
        return crosscheck(pilot, files if files is not None else capture(pilot),
                          self.ledger, self.snapshot)

    def reject(self, pilot: str, filename: str, change: Callable[[dict], None], reason: str) -> None:
        files = capture(pilot)
        data = json.loads(files[filename])
        change(data)
        files[filename] = json.dumps(data).encode()
        with self.assertRaisesRegex(ValueError, reason):
            self.compare(pilot, files)

    def test_archived_observations_leave_omission_and_unknown_intact(self) -> None:
        self.assertIn("omitted/omitted | archived Rust ok", self.compare("lost_update"))
        self.assertIn("refused/unknown | archived Rust property", self.compare("clock"))

    def test_experiment_requires_opt_in(self) -> None:
        r = subprocess.run([sys.executable, "-B", HERE / "crosscheck.py"], capture_output=True)
        self.assertEqual(r.returncode, 2)
        self.assertIn(b"--experimental", r.stderr)

    def test_missing_extra_swapped_and_duplicate_selected_functions(self) -> None:
        # ID 1 is the real State::terminated. Both functions exist in every case.
        for ids, reason in [([], "missing .*no_lost_update"), ([0, 1], "unexpected .*terminated"),
                            ([1], "missing .*no_lost_update.*unexpected .*terminated"),
                            ([0, 0], "duplicate .*no_lost_update"), ([False], "IR function ID")]:
            with self.subTest(ids=ids):
                self.reject("lost_update", "ir.json", lambda r: r["model"].update(invariants=ids), reason)

    def test_wrong_kind_same_name(self) -> None:
        self.reject("lost_update", "ir.json",
                    lambda r: r["model"].update(invariants=[], step_properties=[0]),
                    "missing .*invariant.*unexpected .*step_property")

    def test_duplicate_definition_cannot_hide_behind_selected_name(self) -> None:
        self.reject("lost_update", "ir.json",
                    lambda r: r["fns"][1].update(name=r["fns"][0]["name"]), "ambiguous function")

    def test_clock_report_cannot_supply_a_missing_ir_request(self) -> None:
        self.reject("clock", "ir.json", lambda r: r["model"].update(properties=[]),
                    "missing .*error_temporal")

    def test_same_name_wrong_span(self) -> None:
        self.reject("clock", "ir.json",
                    lambda r: r["model"]["properties"][0]["span"].update(lo=0), "IR claim span")

    def test_binding_changes_without_model_name_changes(self) -> None:
        self.reject("lost_update", "ir.json",
                    lambda r: r["types"][0]["kind"]["Atoms"].append("b"), "IR bindings")
        self.reject("clock", "ir.json",
                    lambda r: r["consts"][0]["value"]["kind"].update(Int=2), "IR bindings")

    def test_real_other_instance_with_same_invariant(self) -> None:
        files = capture("lost_update")
        files["report.json"] = (HERE / "two_procs.json").read_bytes()
        other = json.loads(files["report.json"])
        self.assertEqual(other["model"], "two_procs")
        self.assertEqual(other["outcome"], {"kind": "invariant", "name": "State::no_lost_update"})
        with self.assertRaisesRegex(ValueError, "report instance"):
            self.compare("lost_update", files)

    def test_report_requires_qualified_name_and_no_unchecked_claims(self) -> None:
        self.reject("clock", "report.json",
                    lambda r: r["outcome"].update(name="Other::error_temporal"), "report outcome")
        self.reject("clock", "report.json",
                    lambda r: r.update(unchecked=["State::error_temporal"]), "report unchecked")

    def test_duplicate_json_name(self) -> None:
        files = capture("clock")
        files["report.json"] = b'{"model":"foreign",' + files["report.json"][1:]
        with self.assertRaisesRegex(ValueError, "duplicate model"):
            self.compare("clock", files)

    def test_pins_reject_unrelated_byte_drift(self) -> None:
        for file, reason in [("request.json", "request drift"), ("report.json", "process binding"),
                             ("manifest.json", "process binding"), ("ir.json", "IR drift")]:
            with self.subTest(file=file):
                files = capture("clock")
                files[file] += b" "
                with self.assertRaisesRegex(ValueError, reason):
                    self.compare("clock", files)

    def test_coordinated_promotion_of_omission(self) -> None:
        policy, lean, _ = self.ledger[LOST, INVARIANT]
        self.ledger[LOST, INVARIANT] = policy, lean, "established:engine report"
        line, = [s for s in self.snapshot.splitlines() if LOST in s]
        self.snapshot = self.snapshot.replace(line, line.replace("omitted | -", "checked | -"))
        with self.assertRaisesRegex(ValueError, "claim disposition"):
            self.compare("lost_update")

    def test_unknown_cannot_be_promoted_to_refuted(self) -> None:
        self.ledger[CLOCK, TEMPORAL] = "run", "unsupported:shape", "refuted"
        with self.assertRaisesRegex(ValueError, "claim disposition"):
            self.compare("clock")

    def test_missing_or_extra_ledger_request(self) -> None:
        self.ledger[CLOCK, INVARIANT] = self.ledger[LOST, INVARIANT]
        with self.assertRaisesRegex(ValueError, "unexpected .*no_lost_update"):
            self.compare("clock")
        del self.ledger[LOST, INVARIANT]
        with self.assertRaisesRegex(ValueError, "missing .*no_lost_update"):
            self.compare("lost_update")

    def test_same_claim_other_instance_binding(self) -> None:
        self.ledger[LOST, "model"] = self.ledger["specs/lost_update.spock two_procs", "model"]
        with self.assertRaisesRegex(ValueError, "model row"):
            self.compare("lost_update")

    def test_headline_missing_duplicate_stale_or_changed(self) -> None:
        line, = [s for s in self.snapshot.splitlines() if CLOCK in s]
        original = self.snapshot
        for replacement, reason in [
            ("", "headline: missing"),
            (line + "\n" + line, "headline: duplicate"),
            (line + "\n" + line.replace("bindings=", "bindings=0"), "unexpected .*bindings=0"),
            (line.replace("unknown", "checked"), "headline disposition"),
            (line.replace("antecedent", "-"), "headline disposition"),
            (line.replace("C2,C4", "C4"), "headline disposition"),
        ]:
            with self.subTest(replacement=replacement):
                self.snapshot = original.replace(line, replacement)
                with self.assertRaisesRegex(ValueError, reason):
                    self.compare("clock")


if __name__ == "__main__":
    unittest.main()
