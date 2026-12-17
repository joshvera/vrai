"""Negative controls on copies of the actual V2 reports from this dispatch."""
import json
import unittest

from matrix import check_barriers, check_hand
from schedules import Json
from v1 import OUT


def cell(case: str) -> Json:
    return json.loads((OUT / "matrix" / f"{case}-Vm-1.json").read_text())


class MatrixEvidence(unittest.TestCase):
    def test_common_tie_message_at_wrong_site_is_rejected(self) -> None:
        for case, other in (("c2", "c3"), ("c3", "c2"), ("c4", "c4")):
            with self.subTest(case=case):
                report = cell(case)["report"]
                source = (OUT / f"{case}.spock").read_bytes()
                check_hand(case, report, source)
                span = cell(other)["report"]["outcome"]["Error"]["span"]
                if case == "c4":
                    tie = b"(choose p: P { true })"
                    span["lo"] = source.index(tie, source.index(b"action high("))
                    span["hi"] = span["lo"] + len(tie)
                report["outcome"]["Error"]["span"] = span
                with self.assertRaisesRegex(ValueError, f"{case} refusal site"):
                    check_hand(case, report, source)

    def test_wrong_admission_stage_is_rejected(self) -> None:
        for case, other in (("c2", "c3"), ("c3", "c2")):
            with self.subTest(case=case):
                data = cell(case)
                data["barriers"][-1]["rows"] = cell(other)["barriers"][-1]["rows"]
                with self.assertRaisesRegex(ValueError, "admitted successors"):
                    check_barriers(case, data["report"], data["barriers"])

    def test_first_problem_prefix_is_not_the_barrier(self) -> None:
        data = cell("Roots")
        data["barriers"][0]["rows"].pop()
        with self.assertRaisesRegex(ValueError, "both retained roots"):
            check_barriers("Roots", data["report"], data["barriers"])
