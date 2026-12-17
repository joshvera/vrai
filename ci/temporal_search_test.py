"""Negative controls using actual engine reports for two fairness variants."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from temporal_cases import aba_terminals, graph_seven, replay_log
from temporal_search import capture, invocation, outcomes, summarize

HOLDS = "examples/tide_ferry.spock recurring_windows"
FAILS = "examples/tide_ferry.spock windows_missed"
NAME = "State::eventually_across"


class TemporalSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.success = capture(HOLDS, "run", [NAME])
        cls.failure = capture(FAILS, "run", [NAME])

    def test_actual_outcomes_ignore_expectations(self):
        self.assertEqual(outcomes(self.success, [NAME], {NAME}), {NAME: "holds"})
        self.assertEqual(outcomes(self.failure, [NAME], {NAME}), {NAME: "violated"})

    def test_success_requires_complete_positive_search(self):
        for field, value in [("spec", "other.spock"), ("model", "windows_missed"),
                             ("distinct", 0), ("distinct", True), ("passed", False),
                             ("seen_set", None), ("unchecked", [NAME])]:
            record = deepcopy(self.success)
            record["report"][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                outcomes(record, [NAME], {NAME})

    def test_violation_requires_named_checked_lasso(self):
        for field, value in [("trace", []), ("back_to", -1), ("unchecked", [NAME]),
                             ("outcome", {"kind": "property", "name": "another"})]:
            record = deepcopy(self.failure)
            record["report"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                outcomes(record, [NAME], {NAME})

    def test_early_stop_does_not_decide_another_property(self):
        other = "State::other"
        result = outcomes(self.failure, [NAME, other], {NAME, other})
        self.assertEqual(result[NAME], "violated")
        self.assertIn("stopped at " + NAME, result[other])

    def test_ranking_requires_complete_proof_of_the_named_goal(self):
        names = ["State::liveness"]
        record = capture("specs/ewd998.spock four", "blocked", names)
        self.assertEqual(outcomes(record, names, set(names)), {names[0]: "holds"})
        for patch in (dict(obligations=0, proved=0), dict(assumed=[]), dict(unknown=1),
                      dict(unchecked=names), dict(nonvacuity_checked=False),
                      dict(liveness=dict(agree="no", certified=names)),
                      dict(liveness=dict(agree="yes", certified=["other"]))):
            broken = deepcopy(record)
            broken["report"].update(patch)
            with self.subTest(fields=list(patch)), self.assertRaises(ValueError):
                outcomes(broken, names, set(names))

    def test_source_checks_and_invalid_exploration_order(self):
        self.assertEqual(len(aba_terminals()), 3)
        self.assertEqual(graph_seven()["State::live"], "violated")
        with self.assertRaisesRegex(ValueError, "illegal explore"):
            graph_seven((1, 21))

    def test_stuttering_counterexample_requires_the_right_fairness(self):
        name = "State::convergence"
        record = capture("specs/replicated_log.spock stuttering", "blocked", [name])
        self.assertEqual(outcomes(record, [name], {name}), {name: "violated"})
        report = record["report"]
        with self.assertRaisesRegex(ValueError, "unfair log cycle"):
            replay_log(dict(report, model="insufficiently_fair_a"))
        with self.assertRaisesRegex(ValueError, "convergence on loop"):
            replay_log(dict(report, trace=report["trace"][:1], back_to=0))

    def test_timeout_accounts_for_every_request(self):
        names = [NAME, "State::other"]
        record = dict(invocation(HOLDS, "run", names), timed_out=True)
        result = outcomes(record, names, set(names))
        self.assertEqual(set(result), set(names))
        for status in result.values():
            self.assertIn("wall budget", status)

    def test_missing_excess_or_misattributed_report_fails(self):
        groups = {(HOLDS, "run"): [NAME]}
        available = {HOLDS: {NAME}}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "missing"):
                summarize(groups, available, root)
            first = root / "01.json"
            first.write_text(json.dumps(self.success))
            self.assertIn(" | holds | ", summarize(groups, available, root))
            for change in (dict(names=[]), dict(command=[]), dict(exit=13),
                           dict(instance=FAILS), dict(report=self.failure["report"])):
                first.write_text(json.dumps(dict(self.success, **change)))
                with self.subTest(fields=list(change)), self.assertRaises(ValueError):
                    summarize(groups, available, root)
            (root / "02.json").write_text(json.dumps(self.success))
            with self.assertRaisesRegex(ValueError, "unexpected"):
                summarize(groups, available, root)


if __name__ == "__main__":
    unittest.main()
