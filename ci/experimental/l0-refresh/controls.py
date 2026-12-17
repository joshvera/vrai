"""Mutate actual hosted evidence so stale or partial results cannot pass as L0."""
import csv
import json
import unittest

from measure import OUT, check
from references import HERE, inventory, references


class Evidence(unittest.TestCase):
    def test_incomplete_or_misdirected_proofs(self):
        proof = json.loads((OUT / "H/drain_safe/certificate/report.json").read_text())
        check(proof, 0, "live", "drain_safe.spock", True)
        for patch in [dict(model="small"), dict(spec="bare.spock"), dict(passed=False),
                      dict(nonvacuity_checked=False), dict(unknown=1), dict(unchecked=["x"]),
                      dict(obligations=0, proved=0), dict(outcome={"kind": "failed"})]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                check(dict(proof, **patch), 0, "live", "drain_safe.spock", True)

    def test_stale_or_missing_citation(self):
        plan = (OUT / "l1-build.md").read_text()
        with (HERE / "repin.tsv").open() as f:
            pins = list(csv.DictReader(f, delimiter="\t"))
        with self.assertRaisesRegex(ValueError, "citation list"):
            references(plan, pins[1:])
        pins[0]["current"] = pins[0]["old"]
        with self.assertRaisesRegex(ValueError, "stale pin"):
            references(plan, pins)

    def test_missing_level_loop_and_stale_spans(self):
        text = (OUT / "engine_hot.txt").read_text()
        with self.assertRaisesRegex(ValueError, "search root"):
            inventory("\n".join(s for s in text.splitlines() if not s.endswith(" levels")))
        with self.assertRaisesRegex(ValueError, "bad function span"):
            inventory(text + "search.rs:1-1 levels\n")


if __name__ == "__main__":
    unittest.main(verbosity=2)
