"""Failure controls for the 264-model sweep, independent of a Lean build."""
import unittest

import fresh
from mutations import example
import replay as r


class FreshSweep(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = (r.HERE.parent / "translation-gaps/inventory.jsonl").read_bytes()
        cls.rows = {row["model"]: row for row in r.inventory(data)[1]}

    def test_translator_binder_changes_are_exact_and_one_sided(self):
        old = r.load_expected()
        current = r.load_expected(fresh.current_pairs())
        self.assertEqual(current.pairs_digest,
                         "4c79026a725dfdcd7b02b66e7a86e4c441916f24c1bdcdf6b7f0739411df4979")
        for key, rows in current.extracts.items():
            for now, before in zip(rows, old.extracts[key], strict=True):
                self.assertNotEqual(now["right"], before["right"])
                self.assertEqual(dict(now, right=before["right"]), before)
        first = current.extracts[r.INIT_ORDER]
        for stale in (old.extracts[r.INIT_ORDER], [dict(first[0], right=first[0]["right"].replace(
                "init.$l1", "init.$l0"))]):
            with self.assertRaisesRegex(ValueError, "right"):
                r.validate_rows(stale, first, "init_order")

    def test_compared_models_and_alias_transition(self):
        for record in r.load_expected().comparisons:
            name = f"{record['entry']} {record['model']}"
            row = self.rows[name]
            with self.subTest(model=name):
                fresh.check_result(row, example(record["verdict"]), record["exit"], False)
                with self.assertRaisesRegex(ValueError, "exit"):
                    fresh.check_result(row, example(record["verdict"]), 2, False)
                if row["spike"] == "match":
                    with self.assertRaisesRegex(ValueError, "proved"):
                        fresh.check_result(row, example(record["verdict"]), 0, True)
                    new = example(record["verdict"])
                    new["proved"] = {"checked": True, "diffs": []}
                    fresh.check_result(row, new, 0, True)
                    with self.assertRaisesRegex(ValueError, "proved"):
                        fresh.check_result(row, new, 0, False)

    def test_refusal_on_each_route(self):
        row = self.rows["examples/natural_stock.spock lost_unit"]
        proof = dict(checked=False, refused=row["refusedPart"])
        report = dict(lift=row["lift"], proved=proof, load_ms=0, elab_ms=0)
        fresh.check_result(row, report, 3, False)
        for stale in (dict(report, lift="other"), dict(report, proved=dict(proof, refused="next")),
                      dict(report, proved=dict(proof, checked=0)), dict(report, ok=True)):
            with self.assertRaises(ValueError):
                fresh.check_result(row, stale, 3, False)

    def test_census_identity_and_refusals(self):
        names = sorted(self.rows)
        models = [dict(zip(("spec", "model"), name.split()), ok=True) for name in names]
        summary = dict(models=264, accepted=264, spock_refuses=0, accepted_spock_refuses=0)
        fresh.check_census([*models, summary], names)
        for stale in (models[1:], [models[1], *models[1:]], [*models, dict(models[0], ok=False)]):
            with self.assertRaises(ValueError):
                fresh.check_census([*stale, summary], names)
