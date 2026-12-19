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
                         "58117bfe4306fcb0a1cd00876205d151976ca8f2d813ac0d34b66e3b05f00e18")
        for key, rows in current.extracts.items():
            for now, before in zip(rows, old.extracts[key], strict=True):
                self.assertNotEqual(now["right"], before["right"])
                self.assertEqual(dict(now, right=before["right"]), before)
        first = current.extracts[r.INIT_ORDER]
        for stale in (old.extracts[r.INIT_ORDER], [dict(first[0], right=first[0]["right"].replace(
                "$l:1:init", "$l:0:init"))]):
            with self.assertRaisesRegex(ValueError, "right"):
                r.validate_rows(stale, first, "init_order")

    def test_subset_binders_keep_their_roles_and_scope(self):
        rows = r.load_expected(fresh.current_pairs()).extracts["specs/bcast_folklore.spock", "four"]
        for name, wrong in (("$subsetX:0:State::receive", "$subsetS:0:State::receive"),
                            ("$subsetS:0:State::receive", "$subsetS:0:State::step")):
            with self.subTest(name=name):
                self.assertEqual(rows[0]["right"].count(name), 2)
                stale = dict(rows[0], right=rows[0]["right"].replace(name, wrong, 1))
                with self.assertRaisesRegex(ValueError, "right"):
                    r.validate_rows([stale], rows, "bcast_folklore")

    def test_receivers_and_map_picks_keep_their_callee_and_index(self):
        extracts = r.load_expected(fresh.current_pairs()).extracts
        for model, owner, counts in (("mem", "Mem", (2, 14)), ("tail", "Tail", (1, 6))):
            rows = extracts["examples/effects/keyed_log.spock", model]
            for method, count in zip(("append", "last"), counts, strict=True):
                name = f"$receiver:0:<{owner} as Log>::{method}"
                with self.subTest(name=name):
                    self.assertEqual(rows[1]["right"].count(name), count)
                    wrong = rows[1]["right"].replace(name, f"{owner}::{method}.self", 1)
                    with self.assertRaisesRegex(ValueError, "right"):
                        r.validate_rows([rows[0], dict(rows[1], right=wrong)], rows, model)
        rows = extracts["specs/bcast_byz.spock", "no_bcast"]
        for i in range(10):
            name = f"$pick{i}:0:State::init"
            with self.subTest(name=name):
                self.assertEqual(rows[0]["right"].count(name), 2)
                wrong = rows[0]["right"].replace(name, f"$pick{(i + 1) % 10}:0:State::init", 1)
                with self.assertRaisesRegex(ValueError, "right"):
                    r.validate_rows([dict(rows[0], right=wrong)], rows, "no_bcast")

    def test_nested_tuple_slots_move_both_klotski_windows(self):
        pinned = r.load_expected()
        current = fresh.current_expected()
        for old, new in zip(pinned.comparisons, current.comparisons, strict=True):
            if (old["entry"], old["model"]) != ("specs/sliding_puzzles.spock", "klotski"):
                self.assertEqual(old, new)
                continue
            self.assertEqual(new["exit"], 1)
            self.assertFalse(new["verdict"]["ok"])
            self.assertFalse(new["verdict"]["proved"]["checked"])
            for key in ("spike", "proved"):
                with self.subTest(route=key):
                    verdict = new["verdict"]
                    before = old["verdict"]
                    if key == "proved":
                        verdict, before = verdict[key], before[key]
                    [difference] = verdict["diffs"]
                    text = difference["diff"]
                    self.assertIn("let v4 = v3.1; let v5 = v4.1;", text)
                    self.assertIn("let v7 = v3.2; let v8 = v3.2.1;", text)
                    self.assertEqual(before["diffs"][0]["part"], "next")
                    for wrong in (before["diffs"][0]["diff"], text.replace("v3.2.1", "v3.1.1")):
                        with self.assertRaisesRegex(ValueError, "diff"):
                            r.validate_rows([dict(difference, diff=wrong)], [difference], key)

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
