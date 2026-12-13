"""Experimental controls. Census uses real Rust programs. Report inputs are synthetic."""
import contextlib
import io
import os
import sys
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

from panel import Model, candidates, corpus, invoke
from report import render


class Placement(unittest.TestCase):
    def sites(self, expression: str) -> tuple[int, ...]:
        source = """
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        let s = {self.x};
        let q = [self.x, self.x];
        let m = { i -> self.x for i in 1..=2 };
        EXPRESSION
    }
}
model probe {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
}
"""
        model = Model("probe", Path("probe.spock"), "probe", source.replace("EXPRESSION", expression).encode())
        return counts(model)

    def test_empty_is_not_cardinality(self):
        for expr in ["s.is_empty()", "m.is_empty()", "m[1] == 0 && s.is_empty()"]:
            with self.subTest(expr=expr):
                self.assertEqual(self.sites(expr), (int(expr.startswith("m[")), 0, 0, 0, 0))

    def test_len_equal_zero_still_counts(self):
        for expr in ["s.len() == 0", "m.len() == 0", "m.keys().len() == 0"]:
            with self.subTest(expr=expr):
                self.assertEqual(self.sites(expr), (0, 0, 0, 0, 1))

    def test_sequence_empty_still_counts(self):
        self.assertEqual(self.sites("q.is_empty()"), (0, 0, 1, 0, 0))

    def test_elements_needs_length_and_index(self):
        for expr, card in [("self.x in q.elements()", 0), ("q.elements().is_empty()", 0),
                           ("q.elements().len() == 0", 1)]:
            with self.subTest(expr=expr):
                self.assertEqual(self.sites(expr), (0, 0, 1, 1, card))

    def test_elements_receiver_is_visited_once(self):
        self.assertEqual(self.sites("self.x in [m[1]].elements()"), (1, 0, 1, 1, 0))

    def test_map_choice_domains(self):
        path = Path("choice.spock")
        for keys, writes in [("{7}", 1), ("{7, 7}", 1), ("1..=4", 4), ("2..4", 2),
                             ("2..=1", 0), ("1..=(1 + 2)", 3), ("keys", 0), ("1..=keys.len()", 0)]:
            with self.subTest(keys=keys):
                source = path.read_text().replace("{7}", keys)
                if "keys" in keys:
                    source = source.replace("let m =", "let keys = {7}; let m =")
                self.assertEqual(counts(Model("choice", path, "choice", source.encode())),
                                 (0, writes, 0, 0, int("len" in keys)))

    def test_maps_outside_action_choice_stays_a_set(self):
        self.assertEqual(self.sites("all a in maps({7}, {true, false}) { true }"), (0, 0, 0, 0, 0))

    def test_map_value_domain_is_guarded_once_per_pick(self):
        path = Path("choice.spock")
        source = path.read_text().replace("{7}, {true, false}", "1..=3, {[7].len() == 1}")
        self.assertEqual(counts(Model("choice", path, "choice", source.encode())), (0, 3, 3, 0, 0))

    def test_panel_sites(self):
        for model in corpus():
            expected = CENSUS[model.name]
            variants = [model]
            if model.name in ("boulanger", "multi_paxos"):
                variants.extend(candidates(model))
            for case in variants:
                with self.subTest(model=case.name):
                    self.assertEqual(counts(case), expected)


def counts(model: Model) -> tuple[int, ...]:
    sample = invoke(Path(os.environ["bin"]), model, 1, "census")
    sites = sample["sites"]
    return tuple(sites[k] for k in ("map_index", "map_update", "seq_len", "seq_index", "set_card"))


# Corresponding expression sites in the pinned IR, before function inlining.
CENSUS = {
    "tcommit": (8, 3, 0, 0, 0),
    "two_phase": (4, 4, 0, 0, 0),
    "paxos_tiny": (22, 7, 0, 0, 1),
    "vote_proof": (6, 3, 0, 0, 1),
    "game_of_life": (3, 0, 0, 0, 1),
    "paxos_small": (22, 7, 0, 0, 1),
    "bakery": (44, 25, 0, 0, 0),
    "lamport_mutex": (33, 22, 2, 0, 0),
    "multi_paxos": (36, 12, 15, 10, 13),
    "sailfish": (9, 3, 5, 4, 0),
    "paxos_commit": (11, 8, 0, 0, 0),
    "cf1s_folklore": (24, 13, 0, 0, 0),
    "slush": (20, 17, 0, 0, 8),
    "boulanger": (49, 27, 0, 0, 0),
    "control": (0, 0, 0, 0, 0),
}


def identity(model: Model) -> dict:
    return dict(name=model.name, entry=model.entry, source_sha256=sha256(model.source).hexdigest())


def synthetic() -> dict:
    models = corpus()
    extra = [candidates(m)[0] for m in models if m.name in ("boulanger", "multi_paxos")]
    calibration = [dict(**identity(m), probe={"guarded": {"seconds": 42}}) for m in extra]
    points = []
    for m in models + extra:
        for w in (1, 4):
            answer = dict(verdict="Ok", distinct=2, generated=3, depth=2, unchecked=[])
            sites = dict(map_index=int(m.name != "control"), map_update=0, seq_len=0, seq_index=0, set_card=0)
            runs = [dict(arm=arm, answer=answer.copy(), seconds=1.0, rss_mib=5.0)
                    for i in range(7) for arm in (("plain", "guarded") if i % 2 == 0 else ("guarded", "plain"))]
            warmup = dict(sites=sites.copy(), plain=dict(answer=answer.copy()),
                          guarded=dict(answer=answer.copy()), native_reference=None)
            if m.name.startswith("multi_paxos") or m.name in ("sailfish", "cf1s_folklore"):
                warmup["native_reference"] = dict(answer=answer.copy())
            points.append(dict(**identity(m), workers=w, answer=answer, sites=sites, warmup=warmup, runs=runs))
    return dict(points=points, smoke=False, calibration=calibration, unscaled=[], base="fixture",
                binary_sha256="fixture", head="fixture", runner="fixture", cpu="fixture", machine="fixture")


class Publication(unittest.TestCase):
    def setUp(self):
        self.assertEqual(sys.flags.optimize, 2)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / "fixture.json"
        self.draft = self.out.with_name("issue-40.md")
        self.data = synthetic()
        self.rows = self.data["points"]

    def publish(self):
        with contextlib.redirect_stdout(io.StringIO()):
            render(self.data, self.out)

    def reject(self):
        with self.assertRaises(ValueError):
            self.publish()
        self.assertFalse(self.draft.exists())
        self.assertNotIn("verdict", self.data)

    def test_complete(self):
        self.publish()
        self.assertTrue(self.draft.is_file())
        self.assertEqual(self.data["geomean"], 1.0)

    def test_duplicate_replaces_four_workers(self):
        self.rows[1] = self.rows[0].copy()
        self.reject()

    def test_missing_worker(self):
        self.rows.pop()
        self.reject()

    def test_wrong_worker(self):
        self.rows[-1]["workers"] = 8
        self.reject()

    def test_wrong_model(self):
        for r in self.rows[:2]:
            r["name"] = "other"
        self.reject()

    def test_wrong_entry(self):
        self.rows[0]["entry"] = "other"
        self.reject()

    def test_wrong_source(self):
        self.rows[1]["source_sha256"] = "0" * 64
        self.reject()

    def test_wrong_large_size(self):
        other = candidates(next(m for m in corpus() if m.name == "boulanger"))[1]
        for row in self.rows[-2:]:
            row.update(identity(other))
        self.reject()

    def test_uncalibrated(self):
        self.data["calibration"].pop()
        self.reject()

    def test_failed_calibration_stays_inconclusive(self):
        last = self.data["calibration"][-1]
        del last["probe"]
        last["timeout"] = True
        self.data["unscaled"] = ["boulanger"]
        del self.rows[-2:]
        self.publish()
        self.assertFalse(self.draft.exists())
        self.assertTrue(self.data["verdict"].startswith("Inconclusive"))

    def test_later_size_selected_after_short_probe(self):
        other = candidates(next(m for m in corpus() if m.name == "boulanger"))[1]
        self.data["calibration"][-1]["probe"]["guarded"]["seconds"] = 29
        self.data["calibration"].append(dict(**identity(other), probe={"guarded": {"seconds": 30}}))
        for row in self.rows[-2:]:
            row.update(identity(other))
        self.publish()
        self.assertTrue(self.draft.exists())

    def test_workers_disagree(self):
        row = self.rows[1]
        row["sites"]["map_index"] += 1
        row["warmup"]["sites"] = row["sites"].copy()
        self.reject()

    def test_bad_native_reference(self):
        row = next(r for r in self.rows if r["name"] == "multi_paxos")
        row["warmup"]["native_reference"]["answer"]["depth"] += 1
        self.reject()

    def test_missing_native_reference(self):
        row = next(r for r in self.rows if r["name"] == "sailfish")
        row["warmup"]["native_reference"] = None
        self.reject()

    def test_missing_cf1s_native_reference(self):
        row = next(r for r in self.rows if r["name"] == "cf1s_folklore")
        row["warmup"]["native_reference"] = None
        self.reject()

    def test_warmup_disagrees(self):
        self.rows[0]["warmup"]["plain"]["answer"]["depth"] += 1
        self.reject()

    def test_empty(self):
        self.rows.clear()
        self.reject()

    def test_missing_run(self):
        self.rows[0]["runs"].pop()
        self.reject()

    def test_answer_drift(self):
        self.rows[0]["runs"][0]["answer"]["depth"] += 1
        self.reject()

    def test_nonfinite_time(self):
        self.rows[0]["runs"][0]["seconds"] = float("nan")
        self.reject()

    def test_geomean_bar(self):
        for ratio, measurable in [(1.05, False), (1.051, True)]:
            with self.subTest(ratio=ratio):
                for row in self.rows:
                    for run in row["runs"]:
                        if run["arm"] == "guarded" and row["name"] != "control":
                            run["seconds"] = ratio
                self.publish()
                self.assertEqual(self.data["verdict"] != "Guards cost nothing measurable.", measurable)
                self.assertTrue(self.draft.exists())

    def test_bars(self):
        # Two exact boundaries, one hit, a tiny pair and the geomean floor.
        for row, (p, g) in zip(self.rows, [(1, 1.25), (2, 2.3), (2, 2.31), (0.24, 0.46), (0.25, 0.27)]):
            for run in row["runs"]:
                run["seconds"] = p if run["arm"] == "plain" else g
        self.publish()
        self.assertEqual([row["medians"]["over_bar"] for row in self.rows[:5]],
                         [False, False, True, False, False])
        self.assertAlmostEqual(self.data["geomean"], (1.25 * 1.15 * 1.155 * 1.08) ** (1/31))
