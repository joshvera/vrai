"""python3 -m unittest bench/perf/test_perf.py"""
import argparse
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(__file__))
import perf  # noqa: E402


def run(wall, rss, answer="a"):
    return {"failed": False, "consistent": True, "answer": answer, "wall": wall, "rss_mb": rss}


def args(gate=None):
    return argparse.Namespace(max_time=0.15, min_seconds=0.25, max_rss=0.10, min_mb=16,
                              max_geomean_time=0.05, gate=gate)


POINT = {"model": "m", "workers": 1, "engines": {
    "reference": run(10.0, 100.0),
    "head": run(10.0, 100.0),
    "unpacked": run(10.0, 400.0),
}}


class Compare(unittest.TestCase):
    def test_every_engine_is_gated_by_default(self):
        self.assertEqual(len(perf.compare([POINT], "reference", args())), 1)

    def test_an_ungated_engine_is_measured_but_not_gated(self):
        self.assertEqual(perf.compare([POINT], "reference", args(["head"])), [])

    def test_an_ungated_engine_must_still_answer_the_same(self):
        point = {**POINT, "engines": {**POINT["engines"], "unpacked": run(10, 100, "b")}}
        self.assertEqual(len(perf.compare([point], "reference", args(["head"]))), 1)


    def test_no_engine_is_gated_when_the_gate_is_empty(self):
        self.assertEqual(perf.compare([POINT], "reference", args([])), [])

    def test_small_slowdowns_that_add_up_fail_the_geomean(self):
        points = [{"model": f"m{i}", "workers": 1,
                   "engines": {"reference": run(10.0, 100.0), "head": run(10.8, 100.0)}}
                  for i in range(4)]
        problems = perf.compare(points, "reference", args(["head"]))
        self.assertEqual(len(problems), 1)
        self.assertIn("geomean +8.0%", problems[0])

    def test_the_geomean_skips_runs_too_short_to_time(self):
        point = {"model": "m", "workers": 1,
                 "engines": {"reference": run(0.1, 100.0), "head": run(0.2, 100.0)}}
        self.assertEqual(perf.compare([point], "reference", args(["head"])), [])


def crossed(distinct):
    """A spock reference and a warpspec engine whose own answers differ in shape, agreeing or
    not on the common answer."""
    spock = {**run(1.0, 10.0, {"outcome": {"kind": "ok"}, "generated": 7}), "kind": "spock",
             "common": {"passed": True, "distinct": 5, "depth": 2}}
    warpspec = {**run(1.0, 10.0, {"passed": True, "distinct": distinct, "depth": 2}),
                "kind": "warpspec",
                "common": {"passed": True, "distinct": distinct, "depth": 2}}
    return {"model": "m", "workers": 1, "engines": {"spock": spock, "warpspec": warpspec}}


class Kinds(unittest.TestCase):
    def test_a_bare_binary_is_spock(self):
        self.assertEqual(perf.parse_engine("a=bin/spock,SPOCK_PACK=0")["kind"], "spock")

    def test_a_prefix_names_the_kind(self):
        engine = perf.parse_engine("w=warpspec:bin/warpspec,WARPSPEC_CACHE_DIR=c")
        self.assertEqual((engine["kind"], os.path.basename(engine["bin"]), engine["env"]),
                         ("warpspec", "warpspec", {"WARPSPEC_CACHE_DIR": "c"}))

    def test_kinds_agree_on_the_common_answer(self):
        self.assertEqual(perf.compare([crossed(5)], "spock", args([])), [])

    def test_kinds_disagree_on_the_common_answer(self):
        self.assertEqual(len(perf.compare([crossed(6)], "spock", args([]))), 1)

    def test_common_answers_read_each_report(self):
        self.assertEqual(
            perf.common({"outcome": {"kind": "ok"}, "distinct": 5, "depth": 2}, "spock"),
            perf.common({"result": "ok", "stats": {"distinct": 5, "depth": 2}}, "warpspec"))

    def test_warpspec_skips_its_cache_unless_given_one(self):
        model = {"tla": "S.tla", "cfg": "S.cfg"}
        cold = perf.parse_engine("w=warpspec:ws")
        warm = perf.parse_engine("w=warpspec:ws,WARPSPEC_CACHE_DIR=c")
        self.assertIn("--no-cache", perf.warpspec_command(cold, model, 4))
        self.assertNotIn("--no-cache", perf.warpspec_command(warm, model, 4))


class EngineRoot(unittest.TestCase):
    MODEL = {"name": "m", "spec": "/shared/specs/a.spock", "rel": "specs/a.spock",
             "model": "x", "args": []}

    def test_an_engine_without_a_root_reads_the_shared_spec(self):
        engine = {"name": "old", "bin": "/b", "env": {}}
        self.assertEqual(perf.spock_command(engine, self.MODEL, 1)[-1], "/shared/specs/a.spock")

    def test_an_engine_root_reroots_the_spec(self):
        engine = {"name": "head", "bin": "/b", "env": {}, "root": "/new"}
        self.assertEqual(perf.spock_command(engine, self.MODEL, 1)[-1], "/new/specs/a.spock")

    def test_exact_is_explicit_for_both_new_engines_and_opt_in_for_the_harness(self):
        for name in ("upstream", "head", "head-unpacked"):
            engine = perf.parse_engine(f"{name}=bin/spock")
            self.assertNotIn("--exact", perf.spock_command(engine, self.MODEL, 4))
            engine["exact"] = True
            cmd = perf.spock_command(engine, self.MODEL, 4)
            for flag in ("--exact", "--local", "--no-cache", "--no-config", "--ignore-expect"):
                self.assertEqual(cmd.count(flag), 1)
            self.assertEqual(cmd[cmd.index("--workers") + 1], "4")

    def test_only_pre_import_vrai_uses_implicit_exact_search(self):
        engine = dict(perf.parse_engine("before=bin/spock"), exact=True, vrai_015=True)
        cmd = perf.spock_command(engine, self.MODEL, 1)
        self.assertIn("--no-config", cmd)
        self.assertIn("--ignore-expect", cmd)
        self.assertFalse({"--exact", "--local", "--reduce", "--por", "--coi"}.intersection(cmd))

    def test_missing_counts_or_a_different_request_cannot_agree_by_accident(self):
        good = dict(spec=self.MODEL["spec"], model="x", outcome={"kind": "ok"},
                    distinct=4, generated=9, depth=3, trace=[], unchecked=[])
        self.assertTrue(perf.complete_exact(good, self.MODEL["spec"], "x"))
        for bad in (None, {}, dict(good, model="y"), dict(good, spec="other.spock"),
                    dict(good, generated=None), dict(good, depth=True), dict(good, distinct=0),
                    dict(good, unchecked=["inv"]), dict(good, trace=None),
                    dict(good, outcome={"kind": "error"})):
            self.assertFalse(perf.complete_exact(bad, self.MODEL["spec"], "x"), bad)


if __name__ == "__main__":
    unittest.main()
