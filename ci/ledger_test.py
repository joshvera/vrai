"""From formal/Pipeline with surface_ast_dump and spock on PATH:
lake env python3 ../../ci/ledger_test.py -v
"""
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

import ledger
from props_test import LAW

CMD = ["lean", "--run", "Main.lean"]
GARAGE = Path(__file__).resolve().parent / "fixtures/ledger-garage"


def garage_cases():
    # garage.spock binds one Alias, two Docs and two Replicas. A partial map
    # has one extra choice (absent) per key: Params = 7*6*9, row = (379+1)^2.
    domains = ledger.decode((GARAGE / "domains.json").read_text())
    return {f"Crdt<{instance}>::{law}": size ** arity
            for instance, size in domains.items()
            for arity, law in enumerate(("idempotent", "commutative", "associative"), 1)}


class Garage(unittest.TestCase):
    def test_law_budget(self):
        cases = garage_cases()
        self.assertEqual(cases["Crdt<Params>::associative"], 54_010_152)
        self.assertEqual(sum(n for n in cases.values() if n <= 1_000_000), 433_483)
        self.assertEqual({k for k, n in cases.items() if n > 1_000_000}, {
            "Crdt<Params>::associative",
            "Crdt<Deletable<Params>>::associative",
            "Crdt<Map<Replica, Deletable<Params>>>::commutative",
            "Crdt<Map<Replica, Deletable<Params>>>::associative",
        })

    def test_missing_child_result(self):
        # Isolate the join: no oversized cases or fairness to mask false success.
        law = dict(kind="law", alias="Laws::Crdt_commutative_Lww_Bool", emitted=True,
                   lean=ledger.result("proved", "other tier"),
                   rust=ledger.result("unchecked", "earlier stop"))
        parent = dict(claims=[law], engine=dict(mandatory={
            "safety": ledger.result("proved", "complete engine search")}))
        ledger.finish({"mc": parent}, "rust")
        self.assertEqual(law["rust"]["status"], "unchecked")
        self.assertEqual(parent["engine_outcome"], "partial_safety")
        self.assertEqual(ledger.run_outcome([parent["engine_outcome"]], False), "partial_safety")

    def garage_engine(self, source):
        # Request the pre-limit census only. Do not search Garage in Lean or
        # use the historical Rust counts as evidence for either tier.
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp) / "garage.spock"
            path.write_text(source)
            graph = path.with_suffix(".json")
            graph.write_text(ledger.checked(["surface_ast_dump", "--inventory", str(path)]))
            ir = ledger.indexed(ledger.decode(graph.read_text())["inventory"], "model", "Garage")
            evidence = ledger.decode(ledger.checked([*CMD, "ledger-evidence", str(graph)]))
            self.assertEqual(evidence["rows"], [])
            src = evidence["inventory"]
            laws = ledger.indexed(src["laws"], "alias", "Garage")
            self.assertCountEqual(ir["mc_laws"]["invariant"],
                                  [a for a, q in laws.items() if "mc" in q["included"]])
            inputs, rows = {}, {}
            for req in src["requests"]:
                name = req["model"]
                m = ledger.reconcile(str(path), graph, path.read_bytes(), req, {"ok": False},
                                     ir[name], src["declared"], laws)
                inputs[name] = m
                claims = [dict(q, key=k, lean=ledger.result("unchecked", "inventory only"))
                          for k, q in m.claims.items()]
                rows[name] = dict(claims=claims, safety="unchecked", raw={"stateless": False, "typeNames": []},
                                  settings={"fairness": True} if req["fairness"] else {})
            doc = {"models": rows}
            ledger.run_engine(SimpleNamespace(engine="spock", model=None), inputs, doc)
            self.assertNotIn("error", doc)
            return doc

    def test_garage(self):
        source = Path("../../spock/crates/spock/tests/fixtures/pure_traits/garage.spock").read_text()
        doc = self.garage_engine(source)
        parent, child = (doc["models"][n] for n in ("mc", "mc_laws"))
        self.assertEqual(parent["engine"]["mandatory"]["safety"]["status"], "proved")
        self.assertEqual(parent["engine_outcome"], "partial_safety")
        self.assertEqual(parent["engine"]["raw"][1]["distinct"], 61_952)
        self.assertEqual(child["engine"]["raw"][1]["distinct"], 433_483)
        self.assertEqual(child["engine_outcome"], "engine_complete")
        laws = [q for q in parent["claims"] if q["kind"] == "law"]
        cases = garage_cases()
        self.assertCountEqual([q["name"] for q in laws], cases.keys())
        for q in laws:
            emitted = cases[q["name"]] <= 1_000_000
            self.assertEqual(q["emitted"], emitted, q["name"])
            self.assertEqual(q["rust"]["status"], "proved" if emitted else "unchecked", q["name"])
        # Even without the independent fairness gap, the laws prevent completion.
        self.assertEqual(ledger.aggregate(parent["engine"]["mandatory"]["safety"],
                                          [q["rust"] for q in laws]), "partial_safety")
        self.assertEqual(doc["engine_outcome"], "partial_safety")

    def test_broken_tie(self):
        source = Path("../../spock/crates/spock/tests/fixtures/pure_traits/garage.spock").read_text()
        tie = "Lww { ts: self.ts, v: self.v.merge(o.v) }"
        self.assertEqual(source.count(tie), 1)
        broken = self.garage_engine(source.replace(tie, "self"))
        child = broken["models"]["mc_laws"]
        violation = child["engine"]["raw"][1]["outcome"]
        self.assertEqual(violation["kind"], "invariant")
        self.assertTrue(violation["name"].startswith("Laws::Crdt_commutative_"))
        laws = [q for q in broken["models"]["mc"]["claims"] if q["kind"] == "law"]
        self.assertEqual([q["alias"] for q in laws if q["rust"]["status"] != "unchecked"],
                         [violation["name"]])
        match, = [q for q in laws if q["alias"] == violation["name"]]
        self.assertTrue(match["emitted"])
        self.assertEqual(match["rust"]["status"], "unknown")
        self.assertEqual(child["engine"]["mandatory"]["safety"]["status"], "unknown")
        self.assertEqual(child["engine_outcome"], "incomplete")
        self.assertEqual(broken["engine_outcome"], "incomplete")


class Ledger(unittest.TestCase):
    def check(self, entry, code, *flags):
        run = subprocess.run([*CMD, "ledger", entry, *flags], text=True, capture_output=True)
        self.assertEqual(run.returncode, code, (run.stderr, run.stdout[:1200]))
        out = ledger.decode(run.stdout)
        self.assertEqual(out["schema"], ledger.SCHEMA)
        return out

    def test_complete(self):
        out = self.check("scripts/ledger.spock", 0, "--engine", "spock")
        self.assertEqual(out["engine_outcome"], "engine_complete")
        row = out["models"]["full"]
        self.assertIn("bindings=", row["bindings"])
        self.assertEqual([q["kind"] for q in row["claims"]],
                         ["invariant", "step_property", "temporal"])

    def test_incomplete(self):
        out = self.check("scripts/ledger-view.spock", 15)
        self.assertEqual(out["outcome"], "incomplete")
        self.assertEqual(out["models"]["projected"]["safety"], "unsupported")

    def test_subset(self):
        out = self.check("scripts/temporal.spock", 15, "--model", "supported")
        self.assertEqual(out["models"]["supported"]["outcome"], "complete")
        self.assertEqual(out["scope"], "subset")
        self.assertEqual(out["excluded"]["mixed"]["status"], "unchecked")
        self.assertNotIn("engine_outcome", out)

    def test_unsupported_fairness_withholds_safety(self):
        out = self.check("scripts/ledger-partial.spock", 15)
        self.assertEqual(out["outcome"], "incomplete")
        row = out["models"]["safety_only"]
        self.assertFalse(row["accepted"])
        self.assertEqual(row["safety"], "unsupported")
        self.assertIn("model's fairness", row["raw"]["error"])

    def test_mixed(self):
        rows = self.check("scripts/temporal.spock", 1)["models"]
        self.assertEqual(rows["refuted"]["safety"], "refuted")
        self.assertEqual(rows["refuted"]["claims"][0]["lean"]["status"], "unchecked")
        self.assertEqual(rows["ignored"]["outcome"], "incomplete")
        self.assertEqual(rows["ignored"]["claims"][-1]["lean"]["status"], "unsupported")
        for name, status in (("unclosed", "unknown"),
                             ("unproved", "unknown"), ("mixed", "unsupported")):
            self.assertEqual(rows[name]["claims"][-1]["lean"]["status"], status)
            self.assertEqual(rows[name]["outcome"], "partial_safety")

    def test_violation(self):
        out = self.check("scripts/temporal.spock", 15, "--model", "unproved", "--engine", "spock")
        row = out["models"]["unproved"]
        self.assertEqual(row["claims"][-1]["rust"]["status"], "unknown")
        self.assertEqual(row["engine"]["raw"][1]["outcome"]["kind"], "property")

    def test_empty(self):
        rows = self.check("scripts/ledger-empty.spock", 1)["models"]
        for name in ["empty", "excluded"]:
            self.assertEqual(rows[name]["safety"], "refuted")

    def test_law_and_refinement(self):
        law = self.check("scripts/ledger-law.spock", 0)["models"]
        self.assertIn("simple_laws", law)
        self.assertEqual(law["simple"]["claims"][0]["kind"], "law")
        ref = self.check("scripts/ledger-ref.spock", 0)["models"]["ref"]
        self.assertEqual(ref["claims"][0]["target"]["index"], 0)

    def test_all_laws_oversized(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "partial.spock"
            path.write_text(LAW.replace("0..=2", "0..=1000"))
            out = self.check(str(path), 15, "--engine", "spock")
            self.assertEqual(set(out["models"]), {"mc"})
            parent = out["models"]["mc"]
            law, = parent["claims"]
            self.assertEqual(law["name"], "Max<Q>::comm")
            self.assertFalse(law["emitted"])
            self.assertEqual(law["lean"], ledger.result("unchecked", "enumeration limit"))
            self.assertEqual(law["rust"]["status"], "unchecked")
            for key in ("outcome", "engine_outcome"):
                self.assertEqual(parent[key], "partial_safety")
                self.assertEqual(out[key], "partial_safety")

    def test_over_limit_and_constraints(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "partial.spock"
            path.write_text(LAW.replace("0..=2", "0..=1000"))
            rows = self.check(str(path), 15)["models"]
            self.assertEqual(rows["mc"]["claims"][0]["lean"]["status"], "unchecked")
            path.write_text(Path("scripts/ledger.spock").read_text().replace(
                " properties =", " constraints = [State::off]; properties ="))
            row = self.check(str(path), 15)["models"]["full"]
            self.assertEqual(row["safety"], "proved")
            self.assertEqual(row["claims"][-1]["lean"]["status"], "unsupported")

    def test_imported_behavior(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            unit = Path(tmp).resolve().relative_to(Path.cwd()) / "behavior.spock"
            unit.write_text("""struct State { b: Bool }
impl State {
    action init() -> State { require false; State { b: false } }
    action next(self) -> State { self }
}
spec main { init = State::init; next = State::next; }
""")
            entry = unit.with_name("entry.spock")
            for use, name in [("behavior as b", "b"), ("behavior", "behavior")]:
                with self.subTest(use=use):
                    entry.write_text(f"""use {use};
fn holds() -> Bool {{ true }}
model m {{ spec = {name}::main; assumptions = [holds]; }}
""")
                    out = self.check(str(entry), 15)
                    row = out["models"]["m"]
                    self.assertEqual(row["safety"], "unsupported")
                    self.assertFalse(row["raw"]["stateless"])
                    self.assertFalse(row["raw"]["checked"])
                    for k in ("init", "next"):
                        setting = row["settings"][k]
                        self.assertEqual(setting["file"], str(unit))
                        self.assertEqual(setting["value"], "State::" + k)
                    self.assertEqual(row["settings"]["assumptions"]["file"], str(entry))

    def test_lowered_violations(self):
        fixture = Path("../../spock/crates/spock/tests/fixtures/walk_violated.spock")
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / fixture.name
            path.write_bytes(fixture.read_bytes())
            for name, kind in [("property_later", "invariant"), ("property_stepped", "step_property")]:
                with self.subTest(model=name):
                    out = self.check(str(path), 15, "--model", name, "--engine", "spock")
                    row = out["models"][name]
                    claim, = row["claims"]
                    self.assertEqual(claim["kind"], "temporal")
                    self.assertEqual(claim["rust"]["status"], "unknown")
                    self.assertEqual(row["engine"]["raw"][1]["outcome"],
                                     {"kind": kind, "name": claim["name"]})

    def test_generated_violations(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "bad.spock"
            path.write_text("""struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 1 } }
    action next(self) -> State { State { x: 1 + 1 } }
}
model m { init = State::init; next = State::next; }
""")
            out = self.check(str(path), 1, "--engine", "spock")
            engine = out["models"]["m"]["engine"]
            self.assertEqual(engine["mandatory"]["safety"]["status"], "unknown")
            self.assertEqual(engine["raw"][1]["outcome"]["name"], "State.x: 0..=1")

    def test_law_alias(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "law.spock"
            path.write_text(Path("scripts/ledger-law.spock").read_text().replace("self || x", "!self"))
            rows = self.check(str(path), 1, "--engine", "spock")["models"]
            law, = rows["simple"]["claims"]
            self.assertEqual(law["rust"]["status"], "unknown")
            self.assertEqual(rows["simple_laws"]["engine"]["raw"][1]["outcome"]["name"], law["alias"])

    def test_engine_errors_preserve_lean(self):
        out = self.check("scripts/ledger-empty.spock", 150, "--engine", "spock")
        self.assertEqual(out["outcome"], "failure")
        for name in ("empty", "excluded"):
            row = out["models"][name]
            self.assertEqual((row["safety"], row["outcome"]), ("refuted", "failure"))
            self.assertIn("error", row["engine"])

    def test_malformed_first_report(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            bad = Path(tmp).resolve().relative_to(Path.cwd()) / "first"
            bad.write_text("""#!/bin/sh
if [ "$4" = safety ]; then echo '{'; else exec spock "$@"; fi
""")
            bad.chmod(0o700)
            out = self.check("scripts/temporal.spock", 150, "--engine", str(bad))
            rows = out["models"]
            self.assertEqual(len(rows), 8)
            self.assertIn("error", rows["safety"]["engine"])
            self.assertEqual(rows["safety"]["claims"][0]["rust"]["status"], "unchecked")
            self.assertEqual(rows["supported"]["engine_outcome"], "engine_complete")
            self.assertEqual(rows["refuted"]["outcome"], "failure")

    def test_invalid_search_evidence(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            bad = Path(tmp).resolve().relative_to(Path.cwd()) / "mutate"
            for change in ("r.update(generated=0, depth=0)", "del r['distinct_by_depth']",
                           "r.update(distinct_by_depth=[2])", "r.update(distinct_by_depth=[True])",
                           "r.update(depth=2, distinct_by_depth=[1,1])",
                           "r.update(generated=0)", "r.update(passed=False)",
                           "r.update(model='other')", "r.update(unchecked=['State::stays'])",
                           "r.update(outcome=dict(kind='invariant',name='State::foreign'),passed=False); code=12",
                           "sys.exit(0)"):
                with self.subTest(change=change):
                    bad.write_text(f"""#!/usr/bin/env python3
import json, subprocess, sys
p = subprocess.run(['spock', *sys.argv[1:]], stdout=subprocess.PIPE, check=True)
r = json.loads(p.stdout)
code = 0
{change}
print(json.dumps(r))
sys.exit(code)
""")
                    bad.chmod(0o700)
                    out = self.check("scripts/ledger.spock", 150, "--engine", str(bad))
                    self.assertEqual(out["engine_outcome"], "error")
                    row = out["models"]["full"]
                    self.assertIn("error", row["engine"])
                    self.assertFalse(any(q["rust"]["status"] == "proved" for q in row["claims"]))

    def test_engine_dependencies(self):
        out = self.check("scripts/ledger-law.spock", 0, "--engine", "spock")
        self.assertEqual(out["engine_outcome"], "engine_complete")
        out = self.check("scripts/ledger-ref.spock", 0, "--engine", "spock")
        self.assertEqual(out["engine_outcome"], "engine_complete")
        out = self.check("scripts/temporal.spock", 15, "--model", "ignored", "--engine", "spock")
        row = out["models"]["ignored"]
        self.assertEqual(row["engine_outcome"], "partial_safety")
        self.assertEqual(row["claims"][-1]["rust"]["status"], "unchecked")

    def test_missing_law_report(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            engine = Path(tmp) / "engine"
            engine.write_text("""#!/bin/sh
if [ "$4" = simple_laws ]; then exit 0; fi
exec spock "$@"
""")
            engine.chmod(0o700)
            out = self.check("scripts/ledger-law.spock", 150, "--engine", str(engine))
            parent = out["models"]["simple"]
            child = out["models"]["simple_laws"]
            self.assertIn("expected one Rust result, got 0", child["engine"]["error"])
            self.assertEqual(child["engine_outcome"], "incomplete")
            law, = parent["claims"]
            self.assertEqual(law["lean"]["status"], "proved")
            self.assertEqual(law["rust"]["status"], "unchecked")
            self.assertEqual(parent["engine_outcome"], "partial_safety")
            self.assertEqual(out["outcome"], "complete")
            self.assertEqual(out["engine_outcome"], "error")

    def test_missing_engine(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            out = self.check("scripts/ledger.spock", 150, "--engine", str(Path(tmp) / "missing"))
            row = out["models"]["full"]
            self.assertEqual(row["outcome"], "complete")
            self.assertIn("not attempted", row["engine"]["error"])
            self.assertEqual({q["rust"]["status"] for q in row["claims"]}, {"unchecked"})

    def test_generated_refinement_fairness(self):
        source = Path("scripts/ledger-ref.spock").read_text()
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "fair.spock"
            for fair in ("weakly_fair(State::idle)",
                         "weakly_fair(State::idle), strongly_fair(State::idle)"):
                with self.subTest(fairness=fair):
                    path.write_text(source.replace("next = State::idle;",
                                                   f"next = State::idle; fairness = [{fair}];"))
                    out = self.check(str(path), 0, "--engine", "spock")
                    self.assertEqual(out["engine_outcome"], "partial_safety")
                    self.assertEqual(out["models"]["ref"]["claims"][0]["rust"]["status"], "unchecked")

    def test_missing_refinement_checks(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            exporter = Path(tmp) / "export"
            for kind, change, problem in (
                ("step_property", "i['step_property'] = []", "missing"),
                ("temporal", "i['temporal'] = []", "missing"),
                ("step_property", "i['step_property'].append(ref + ': initial states')", "unexpected"),
                ("temporal", "i['temporal'].append(ref)", "unexpected"),
            ):
                with self.subTest(kind=kind, problem=problem):
                    exporter.write_text(f"""#!/usr/bin/env python3
import json, subprocess, sys
g = json.loads(subprocess.check_output(['surface_ast_dump', *sys.argv[1:]]))
i = g['inventory'][0]
ref = i['refinement'][0]
{change}
print(json.dumps(g))
""")
                    exporter.chmod(0o700)
                    out = self.check("scripts/ledger-ref.spock", 150, "--engine", "spock",
                                     "--exporter", str(exporter))
                    self.assertEqual(out["engine_outcome"], "error")
                    self.assertEqual(out["outcome"], "complete")
                    row = out["models"]["ref"]
                    self.assertIn(f"{problem} [('{kind}',", row["engine"]["error"])
                    self.assertEqual(row["engine"]["mandatory"]["safety"]["status"], "unchecked")
                    self.assertEqual(row["claims"][0]["lean"]["status"], "proved")
                    self.assertEqual(row["claims"][0]["rust"]["status"], "unchecked")

    def test_errors(self):
        self.check("scripts/ledger.spock", 150, "--model", "missing")
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp).resolve().relative_to(Path.cwd()) / "bad.spock"
            original = Path("scripts/ledger.spock").read_text()
            for value in ["State::off, State::off", "State::missing"]:
                path.write_text(original.replace("[State::off]", f"[{value}]"))
                self.check(str(path), 150)
            bad = Path(tmp).resolve().relative_to(Path.cwd()) / "bad-engine"
            bad.write_text('#!/bin/sh\necho {}\n')
            bad.chmod(0o700)
            out = self.check("scripts/ledger.spock", 150, "--engine", str(bad))
            self.assertEqual(out["models"]["full"]["safety"], "proved")
        with self.assertRaises(ValueError):
            ledger.decode('{"key":1,"key":2}')
        with self.assertRaises(ValueError):
            ledger.exact("keys", ["a", "b"], ["a"])
        with self.assertRaisesRegex(ValueError, "fairness"):
            ledger.model(None, {"settings": []}, {}, True)

    def test_aggregation(self):
        for s, expected in [("unknown", "incomplete"), ("proved", "complete")]:
            base = ledger.result(s, "test")
            self.assertEqual(ledger.aggregate(base, []), expected)
            self.assertEqual(ledger.aggregate(base, [ledger.result("refuted", "test")]), "failure")


if __name__ == "__main__":
    unittest.main()
