"""Run from the repository root after building the pipeline property step's binaries.

Named outside `test_*.py` so the gate's binary-free `unittest discover` skips it;
pipeline.yml runs it after the build."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
DIFF = ROOT / "ci/elabdiff.py"
PIPELINE = ROOT / "formal/Pipeline/.lake/build/bin/pipeline"
SPOCK = ROOT / "spock/target/release/spock"
EXPORT = Path(os.environ.get("SPOCK_EXPORT", SPOCK.parent / "examples/surface_ast_dump"))

LAW = """trait Max {
    fn max(self, o: Self) -> Self;
    law comm(a: Self, b: Self) { a.max(b) == b.max(a) }
}
type Q = 0..=2;
impl Max for Q { fn max(self, o: Q) -> Q { if o > self { o } else { self } } }
struct State { b: Bool }
impl State {
    action init() -> State { State { b: false } }
    action next(self) -> State { self }
}
model mc { init = State::init; next = State::next; }
"""

OUTSIDE = "inventory | unchecked:outside temporal comparison | unchecked:outside temporal comparison"
HELD = "run | established | established:engine report"
MIXED = f"mixed | temporal State::stays_off | {HELD}"
REFUSAL = ("unsupported:translation: translator: the model's fairness is not modelled "
           "(translator: fairness: not a list of fairness conditions)")
ROWS = [
    "safety | model | run fair=0/0/0 | ok | ok",
    "supported | model | slow fair=0/0/0 | unchecked:slow | unchecked:slow",
    "supported | temporal State::stays_off | slow | unchecked:slow | unchecked:slow",
    "mixed | model | run fair=0/0/0 | open | ok",
    MIXED,
    "mixed | temporal State::can_stay | run | unsupported:translator: the temporal operator "
    "potentially_always | established:engine report",
    f"ignored | model | run fair=1/-/1 | {REFUSAL} | ok",
    f"ignored | temporal State::stays_off | run | {REFUSAL} | established:engine report",
    "unproved | model | run fair=0/0/0 | open | property State::turns_on",
    "unproved | temporal State::turns_on | run | unknown:not shown | unknown:reported violation",
] + [f"{m} | invariant State::off | {OUTSIDE}"
     for m in ("safety", "supported", "mixed", "ignored", "unproved")]


class PropertyComparison(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "specs").mkdir()
        self.source = self.root / "specs/check.spock"
        fixture = (ROOT / "formal/Pipeline/scripts/temporal.spock").read_text()
        # Use the acceptance fixtures with ordinary Rust reports. The unclosed
        # fixture exercises a Rust execution error, not a property verdict.
        self.source.write_text(fixture.split("model unclosed")[0] + "model unproved" +
                               fixture.split("model unproved")[1].split("//")[0])
        self.graphs()

    def graphs(self):
        specs = sorted(p.relative_to(self.root) for p in (self.root / "specs").glob("*.spock"))
        data = subprocess.check_output([EXPORT, *specs], cwd=self.root)
        (self.root / "graphs").write_bytes(data)
        subprocess.run([sys.executable, DIFF, "graphs", "graphs", "src"], cwd=self.root,
                       check=True, capture_output=True)

    def compare(self, rows=ROWS, *, extra=(), error=None, only=None, rust=SPOCK, pipeline=PIPELINE):
        ledger = [f"specs/check.spock {r}" for r in rows]
        (self.root / "ledger").write_text("".join(f"{r}\n" for r in [*ledger, *extra]))
        cmd = [sys.executable, DIFF, "props", pipeline, "src", ".", "ledger",
               "--spock-bin", rust, "--exporter", EXPORT]
        if only:
            cmd += ["--only", only]
        r = subprocess.run(cmd, text=True, cwd=self.root, capture_output=True)
        if error:
            self.assertNotEqual(r.returncode, 0, r.stdout)
            self.assertIn(error, r.stderr)
        else:
            self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout

    def test_full_mixed_ignored_fairness_unknown_empty_and_slow(self):
        out = self.compare()
        self.assertIn("unresolved=4", out)
        self.assertIn("refuted=0", out)

    def test_subset_is_investigative(self):
        self.assertIn("investigative subset", self.compare(only="mixed"))

    def test_source_only_inventory_requires_both_refusals_and_all_claims(self):
        # trcensus requires a concrete model. Keep the ordinary batch and its verdicts.
        ghost = self.source.with_name("ghost.spock")
        source = (ROOT / "spock/examples/escrow_ghost.spock").read_text().split("model leaked_fee")[0]
        ghost.write_text(source)
        self.graphs()
        model = ("specs/ghost.spock conserved_escrow | model | unlowered constrained | unsupported:a `let` binds "
                 "a name or a tuple of names; use `match` for the rest | unsupported:unsupported ghost fields")
        claim = ("specs/ghost.spock conserved_escrow | invariant State::conserved | inventory"
                 + " | unchecked:no concrete IR" * 2)
        self.compare(extra=[model, claim])
        self.compare(extra=[model], error="invariant State::conserved")
        for old in ("unsupported:a `let`", "unsupported:unsupported ghost fields"):
            self.compare(extra=[model.replace(old, "ok"), claim], error="property regression")
        self.compare(extra=[model.replace("unlowered", "run"), claim], error="no concrete IR")
        ghost.write_text(source.replace("invariants =", "properties = [eventually(State::conserved)]; invariants ="))
        self.graphs()
        self.compare(extra=[model, claim], error="unsupported setting properties")

    def test_missing_model(self):
        self.compare([r for r in ROWS if not r.startswith("safety ")], error="specs/check.spock safety")

    def test_missing_expected_property(self):
        self.compare([r for r in ROWS if r != MIXED], error="temporal State::stays_off")

    def test_duplicate_expected_property(self):
        self.compare(ROWS + [MIXED], error="duplicate ('specs/check.spock mixed', 'temporal State::stays_off')")

    def test_stale_claim_and_status_regression(self):
        self.compare(ROWS + ["mixed | temporal State::stale | " + HELD], error="State::stale")
        self.compare([r.replace("unknown:not shown", "refuted") for r in ROWS],
                     error="specs/check.spock unproved temporal State::turns_on: expected")

    def test_missing_graph(self):
        (self.root / "src/specs_check.json").unlink()
        self.compare(error="specs/check.spock: missing graph")

    def test_failed_export_cannot_reuse_stale_graph(self):
        self.source.write_text("model {")
        self.compare(error="specs/check.spock: export failed")

    def test_missing_rust_result(self):
        self.compare(rust="/usr/bin/true", error="specs/check.spock safety: expected one Rust result")

    def rust_report(self, mutation):
        shim = self.root / "rust"
        shim.write_text(f"""#!{sys.executable}
import json, subprocess, sys
r = subprocess.run([{str(SPOCK)!r}, *sys.argv[1:]], capture_output=True)
out = json.loads(r.stdout)
{mutation}
print(json.dumps(out))
sys.exit(r.returncode)
""")
        shim.chmod(0o700)
        return shim

    def test_engine_disagreement_even_with_unsupported_sibling(self):
        shim = self.rust_report("""
out["outcome"] = dict(kind="property", name="State::stays_off")
out["passed"] = False
r.returncode = 13
""")
        self.compare(only="mixed", rust=shim, error="State::stays_off: Rust violation disagrees")

    def test_stateful_success_requires_positive_distinct_states(self):
        for value in (0, -1, True, None):
            with self.subTest(distinct=value):
                shim = self.rust_report(f"out['distinct'] = {value!r}")
                self.compare(only="mixed", rust=shim,
                             error="specs/check.spock mixed: expected positive Rust distinct")

    def test_stateless_assumptions_allow_zero_states(self):
        self.source.write_text("fn yes() -> Bool { true }\nmodel facts { assumptions = [yes]; }")
        self.graphs()
        self.compare(["facts | model | run fair=0/0/0 | initial conditions not shown | ok"])

    def test_inline_requests_keep_positions_and_source_offsets(self):
        self.source.write_text(self.source.read_text().replace(
            "State::stays_off, State::can_stay",
            "always(State::off), State::stays_off, eventually(State::on)"))
        self.graphs()
        source = self.source.read_bytes()
        first = source.rindex(b"always(State::off)")
        third = source.rindex(b"eventually(State::on)")
        reason = "run | unsupported:translator: a reference that is not a name"
        rows = [
            "mixed | model | run fair=0/0/0 | open | property property 3",
            f"mixed | invariant State::off | {OUTSIDE}",
            f"mixed | temporal property 1@{first} | {reason} | unchecked:early stop",
            "mixed | temporal State::stays_off | run | established | unchecked:early stop",
            f"mixed | temporal property 3@{third} | {reason} | unknown:reported violation",
        ]
        self.compare(rows, only="mixed")
        self.compare(rows, only="mixed", pipeline=self.lean_report("p.reverse()"))
        self.compare(rows, only="mixed", pipeline=self.lean_report("p.pop()"),
                     error=f"missing ['property 3@{third}']")
        self.compare(rows, only="mixed", pipeline=self.lean_report("p.append(p[-1])"),
                     error=f"duplicate property 3@{third}")
        self.compare(rows, only="mixed", pipeline=self.lean_report("p[-1]['property'] = '?'"),
                     error="unexpected anonymous property")
        self.compare(rows, only="mixed", pipeline=self.lean_report(
            f"p[-1]['property'] = 'property 3@{first}'"), error=f"missing ['property 3@{third}']")

    def test_pointwise_diff_checks_inline_shape_and_state_predicate(self):
        # Freeze real Rust IR, then change just the inline request on the Lean side.
        source = self.source.read_text().replace("State::can_stay", "eventually(State::on)")
        self.source.write_text(source)
        subprocess.run([EXPORT.with_name("ir_dump"), ".", "specs/check.spock"], cwd=self.root,
                       check=True, capture_output=True)
        cmd = [PIPELINE, "diff", "src/specs_check.json", "mixed", "specs_check__mixed.json",
               "10", "0", "1"]
        self.graphs()
        match = subprocess.run(cmd, cwd=self.root, capture_output=True, text=True)
        self.assertEqual(match.returncode, 0, match.stdout + match.stderr)
        for request, evidence in [
            ("always(State::on)", "property property 2: spock's formula has another shape"),
            ("eventually(State::off)", "property property 2.eventually: spock false, elab true"),
        ]:
            with self.subTest(request=request):
                self.source.write_text(source.replace(
                    "State::stays_off, eventually(State::on)", f"State::stays_off, {request}"))
                self.graphs()
                diff = subprocess.run(cmd, cwd=self.root, capture_output=True, text=True)
                self.assertEqual(diff.returncode, 1, diff.stdout + diff.stderr)
                self.assertIn(evidence, diff.stdout)

    def lean_report(self, mutation, model="mixed"):
        # Corrupt only the real command's result at the subprocess boundary.
        shim = self.root / "pipeline"
        shim.write_text(f"""#!{sys.executable}
import json, os, subprocess, sys
cmd = [{str(PIPELINE)!r}, *sys.argv[1:]]
if cmd[1] != 'props' or cmd[-1] != {model!r}:
    os.execv(cmd[0], cmd)
r = subprocess.run(cmd, capture_output=True)
out = json.loads(r.stdout)
p = out.get('properties')
{mutation}
print(json.dumps(out))
sys.exit(r.returncode)
""")
        shim.chmod(0o700)
        return shim

    def test_search_error_preserves_translation_blockers(self):
        reason = "unknown:search state limit"
        rows = [r.replace(" | open |", f" | {reason} |")
                .replace(" | established |", f" | {reason} |") for r in ROWS]
        self.compare(rows, only="mixed", pipeline=self.lean_report("out = dict(search='state limit')"))

    def test_fairness_refusal_cannot_be_replaced_by_search(self):
        shim = self.lean_report("out = dict(search='state limit')", "ignored")
        self.compare(only="ignored", pipeline=shim, error="inconsistent refusal")

    def test_observed_deletion_and_duplicate(self):
        for op, error in [('p.pop()', "missing ['can_stay']"),
                          ('p.append(p[0])', 'duplicate stays_off')]:
            with self.subTest(mutation=op):
                self.compare(error=error, pipeline=self.lean_report(op))

    def test_generated_and_over_limit_laws(self):
        model = "mc | model | no-temporal fair=0/0/0 | unchecked:no-temporal | unchecked:no-temporal"
        law = "mc | law Max<Q>::comm | inventory"
        self.source.write_text(LAW)
        self.graphs()
        self.compare([model, law + " | unchecked:mc_laws Laws::Max_comm_Q" * 2,
                      "mc_laws | model | no-temporal fair=0/0/0 parent=mc | unchecked:no-temporal | unchecked:no-temporal"])
        self.source.write_text(LAW.replace("0..=2", "0..=1000"))
        self.graphs()
        self.compare([model, law + " | unchecked:enumeration limit" * 2])
        self.compare([model], error="law Max<Q>::comm")


class HeadlineInventory(unittest.TestCase):
    """Exercise the same property comparison with source and ledger changed together."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "specs").mkdir()
        (self.root / "ci").mkdir()
        (self.root / "docs/review").mkdir(parents=True)
        self.items = self.root / "docs/review/items.toml"
        self.items.write_text('[[claim]]\nid="C2"\ntitle="Liveness"\nitems=["Stab"]\n'
                              '[[claim]]\nid="C4"\ntitle="Translator"\nitems=["propsOf"]\n'
                              '[[item]]\nid="Stab"\nrepo="vrai"\nfile="Live.lean"\n'
                              '[[item]]\nid="propsOf"\nrepo="vrai"\nfile="Full.lean"\n')
        self.expected = self.root / "ci/props_expected.txt"
        self.snapshot = self.root / "ci/props_inventory.txt"
        self.notes = self.root / "ci/props_explanations.txt"
        self.notes.write_text("")
        self.model = "specs/check.spock live"
        self.key = f"{self.model} | temporal State::goal"
        self.snapshot.write_text(f"C2,C4 | {self.key} | checked | checked | antecedent\n")
        self.git("init", "-q")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def baseline(self):
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org",
                 "commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def fixture(self, formula="always(State::off)", policy="run", verdict="ok", engine="ok",
                result=HELD, name="goal"):
        source = (ROOT / "formal/Pipeline/scripts/temporal.spock").read_text().split("model safety")[0]
        source = source.replace("fn stays_off() -> Temporal { always(State::off) }",
                                "fn goal() -> Temporal { " + formula + " }")
        request = f"properties = [State::{name}];" if result else ""
        (self.root / "specs/check.spock").write_text(source + """
model live {
    init = State::init;
    next = State::idle;
    """ + request + "\n}\n")
        rows = [f"{self.model} | model | {policy} fair=0/0/0 | {verdict} | {engine}"]
        if result:
            rows.append(f"{self.model} | temporal State::{name} | {result}")
        self.expected.write_text("\n".join(rows) + "\n")

    def compare(self, base, message):
        import argparse
        import elabdiff
        import props

        data = subprocess.check_output([EXPORT, "specs/check.spock"], cwd=self.root)
        graphs = self.root / "src"
        graphs.mkdir()
        (graphs / "specs_check.json").write_bytes(data)
        args = argparse.Namespace(expected=self.expected, only=None, pipeline=str(PIPELINE),
                                  spock=self.root, ast=graphs, exporter=EXPORT, spock_bin=SPOCK,
                                  inventory_base=base)
        with self.assertRaisesRegex(ValueError, message):
            props.compare(args, elabdiff.stem)

    def refusal(self):
        self.fixture("potentially_always(State::off)", verdict="open",
                     result="run | unsupported:translator: the temporal operator "
                            "potentially_always | established:engine report")

    def test_refusal_even_when_rust_still_checks(self):
        base = self.baseline()
        self.refusal()
        self.compare(base, "unexplained.*State::goal.*lean.*refused")

    def test_unknown_even_when_engine_reports_violation(self):
        base = self.baseline()
        self.fixture("eventually(State::on)", verdict="open", engine="property State::goal",
                     result="run | unknown:not shown | unknown:reported violation")
        self.compare(base, "unexplained.*State::goal.*rust.*unknown")

    def test_omitted_with_incomplete_explanation(self):
        base = self.baseline()
        self.notes.write_text(f"C2 | {self.key} | lean | omitted | too slow | \n")
        self.fixture(policy="slow", verdict="unchecked:slow", engine="unchecked:slow",
                     result="slow | unchecked:slow | unchecked:slow")
        self.compare(base, "issue")

    def test_disappeared_even_if_previously_unchecked(self):
        self.snapshot.write_text(f"C2,C4 | {self.key} | refused | omitted | antecedent\n")
        base = self.baseline()
        self.fixture(name="can_stay", verdict="open",
                     result="run | unsupported:translator: the temporal operator "
                            "potentially_always | established:engine report")
        self.compare(base, "unexplained.*State::goal.*removed")

    def test_empty_even_with_model(self):
        base = self.baseline()
        self.fixture(policy="no-temporal", verdict="unchecked:no-temporal",
                     engine="unchecked:no-temporal", result=None)
        self.compare(base, "empty property inventory")

    def test_omission_even_with_updated_snapshot_and_partial_waiver(self):
        base = self.baseline()
        self.fixture(policy="slow", verdict="unchecked:slow", engine="unchecked:slow",
                     result="slow | unchecked:slow | unchecked:slow")
        self.snapshot.write_text(f"C2,C4 | {self.key} | omitted | omitted | antecedent\n")
        self.notes.write_text(f"C2 | {self.key} | lean | omitted | exhausts memory | #175\n")
        self.compare(base, "unexplained.*C4.*State::goal.*lean.*omitted")

    def test_stale_explanation_cannot_excuse_new_loss(self):
        self.notes.write_text(self.explain_refusal())
        base = self.baseline()
        self.refusal()
        self.compare(base, "unexplained.*State::goal.*lean.*refused")

    def test_stale_inventory(self):
        base = self.baseline()
        self.fixture()
        self.snapshot.write_text("")
        self.compare(base, "stale ci/props_inventory")

    def generate(self):
        subprocess.run([sys.executable, DIFF, "props-inventory", "--write"], cwd=self.root,
                       check=True)

    def record_run(self, path):
        """Feed the generated inventory the ordinary differential's real model rows."""
        import argparse
        import elabdiff
        import props

        graphs = self.root / "src"
        graphs.mkdir(exist_ok=True)
        data = subprocess.check_output([EXPORT, path], cwd=self.root)
        (graphs / (elabdiff.stem(path) + ".json")).write_bytes(data)
        args = argparse.Namespace(pipeline=str(PIPELINE), spock=self.root, ast=graphs,
                                  exporter=EXPORT, spock_bin=SPOCK)
        models = props.inventory(args, elabdiff.stem)
        rows = [" | ".join([m.key, *row]) for m in models.values()
                for row in props.observe(args, m, "run")]
        self.expected.write_text("\n".join(rows) + "\n")
        self.generate()

    def replace_binding(self, baseline):
        from hashlib import sha256

        path = "specs/cat.spock"
        source = (ROOT / "spock" / path).read_text()
        old = "const BOXES = 6;"
        new = "const BOXES = 5;"
        self.assertIn(old, source)
        (self.root / path).write_text(source)
        self.record_run(path)
        held = f"{path} even_boxes | temporal State::victory | {HELD}"
        self.assertIn(held, self.expected.read_text())
        if baseline == "bootstrap":
            # PR 178 has a model ledger but no headline snapshot.
            self.snapshot.unlink()
            self.notes.unlink()
        elif baseline == "legacy":
            # The reviewed snapshot retained names and statuses but no bindings.
            self.snapshot.write_text(
                "# claims | entry model | requested property | Lean | Rust | gaps\n" +
                "".join(f"C2,C4 | {path} {model} | temporal State::victory | checked | checked | antecedent\n"
                        for model in ("even_boxes", "odd_boxes")))
        base = self.baseline()
        self.notes.write_text("")
        (self.root / path).write_text(source.replace(old, new))
        self.record_run(path)
        self.assertIn(held, self.expected.read_text())
        key = f"{path} even_boxes bindings={sha256(old.encode()).hexdigest()} | temporal State::victory"
        result = subprocess.run([sys.executable, DIFF, "props-inventory", "--base", base],
                                cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0, "six boxes disappeared with unchanged verdicts")
        for cid in ("C2", "C4"):
            self.assertIn(f"unexplained loss: {cid} | {key} | both | removed", result.stderr)
        self.notes.write_text("".join(f"{c} | {key} | both | removed | reduced bound | #175\n"
                                      for c in ("C2", "C4")))
        self.refresh_and_check(base)

    def test_same_name_binding_change_from_bootstrap(self):
        self.replace_binding("bootstrap")

    def test_same_name_binding_change_from_legacy_snapshot(self):
        self.replace_binding("legacy")

    def test_same_name_binding_change_from_inventory(self):
        self.replace_binding("inventory")

    def test_constrained_closure_survives_run_and_ignored_fairness(self):
        self.fixture()
        source = self.root / "specs/check.spock"
        source.write_text(source.read_text().replace("model live {", """
model plain {
    init = State::init;
    next = State::idle;
    properties = [State::goal];
}
model live {
    constraints = [State::off];""") + """
model ignored {
    ..live;
    fairness = [weakly_fair(State::idle, changes: fn(s: State) { s.b })];
}
""")
        self.record_run("specs/check.spock")
        rows = self.snapshot.read_text().splitlines()
        self.assertIn(" | constraints not supported | ok", self.expected.read_text())
        self.assertIn(f" | {REFUSAL} | ok", self.expected.read_text())
        for model in ("plain", "live", "ignored"):
            with self.subTest(model=model):
                row, = [r for r in rows if f"specs/check.spock {model} | temporal" in r]
                self.assertEqual("constrained closure" in row, model != "plain", row)

    def cached_tree(self):
        from test_memo import keys

        self.fixture()
        self.record_run("specs/check.spock")
        self.baseline()
        return keys(self.root, "pipeline")

    def check_memo_hit(self, original, expected_error):
        from test_memo import keys

        self.baseline()
        self.assertEqual(keys(self.root, "pipeline"), original)
        # A hit skips build. Replay the inventory commands before the lookup,
        # using the workflow's actual baseline and this fixture's Git history.
        workflow = (ROOT / ".github/workflows/pipeline.yml").read_text()
        before_lookup = workflow.split("  memo:\n", 1)[1].split("      - id: memo", 1)[0]
        failures = []
        for line in before_lookup.splitlines():
            if line.strip().startswith("run: python3 ci/elabdiff.py props-inventory "):
                args = line.split("props-inventory ", 1)[1].split()
                result = subprocess.run([sys.executable, DIFF, "props-inventory", *args],
                                        cwd=self.root, capture_output=True, text=True)
                if result.returncode:
                    failures.append(result.stderr)
        self.assertIn(expected_error, "".join(failures), "memo hit accepted invalid coverage")
        self.assertIn("fetch-depth: 2", before_lookup)

    def test_pipeline_memo_revert(self):
        original = self.cached_tree()
        added = f"{self.model} | temporal State::added"
        source = self.root / "specs/check.spock"
        source.write_text(source.read_text().replace("fn can_stay() -> Temporal { potentially_always",
                                                     "fn added() -> Temporal { always")
                         .replace("[State::goal]", "[State::goal, State::added]"))
        self.record_run("specs/check.spock")
        self.assertIn(f"{added} | {HELD}", self.expected.read_text())
        self.baseline()
        self.fixture()
        self.record_run("specs/check.spock")
        self.check_memo_hit(original, f"unexplained loss: C2 | {added} | both | removed")

    def test_pipeline_memo_manifest_only(self):
        original = self.cached_tree()
        self.items.write_text(self.items.read_text().replace('items=["Stab"]', 'items=[]'))
        self.check_memo_hit(original, "C2: missing inventory scope")

    def explain_refusal(self):
        return "".join(f"{cid} | {self.key} | lean | refused | unsupported operator | #175\n"
                       for cid in ("C2", "C4"))

    def refresh_and_check(self, base):
        for mode in (["--write"], ["--base", base]):
            subprocess.run([sys.executable, DIFF, "props-inventory", *mode],
                           cwd=self.root, check=True)

    def test_explained_refusal(self):
        base = self.baseline()
        self.refusal()
        self.notes.write_text(self.explain_refusal())
        self.refresh_and_check(base)
        self.assertIn(f"C2,C4 | {self.key} | refused | checked", self.snapshot.read_text())

    def test_gain(self):
        self.snapshot.write_text(f"C2,C4 | {self.key} | unknown | omitted | antecedent\n")
        base = self.baseline()
        self.fixture()
        self.refresh_and_check(base)
        self.assertIn("# C2 | 1 | 1 0 0 0 | 1 0 0 0", self.snapshot.read_text())


if __name__ == "__main__":
    unittest.main()
