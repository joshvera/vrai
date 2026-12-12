"""Run from the repository root after building the pipeline property step's binaries.

Named outside `test_*.py` so the gate's binary-free `unittest discover` skips it;
pipeline.yml runs it after the build."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
DIFF = ROOT / "ci/elabdiff.py"
PIPELINE = ROOT / "formal/Pipeline/.lake/build/bin/pipeline"
SPOCK = ROOT / "spock/target/release/spock"
EXPORT = SPOCK.parent / "examples/surface_ast_dump"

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
ROWS = [
    "safety | model | run fair=0/0/0 | ok | ok",
    "supported | model | slow fair=0/0/0 | unchecked:slow | unchecked:slow",
    "supported | temporal State::stays_off | slow | unchecked:slow | unchecked:slow",
    "mixed | model | run fair=0/0/0 | open | ok",
    MIXED,
    "mixed | temporal State::can_stay | run | unsupported:translator: the temporal operator "
    "potentially_always | established:engine report",
    "ignored | model | run fair=1/0/1 | fairness not modelled | ok",
    "ignored | temporal State::stays_off | run | unsupported:fairness not modelled | established:engine report",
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
        data = subprocess.check_output([EXPORT, "specs/check.spock"], cwd=self.root)
        (self.root / "graphs").write_bytes(data)
        subprocess.run([sys.executable, DIFF, "graphs", "graphs", "src"], cwd=self.root,
                       check=True, capture_output=True)

    def compare(self, rows=ROWS, *, error=None, only=None, rust=SPOCK, pipeline=PIPELINE):
        (self.root / "ledger").write_text("".join(f"specs/check.spock {r}\n" for r in rows))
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
        self.compare(rows, only="mixed", pipeline=self.lean_report("p.pop()"),
                     error="missing ['property 3']")
        self.compare(rows, only="mixed", pipeline=self.lean_report("p.append(p[-1])"),
                     error="unexpected anonymous property")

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
p = out['properties']
{mutation}
print(json.dumps(out))
sys.exit(r.returncode)
""")
        shim.chmod(0o700)
        return shim

    def test_search_error_preserves_translation_and_fairness_blockers(self):
        for model in ("mixed", "ignored"):
            with self.subTest(model=model):
                reason = "unknown:search state limit"
                rows = [r.replace(" | open |", f" | {reason} |")
                        .replace(" | fairness not modelled |", f" | {reason} |")
                        .replace(" | established |", f" | {reason} |") for r in ROWS]
                shim = self.lean_report("out = dict(search='state limit')", model)
                self.compare(rows, only=model, pipeline=shim)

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


if __name__ == "__main__":
    unittest.main()
