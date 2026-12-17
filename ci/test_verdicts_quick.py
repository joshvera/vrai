"""Exercise the verdict workflow with real Git trees and fixture Lean and spock binaries."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest

import filters_check

WORKFLOW = Path(".github/workflows/verdicts.yml")


def executable(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/bin/bash\n" + body)
    path.chmod(0o755)


class VerdictWorkflow(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        step, = [block.split("      - uses:")[0] for block in WORKFLOW.read_text().split("        run: |\n")
                 if "python3 ci/elabdiff.py verdicts " in block]
        # Scale both thresholds down for the small fixture corpus.
        self.step = textwrap.dedent(step).replace("floor=62", "floor=2").replace("--min-agree 195", "--min-agree 10")
        ci = self.root / "ci"
        ci.mkdir()
        for name in ("elabdiff.py", "refusals.py", "memo.py", "verdicts_quick.py"):
            if Path("ci", name).exists():
                shutil.copy(Path("ci", name), ci)
        (ci / "verdicts_allow.txt").touch()
        (ci / "verdicts_quick_floor.txt").write_text("2\n")
        self.quick = ci / "verdicts_quick.txt"
        self.quick.write_text("specs/demo.spock m0\nspecs/demo.spock m1\n")
        (self.root / "src").mkdir()
        (self.root / "spock/specs").mkdir(parents=True)
        (self.root / "spock/specs/demo.spock").touch()
        self.graph = dict(entry="specs/demo.spock", models=[f"m{i}" for i in range(19)])
        self.export = self.root / "graphs.jsonl"
        self.export.write_text(json.dumps(self.graph) + "\n")
        (self.root / "src/specs_demo.json").write_text(self.export.read_text())
        self.census = self.root / "census"
        self.census.write_text("".join(json.dumps(dict(spec="src/specs_demo.json", model=f"m{i}",
                                                      ok=i != 18, assumptions_only=False, error="unsupported")) + "\n"
                                      for i in range(19)))
        (ci / "elab_refused.txt").write_text("specs_demo__m18\n")
        executable(self.root / "formal/Pipeline/.lake/build/bin/pipeline", """
if [[ $1 == census ]]; then if [[ $2 == src/specs_demo.json ]]; then cat census; fi
elif [[ $3 == m0 && -f m0.json ]]; then cat m0.json
elif [[ $3 == "$UNKNOWN" ]]; then printf '{"model":"%s","verdict":"unknown"}\\n' "$3"
else printf '{"model":"%s","verdict":"safe","distinct":1,"generated":0,"depth":0}\\n' "$3"
fi
""")
        executable(self.root / "spock/target/release/spock", """
printf '{"model":"%s","outcome":{"kind":"ok"},"distinct":1,"generated":0,"depth":0}\\n' "$6"
""")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    def git(self, *args):
        return subprocess.check_output(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org",
                                        "-c", "commit.gpgSign=false", *args], cwd=self.root, text=True).strip()

    def verdict(self, full=False, unknown=""):
        return subprocess.run(["bash", "-e", "-c", self.step], cwd=self.root,
                              env=dict(os.environ, FULL=str(full).lower(), GITHUB_SHA=self.git("rev-parse", "HEAD"),
                                       UNKNOWN=unknown), capture_output=True, text=True)

    def models(self):
        result = self.verdict()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((self.root / "work-verdicts/verdicts.json").read_text())
        return {row["model"] for row in report["models"]}

    def test_memo_equivalent_commits_rotate_together(self):
        def key():
            return subprocess.check_output(["python3", "ci/memo.py", "key", "--suite", "verdicts"], cwd=self.root)
        original = key()
        first = self.models()
        self.assertEqual(len(first), 10)
        self.assertTrue({"m0", "m1"} <= first)
        self.assertNotIn("m18", first)
        self.assertEqual(first, self.models())
        self.git("commit", "--allow-empty", "-qm", "same tree")
        self.assertEqual(original, key())
        self.assertEqual(first, self.models())
        (self.root / "spock/specs/demo.spock").write_text("// changed")
        self.git("commit", "-qam", "changed input")
        self.assertNotEqual(original, key())
        self.assertNotEqual(first, self.models())

    def test_rotations_cover_the_accepted_corpus(self):
        selector = self.step.split('if [ "$FULL" = true ]; then')[0]
        seen = set()
        for i in range(24):
            (self.root / "spock/specs/demo.spock").write_text(f"// variant {i}")
            self.git("commit", "-qam", "change corpus")
            result = subprocess.run(["bash", "-e", "-c", selector], cwd=self.root,
                                    env=dict(os.environ, FULL="false", GITHUB_SHA=self.git("rev-parse", "HEAD")),
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            batch = set((self.root / "selected.txt").read_text().splitlines())
            self.assertEqual(len(batch), 10)
            seen.update(batch)
        self.assertEqual(seen, {f"specs/demo.spock m{i}" for i in range(18)})

    def test_checked_in_floor(self):
        quick = {line.strip() for line in Path("ci/verdicts_quick.txt").read_text().splitlines()
                 if line.strip() and not line.lstrip().startswith("#")}
        floor, = re.findall(r"^ +floor=(\d+)$", WORKFLOW.read_text(), re.MULTILINE)
        self.assertGreater(int(floor), 0)
        self.assertEqual(int(floor), len(quick))

    def test_gate_covers_selector_and_floor(self):
        patterns = filters_check.parse_filters(Path(".github/workflows/gate.yml").read_text())["verdicts"]
        inputs = {str(WORKFLOW), *re.findall(r"ci/verdicts_quick[.\w]*", WORKFLOW.read_text())}
        inputs.update(str(path) for path in Path("ci").glob("verdicts_quick*"))
        self.assertEqual([], [name for name in inputs if not filters_check.covered(name, patterns)])

    def test_lost_coverage(self):
        for quick, diagnostic in [("specs/demo.spock m0\n", "floor"), ("", "empty"), ("# only\n", "empty")]:
            with self.subTest(quick=quick):
                self.quick.write_text(quick)
                result = self.verdict()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(diagnostic, result.stderr)

    def test_rotation_cannot_replace_a_quick_agreement(self):
        result = self.verdict(unknown="m0")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("quick models without agreement", result.stderr)

    def test_full_cannot_count_a_stateful_verdict_without_a_census_marker(self):
        rows = [json.loads(line) for line in self.census.read_text().splitlines()]
        del rows[0]["assumptions_only"]
        self.census.write_text("".join(json.dumps(row) + "\n" for row in rows))
        result = self.verdict(full=True)
        self.assertNotEqual(result.returncode, 0)
        report = json.loads((self.root / "work-verdicts/verdicts.json").read_text())
        self.assertEqual(report["summary"]["agree"], 17)
        self.assertEqual(report["summary"]["protocol_error"], 1)

    def test_rejected_key_cannot_hide_a_verdict_above_the_agreement_floor(self):
        for verdict in [
            dict(verdict="safe", distinct=0, generated=0, depth=0),
            dict(verdict="no_states", assumptions=True),
            dict(verdict="safe", distinct=1, generated=0, depth=0),
        ]:
            with self.subTest(verdict=verdict):
                response = dict(model="m0", rejected=None, **verdict)
                (self.root / "m0.json").write_text(json.dumps(response))
                result = self.verdict(full=True)
                report = json.loads((self.root / "work-verdicts/verdicts.json").read_text())
                row, = [r for r in report["models"] if r["model"] == "m0"]
                self.assertEqual(report["summary"]["agree"], 17)
                self.assertEqual(row["class"], "protocol_error")
                for mode in ("plain", "vm", "reduce"):
                    self.assertEqual(row[mode]["outcome"]["kind"], "ok")
                self.assertEqual(report["summary"]["protocol_error"], 1)
                self.assertEqual(report["summary"]["lean_unknown"], 0)
                self.assertEqual(result.returncode, 1)

    def test_rejection_without_a_verdict_remains_inconclusive(self):
        (self.root / "m0.json").write_text(json.dumps(dict(model="m0", rejected="unsupported")))
        result = self.verdict(full=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((self.root / "work-verdicts/verdicts.json").read_text())
        self.assertEqual(report["summary"]["lean_unknown"], 1)
        self.assertEqual(report["summary"]["protocol_error"], 0)

    def test_full_accounts_for_unknowns(self):
        result = self.verdict(full=True, unknown="m0")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((self.root / "work-verdicts/verdicts.json").read_text())
        self.assertEqual(report["summary"]["agree"], 17)
        self.assertEqual(report["summary"]["lean_unknown"], 1)

    def test_full_rejects_lost_or_duplicate_identities_above_floor(self):
        export = self.export.read_text()
        census = self.census.read_text()
        (self.root / "spock/specs/other.spock").touch()
        other = json.dumps(dict(entry="specs/other.spock", models=[])) + "\n"
        (self.root / "src/specs_other.json").write_text(other)
        for case, graphs, rows in [
            ("missing export", export, census),
            ("export error", export + json.dumps(dict(entry="specs/other.spock", error="parse")), census),
            ("duplicate export", export + other * 2, census),
            ("unexpected export", export + other + json.dumps(dict(entry="ghost.spock", models=[])), census),
            ("missing census", export + other, census.split("\n", 1)[1]),
            ("duplicate census", export + other, census + census.splitlines()[0]),
        ]:
            with self.subTest(case=case):
                self.export.write_text(graphs)
                self.census.write_text(rows)
                result = self.verdict(full=True)
                self.assertNotEqual(result.returncode, 0, case)
                self.assertIn("coverage", result.stderr)
