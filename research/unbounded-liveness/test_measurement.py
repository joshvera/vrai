"""Regression tests for L0, using the source models and the frozen learner records."""
import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

import corpus
import lists
import pins

ROOT = Path(__file__).resolve().parents[2]


class PinTests(unittest.TestCase):
    def test_later_pins_require_explicit_selection(self):
        cmd = [sys.executable, "-B", lists.HERE / "pins.py"]
        self.assertEqual(subprocess.check_output(cmd, text=True).strip(), pins.SPOCK_COMMIT)
        post = subprocess.check_output([*cmd, "--pins", "post_nv0"], text=True).strip()
        self.assertEqual(post, pins.POST_NV0)
        fixed = subprocess.check_output([*cmd, "--pins", "post_nv0_fix"], text=True).strip()
        self.assertEqual(fixed, pins.POST_NV0_FIX)
        self.assertEqual(len({pins.SPOCK_COMMIT, post, fixed}), 3)

    def test_regeneration_rejects_another_builds_directory_before_running(self):
        dirs = {"pre_nv0": lists.HERE / "post_nv0/..",
                "post_nv0": lists.HERE / "post_nv0",
                "post_nv0_fix": lists.HERE / "post_nv0_fix"}
        for selection in dirs:
            for owner, output in dirs.items():
                if selection == owner:
                    continue
                with self.subTest(selection=selection, owner=owner):
                    result = subprocess.run(
                        [sys.executable, "-B", lists.HERE / "regenerate.py", lists.HERE / "no-build",
                         output, "--pins", selection],
                        text=True, capture_output=True, timeout=10,
                    )
                    self.assertEqual(result.returncode, 2)
                    self.assertIn("would overwrite", result.stderr)


class LiftTests(unittest.TestCase):
    def test_integer_with_digit_separators_is_a_variant(self):
        text = (ROOT / "spock/specs/sums_even.spock").read_text()
        self.assertEqual(corpus.own_bindings(text, "mc"), [("MAX_NAT", 1_000_000)])
        lifted = corpus.lifted_text(text, "mc", "MAX_NAT", 1_000_000, 2**62)
        self.assertNotIn("const MAX_NAT =", lifted)

    def test_lift_preserves_other_settings_on_the_same_line(self):
        text = (ROOT / "spock/specs/history_idioms.spock").read_text()
        lifted = corpus.lifted_text(text, "clean", "MAXREV", 2, 2**62)
        block = corpus.model_blocks(lifted)["clean"]
        self.assertIn("const GHOST = true;", block)
        self.assertNotIn("const MAXREV =", block)


class ListTests(unittest.TestCase):
    def test_baseline_instance_count_survives_without_samples(self):
        path = Path(__file__).parent / "sf_baseline/res/U_hand.jsonl"
        record = json.loads(path.read_text().splitlines()[0])
        key = (record["file"], record["model"])
        result = lists.learner(record, {key: record})
        self.assertEqual(result["instances"], record["instances"])
        self.assertEqual(result["learner_source"], "historical")

    def test_no_learner_measurement_for_process_count_probes(self):
        result = lists.learner({"file": "counters_n.spock", "model": "live"}, {})
        self.assertEqual(result.get("learner_source"), "unavailable")
        self.assertEqual(result["inferred.outcome"], "-")
        self.assertIn("sf_baseline/res", result["learner_note"])


class GeneratedTables(unittest.TestCase):
    """Check the actual checked-in projections against their independent inputs."""

    directory = lists.HERE

    def test_corpus_and_lifts_cover_the_spec_declarations(self):
        declared = []
        bindings = []
        for path in (ROOT / "spock/specs").glob("*.spock"):
            source = re.sub(r"//[^\n]*", "", path.read_text())
            declared.extend((path.name, m) for m in re.findall(r"^model\s+(\w+)", source, re.M))
            for const in re.findall(r"^const\s+(\w+)\s*:\s*(?:Int|Nat)\s*;", source, re.M):
                # Forwarding in a use block (const N = N) is not a model binding.
                for _ in re.finditer(rf"\bconst\s+{const}\s*=\s*-?\d", source):
                    bindings.append((path.name, const))
        models = lists.read_tsv(self.directory / "corpus.tsv")
        variants = lists.read_tsv(self.directory / "U.tsv")
        self.assertCountEqual(declared, [(r["file"], r["model"]) for r in models])
        self.assertCountEqual(bindings, [(r["file"], r["const"]) for r in variants])
        for group, name in lists.U_LISTS.items():
            members = lists.read_tsv(self.directory / f"{name}.tsv")
            self.assertCountEqual([r["file"] for r in members],
                                  [v["variant"] for v in variants if v["list"] == group])

    def test_solver_exit_is_not_an_encoding_refusal(self):
        for name in ("corpus", "U"):
            for row in lists.read_tsv(self.directory / f"{name}.tsv"):
                if row["prove_detail"].startswith("z3 exited"):
                    self.assertEqual(row["encodable"], "unknown", row["file"])
                    if name == "U":
                        self.assertEqual(row["list"], "unavailable", row["variant"])

    def test_only_frozen_learner_values_appear_in_all_tables(self):
        history = lists.spike_rows(lists.HERE / "sf_baseline")
        matched = set()
        for name in ("corpus", "U", "R", "E", "H", "DI", "PC", "V", *lists.U_LISTS.values()):
            for row in lists.read_tsv(self.directory / f"{name}.tsv"):
                k = (row.get("variant", row["file"]), row["model"])
                self.assertEqual(row["source"], "current", k)
                record = history.get(k, {})
                if record:
                    matched.add(k)
                self.assertEqual(row["learner_source"], "historical" if record else "unavailable", k)
                for field, original in [("inferred.outcome", "outcome"), ("tier", "tier"),
                                        ("instances", "instances"), ("facts", "facts"), ("terms", "int_terms")]:
                    self.assertEqual(row[field], str(record.get(original, "-")), (name, k, field))
        self.assertEqual(matched, set(history))


class PostNV0Tables(GeneratedTables):
    directory = lists.HERE / "post_nv0"


class PostNV0FixTables(GeneratedTables):
    directory = lists.HERE / "post_nv0_fix"


if __name__ == "__main__":
    unittest.main()
