"""Run against a disposable detached checkout, including the system patch tool."""

import json
import unittest
from dataclasses import replace
from pathlib import Path

import panel


class PanelTests(unittest.TestCase):
    tree: Path

    def setUp(self) -> None:
        self.path = self.tree / "eval/mutants/kvs.json"
        original = self.path.read_bytes()
        self.addCleanup(self.path.write_bytes, original)
        self.data = json.loads(original)
        self.viable = [row for row in self.data["mutants"] if row["viable"]]

    def edited_inventory(self) -> dict:
        self.path.write_text(json.dumps(self.data, indent=2) + "\n")
        report = {"errors": []}
        panel.inventory(self.tree, report)
        return report

    def test_duplicate_id(self) -> None:
        identifier = self.viable[0]["id"]
        self.viable[1]["id"] = identifier
        self.assertIn(f"{identifier}: duplicate ID", self.edited_inventory()["errors"])

    def test_changed_diff_with_identical_ids(self) -> None:
        clean = {"errors": []}
        panel.inventory(self.tree, clean)
        self.assertEqual(clean["errors"], [])
        self.viable[0]["change"]["diff"] += "extra text\n"
        edited = self.edited_inventory()
        self.assertEqual(edited["ids_sha256"], clean["ids_sha256"])
        self.assertNotEqual(edited["mutants"], clean["mutants"])
        self.assertEqual(edited["errors"], ["kvs: pinned input hash mismatch"])

    def test_rejection_noop_and_duplicate_keep_all_results(self) -> None:
        def mutation(identifier: str, old: str, new: str) -> panel.Mutation:
            diff = f"--- sample.rs\n+++ description\n@@ -1 +1 @@\n-{old}\n+{new}\n"
            return panel.Mutation(identifier, "sample.rs", b"original\n", diff.encode())

        valid = mutation("valid", "original", "changed")
        report = {"errors": []}
        panel.patches(
            self.tree,
            [
                mutation("reject", "missing", "changed"),
                mutation("noop", "original", "original"),
                valid,
                replace(valid, identifier="copy"),
            ],
            report,
        )
        self.assertEqual(
            report["errors"],
            [
                "reject: patch rejected",
                "noop: unchanged output",
                "copy: duplicate output of valid",
            ],
        )
        rejected, noop, changed, duplicate = report["results"]
        self.assertNotEqual(rejected["status"], 0)
        self.assertTrue(rejected["stdout"] or rejected["stderr"])
        self.assertEqual(noop["status"], 0)
        self.assertEqual(noop["before_sha256"], noop["after_sha256"])
        self.assertEqual(changed["after_sha256"], panel.sha(b"changed\n"))
        self.assertEqual(duplicate["after_sha256"], changed["after_sha256"])


if __name__ == "__main__":
    args = panel.arguments(test=True)
    with panel.checkout(args.repo) as tree:
        PanelTests.tree = tree
        unittest.main(argv=["test_panel"], verbosity=2)
