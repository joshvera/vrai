"""Run with the two Rust exporters from spock-bins, outside binary-free discovery."""
from pathlib import Path
import shutil
import tempfile
import unittest

from props import expectations
from temporal_inventory import check_snapshot, export, inventory

TOOLS = Path("spock/target/release/examples").resolve()
LEASE = "examples/lease_deadline.spock"
RING = "examples/effects/token_ring.spock"
DDMIN = "specs/ddmin.spock"


class TemporalInventory(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        files = (LEASE, RING, "examples/effects/ring_spec.spock", DDMIN)
        for path in files:
            dst = self.root / path
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path("spock") / path, dst)
        self.ledger = {k: v for k, v in expectations("ci/props_expected.txt", None).items()
                       if k[0].split()[0] in files}

    def render(self):
        return inventory(export(self.root, TOOLS), self.ledger)

    def test_new_request_without_a_ledger_edit(self):
        path = self.root / LEASE
        self.render()
        path.write_text(path.read_text().replace(
            "[State::respond_in_time]", "[State::respond_in_time, State::respond_in_one]"))
        with self.assertRaisesRegex(ValueError, "two_changes.*temporal State::respond_in_one"):
            self.render()

    def test_inline_request_keeps_inherited_source_offset(self):
        path = self.root / DDMIN
        original = self.render()
        self.assertEqual(original.count(" | temporal property 1@"), 4)
        path.write_text("// move the span\n" + path.read_text())
        with self.assertRaisesRegex(ValueError, "temporal property 1@"):
            self.render()

    def test_same_name_changed_inherited_binding(self):
        path = self.root / DDMIN
        path.write_text(path.read_text().replace("const BUDGET = 32;", "const BUDGET = 31;"))
        with self.assertRaisesRegex(ValueError, "ddmin_dual_minimal: stale model bindings"):
            self.render()

    def test_effect_handler_survives_ledger_erasure(self):
        path = self.root / RING
        before = self.render()
        self.assertIn(" pins=Net=Lossy |", before)
        path.write_text(path.read_text().replace("..lossy;", "..fifo;"))
        with self.assertRaisesRegex(ValueError, "missing .*pins=Net=Fifo"):
            check_snapshot(before, self.render())

    def test_same_name_changed_bound_changes_snapshot(self):
        path = self.root / LEASE
        before = self.render()
        path.write_text(path.read_text().replace("within(2)", "within(3)"))
        with self.assertRaisesRegex(ValueError, "respond_in_time"):
            check_snapshot(before, self.render())

    def test_snapshot_requires_exactly_one_copy_of_generated_fairness(self):
        current = self.render()
        line, = [row for row in current.splitlines(keepends=True) if ": fairness |" in row]
        with self.assertRaisesRegex(ValueError, "missing .*: fairness"):
            check_snapshot(current.replace(line, ""), current)
        with self.assertRaisesRegex(ValueError, "stale"):
            check_snapshot(current + line, current)

    def test_orphaned_request_is_not_ignored(self):
        self.ledger[LEASE + " removed", "temporal State::respond_in_time"] = (
            "slow", "unchecked:slow", "unchecked:slow")
        with self.assertRaisesRegex(ValueError, "unexpected .* removed"):
            self.render()

    def test_unlowered_model_cannot_hide_a_request(self):
        path = self.root / DDMIN
        path.write_text(path.read_text().replace("model ddmin_unbounded {",
                        "model ddmin_unbounded { properties = [always(State::inv_bounds)];"))
        with self.assertRaisesRegex(ValueError, "ddmin_unbounded"):
            self.render()

    def test_retargeted_alias_changes_refinement_identity(self):
        before = self.render()
        path = self.root / RING
        shutil.copyfile(path.with_name("ring_spec.spock"), path.with_name("ring_alt.spock"))
        path.write_text(path.read_text().replace("use ring_spec {", "use ring_alt as ring_spec {"))
        with self.assertRaisesRegex(ValueError, "ring_alt[.]spock::refines ring_spec::main"):
            self.render()
        self.ledger = {(model, claim.replace("ring_spec.spock::", "ring_alt.spock::")): row
                       for (model, claim), row in self.ledger.items()}
        self.assertEqual(self.render(), before.replace("ring_spec.spock::", "ring_alt.spock::"))

    def test_synthesized_children_are_exact(self):
        rows = list(export(self.root, TOOLS))
        result = inventory(rows, self.ledger)
        self.assertIn("via State::as_spec: initial states |", result)
        self.assertIn("via State::as_spec: fairness |", result)
        model = next(ir for key, _, ir, _ in rows if key == RING + " live")
        properties = model["properties"]
        self.assertEqual(len(properties), 2)
        for change in [properties[:-1], properties + [properties[0]],
                       properties + [dict(properties[0], name=properties[0]["name"] + " extra")]]:
            with self.subTest(change=[p["name"] for p in change]), self.assertRaises(ValueError):
                model["properties"] = change
                inventory(rows, self.ledger)

    def test_slow_claim_is_required_even_without_search(self):
        name = LEASE + " two_changes"
        self.ledger[name, "model"] = ("slow fair=0/0/0", "unchecked:slow", "unchecked:slow")
        key = name, "temporal State::respond_in_time"
        self.ledger[key] = ("slow", "unchecked:slow", "unchecked:slow")
        self.assertIn(" | slow | unchecked:slow | unchecked:slow", self.render())
        del self.ledger[key]
        with self.assertRaisesRegex(ValueError, "temporal State::respond_in_time"):
            self.render()


if __name__ == "__main__":
    unittest.main()
