"""C10 must still bind the reviewed consensus source to the runnable corpus copy."""
from pathlib import Path
import tempfile
import unittest

import props


ROOT = Path(__file__).resolve().parents[1]


class ConsensusInventoryTest(unittest.TestCase):
    def test_only_the_pinned_migration_is_credited(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packet = Path("docs/review/headline-claims.md")
            spec = Path("spock/specs/consensus.spock")
            ledger = Path("ci/props_expected.txt")
            for path in (Path(props.ITEMS), packet, spec, ledger):
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_bytes((ROOT / path).read_bytes())
            rows = props.expectations(root / ledger, None)

            def inventory():
                props.check_inventory(root / ledger, rows, base=None, write=True)

            inventory()
            for path in (packet, spec):
                with self.subTest(path=path):
                    original = (root / path).read_bytes()
                    altered = original.replace(b"weakly_fair(State::next)", b"strongly_fair(State::next)")
                    self.assertNotEqual(original, altered)
                    (root / path).write_bytes(altered)
                    with self.assertRaisesRegex(ValueError, "C10:"):
                        inventory()
                    (root / path).write_bytes(original)
