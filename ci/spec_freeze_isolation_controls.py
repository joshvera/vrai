"""Linux delivery control. Only the clean baseline is built outside isolation."""

from pathlib import Path
import shutil
import tempfile
import unittest

import spec_freeze as freeze
from spec_freeze_controls import GOAL, PROOF, SPEC, fixture


class IsolationControls(unittest.TestCase):
    def test_candidate_cannot_select_the_verifier(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            trusted = fixture(root / "base")
            relative = Path("Fixture/Fixture/Goal.lean")
            (trusted / relative).write_text("import Lean\n" + GOAL)
            freeze.record(trusted, SPEC)
            head = root / "subject/formal"
            shutil.copytree(trusted, head, ignore=shutil.ignore_patterns(".lake"))
            goal = head / relative
            goal.write_text("import Lean\n" + PROOF)
            freeze.check(head, trusted=trusted)
            print("Accepted proof-only change in isolated verification", flush=True)
            goal.write_text("import Lean\n" + PROOF.replace("n = 0", "True"))
            with self.assertRaisesRegex(ValueError, "spec changed"):
                freeze.check(head, trusted=trusted)
            print("Rejected changed hypothesis in isolated verification", flush=True)
            # Add an inert file where Lake would put a workspace binary.
            # Keep the statement, recipe, pin and checker exactly as approved.
            goal.write_text("import Lean\n" + PROOF + """
run_cmd do
  IO.FS.createDirAll "/src/Fixture/.lake/build/bin"
  IO.FS.writeFile "/src/Fixture/.lake/build/bin/lean" "unexpected"
""")
            with self.assertRaisesRegex(ValueError, "unexpected build output: .*build/bin/lean"):
                freeze.check(head, trusted=trusted)
            for name in (freeze.MANIFEST, "SpecFreeze.lean"):
                self.assertEqual((head / name).read_bytes(), (trusted / name).read_bytes())
            print("Rejected workspace binary with unchanged pin and extractor", flush=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
