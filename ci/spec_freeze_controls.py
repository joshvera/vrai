"""Exercise the real Lake build and Lean extractor on a disposable import graph."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import spec_freeze as freeze


SPEC = freeze.request("Fixture", "Fixture.Goal", ["Proof.target", "Proof.other"])
RAW = "def lower (n : Nat) : Nat := n + 1\n"
MODEL = "import Fixture.Raw\ndef predBound (n : Nat) := lower n > 0\n"
GOAL = """import Fixture.Model
theorem Proof.target (n : Nat) (_h : n = 0) : predBound n := Nat.zero_lt_succ _
theorem Proof.other : True := trivial
"""
PROOF = GOAL.replace("Nat.zero_lt_succ _", "by exact Nat.succ_pos _")
CHANGES = {
    "weaken hypothesis": ("Goal", GOAL.replace("n = 0", "True")),
    "second target": ("Goal", GOAL.replace("True := trivial", "0 = 0 := rfl")),
    "transitive definition": ("Raw", RAW.replace("+ 1", "+ 2")),
    "unused axiom": ("Raw", RAW + "axiom unused : True\n"),
    "import edge": ("Goal", "import Fixture.Raw\n" + GOAL),
}


def fixture(root: Path) -> Path:
    formal = root / "formal"
    package = formal / "Fixture"
    sources = package / "Fixture"
    sources.mkdir(parents=True)
    shutil.copy(freeze.FORMAL / "SpecFreeze.lean", formal)
    shutil.copy(freeze.FORMAL / "Pipeline/lean-toolchain", package)
    (package / "lakefile.toml").write_text('name = "Fixture"\n[[lean_lib]]\nname = "Fixture"\n')
    for module, text in [("Raw", RAW), ("Model", MODEL), ("Goal", GOAL)]:
        (sources / f"{module}.lean").write_text(text)
    return formal


class FreezeControls(unittest.TestCase):
    def test_repair(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            formal = fixture(root)
            sources = formal / "Fixture/Fixture"
            goal = sources / "Goal.lean"
            pin = formal / freeze.MANIFEST
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            empty = subprocess.check_output(["git", "write-tree"], cwd=root, text=True).strip()
            freeze.check(formal, empty)
            freeze.record(formal, SPEC)
            subprocess.run(["git", "add", "-f", pin], cwd=root, check=True)
            base = subprocess.check_output(["git", "write-tree"], cwd=root, text=True).strip()
            with self.assertRaisesRegex(ValueError, "overwrite"):
                freeze.record(formal, SPEC)
            goal.write_text(PROOF)
            freeze.check(formal, empty)
            freeze.check(formal, base)
            for case, (module, changed) in CHANGES.items():
                with self.subTest(case=case):
                    path = sources / f"{module}.lean"
                    original = path.read_text()
                    path.write_text(changed)
                    try:
                        with self.assertRaisesRegex(ValueError, "spec changed"):
                            freeze.check(formal)
                        print(f"Rejected {case}", flush=True)
                    finally:
                        path.write_text(original)
            model = sources / "Model.lean"
            model.write_text(MODEL + "axiom hidden (n : Nat) : predBound n\n"
                             "theorem helper (n : Nat) : predBound n := hidden n\n")
            goal.write_text(GOAL.replace("Nat.zero_lt_succ _", "helper n"))
            with self.assertRaisesRegex(ValueError, "unapproved axiom: hidden"):
                freeze.check(formal)
            model.write_text(MODEL)
            goal.write_text(GOAL.replace("Nat.zero_lt_succ _", "sorry"))
            with self.assertRaisesRegex(ValueError, "sorryAx"):
                freeze.check(formal)
            pin.write_bytes(pin.read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "replaced"):
                freeze.check(formal, base)
            pin.unlink()
            with self.assertRaisesRegex(ValueError, "removed"):
                freeze.check(formal, base)
            freeze.record(formal, SPEC)  # Unfinished statements can be pinned before repair.
            goal.write_text(PROOF)
            freeze.check(formal)


if __name__ == "__main__":
    unittest.main(verbosity=2)
