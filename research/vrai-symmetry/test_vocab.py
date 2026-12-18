"""Public development controls through the same contract as the clean candidate."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

from adapter import drive
from fixtures import FIXTURES, FOUR
from v1 import DRIVER, OUT, ROOT, SEARCH, Mutant, build, digest, save, trial
from v2 import deterministic, seeds
from verify import verify


class ContractTests(unittest.TestCase):
    def control(self, name: str, panel: str, before: str, after: str, field: str, raw_field: str) -> None:
        work = ROOT / "spock"
        source = (work / SEARCH).read_text()
        self.assertEqual(source.count(before), 1)
        offset = source.index(before)
        change = Mutant("keep." + name, "keep", SEARCH, source[:offset].count("\n") + 1,
                        offset, before, after, digest(work / SEARCH))
        fixture = OUT / f"{panel}.spock"
        fixture.write_text(FIXTURES[panel])

        def compare() -> str:
            binary = build(work, name)
            self.assertNotEqual(digest(binary), digest(OUT / "clean"))
            reports = []
            for suffix in ("", "-replay"):
                folder = OUT / (name + "-93" + suffix)
                folder.mkdir()
                subprocess.run([sys.executable, "-B", __file__, binary, panel, folder],
                               check=True, timeout=60)
                data = json.loads((folder / "evidence.json").read_text())
                report = data["drive"]
                self.assertEqual(report["status"], "unmodelled")
                self.assertEqual((report["step"], report["field"]), (4, field))
                self.assertEqual(data["drain"], ["inspect"])
                self.assertEqual(data["hand"]["status"], "rejected")
                self.assertEqual(data["hand"]["field"], raw_field)
                self.assertEqual(data["projected_differences"], [])
                reports.append((report, data["hand"]))
            self.assertEqual(*reports)
            print("VOCAB", name, field, raw_field, "step 4 reproduced")
            return field

        self.assertEqual(trial(work, change, compare), ("killed", field))

    def test_m4(self) -> None:
        self.control("M4", "Seen", "if id.index() >= level.watermarks[id.worker()]\n"
                     "                        && seen.lower_mark(id, pos)",
                     "if seen.lower_mark(id, pos)", "prior.initial", "prior after keep")

    def test_m5(self) -> None:
        self.control("M5", "BothBad", "self.trace(depth, parent_of(mark))",
                     "self.trace(depth, level.frontier[1])", "witness.row", "actual problem")


class CleanTests(unittest.TestCase):
    def test_clean(self) -> None:
        for panel, source in {**FIXTURES, **FOUR}.items():
            (OUT / f"{panel}.spock").write_text(source)
        inventory, counts = deterministic()
        results = seeds(inventory, range(10000, 10256))
        self.assertEqual((len(inventory), len(results)), (84, 256))
        save(OUT / "clean-vocab.json", {"counts": counts, "seeds": list(results)})
        print("VOCAB clean", counts, len(results), "seeds")


if __name__ == "__main__":
    binary, panel, folder = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    fixture = OUT / f"{panel}.spock"
    bundle = drive(DRIVER, binary, fixture, panel, "93", folder)
    save(folder / "evidence.json", bundle)
    verify(bundle, panel, DRIVER, fixture)
    save(folder / "evidence.json", bundle)
