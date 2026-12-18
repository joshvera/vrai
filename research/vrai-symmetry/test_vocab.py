"""Public development controls through the same contract as the clean candidate."""
import unittest

from adapter import drive
from fixtures import FIXTURES
from v1 import DRIVER, OUT, ROOT, SEARCH, Mutant, build, digest, save, trial


class ContractTests(unittest.TestCase):
    def control(self, name: str, panel: str, before: str, after: str, field: str) -> None:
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
                data = drive(DRIVER, binary, fixture, panel, "93", folder)
                save(folder / "evidence.json", data)
                report = data["drive"]
                self.assertEqual(report["status"], "unmodelled")
                self.assertEqual((report["step"], report["field"]), (4, field))
                reports.append(report)
            self.assertEqual(*reports)
            print(name, reports[0])
            return field

        self.assertEqual(trial(work, change, compare), ("killed", field))

    def test_m4(self) -> None:
        self.control("M4", "Seen", "if id.index() >= level.watermarks[id.worker()]\n"
                     "                        && seen.lower_mark(id, pos)",
                     "if seen.lower_mark(id, pos)", "prior.initial")

    def test_m5(self) -> None:
        self.control("M5", "BothBad", "self.trace(depth, parent_of(mark))",
                     "self.trace(depth, level.frontier[1])", "witness.row")
