"""Gate runs this file via unittest discovery in the changes job."""

import unittest

from docs.research.check_approximation import HEADER, STAGES, check, check_repo

TABLE = """| Surface construct or property | #248 | #249 | #273 | Corpus |
| --- | --- | --- | --- | ---: |
"""
ROW = "| `any` | [proved][353] | [open][249] | [open][273] | 1 |"
SCOPE = TABLE + ROW
ROWS = [
    f"`any`\t{stage}\tunknown\tNo order proof\t\tspock/crates/spock_engine/src/compile.rs:1200"
    for stage in STAGES
]


class ApproximationLedger(unittest.TestCase):
    def test_repository_ledger(self):
        check_repo()

    def test_only_construct_table_counts(self):
        ledger = "\n".join([HEADER, *ROWS])
        counts = check(SCOPE + "\n\n| Stage | Meaning |", ledger)
        self.assertEqual(sum(counts[stage, "unknown"] for stage in STAGES), 3)
        for bad in ["", TABLE, SCOPE + "\n" + ROW, SCOPE + "\n| incomplete |"]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check(bad, ledger)

    def test_missing_construct_or_stage(self):
        for rows in [[], ROWS[:-1]]:
            with self.subTest(rows=rows), self.assertRaisesRegex(ValueError, "missing construct"):
                check(SCOPE, "\n".join([HEADER, *rows]))

    def test_invalid_evidence(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            check(SCOPE, "\n".join([HEADER, *ROWS, ROWS[0]]))
        for bad in [ROWS[0].replace("`any`", "stale"),
                    ROWS[0].replace("unknown", ""), ROWS[0].replace("unknown", "likely"),
                    ROWS[0].replace("No order proof", ""), ROWS[0].replace(":1200", ":999999")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check(SCOPE, "\n".join([HEADER, *ROWS[1:], bad]))

    def test_divergence_needs_explanation_across_claim_columns(self):
        ir = ROWS[2].replace("unknown", "divergent")
        ledger = "\n".join([HEADER, *ROWS[:2], ir])
        for index in (1, 2, 3):
            cells = ROW.replace("[proved]", "[open]").split("|")
            cells[index + 1] = " [proved][353] "
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "divergence note"):
                check(TABLE + "|".join(cells), ledger)
        check(SCOPE.replace("[proved]", "[open]"), ledger)
        check(SCOPE, ledger.replace("\t\t", "\tProof stops before IR\t"))
