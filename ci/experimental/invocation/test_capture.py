"""Synthetic records at the observer boundary only. Never start a checker."""

import json
import unittest

from capture import ARGS, ENTRY, LEAF, PIN, encode, fixture, meta, observe


class CaptureTest(unittest.TestCase):
    def setUp(self) -> None:
        request, self.files = fixture()
        self.graph = dict(imports=[[LEAF, self.files[LEAF].decode()]], edges=request["edges"])
        self.settings = dict(
            entry=ENTRY,
            root="specs",
            model="one_proc",
            source=self.files[ENTRY].decode(),
            cache=False,
            gpu=False,
            workers=1,
            progress=False,
            coi=False,
            por=False,
            max_distinct=None,
            expected_distinct=None,
            backend="Vm",
            total_actions=[],
        )
        rhs = {"kind": {"Call": [1, [{}, {}]]}}
        self.ir = dict(
            files=[ENTRY, LEAF],
            model=dict(name="one_proc", invariants=[0], deadlock=False),
            fns=[
                dict(
                    name=request["property"],
                    span=dict(file=0),
                    body=dict(kind=dict(Binary=["Implies", {}, rhs])),
                ),
                dict(
                    name="rules::right_count",
                    span=dict(file=1),
                    body=dict(kind=dict(Binary=["Eq", {}, {}])),
                ),
            ],
        )
        counts = dict(distinct=3, generated=3, depth=3, unchecked=[])
        self.report = dict(
            outcome="Ok", search=dict(seen="plain", distinct_by_depth=[1, 2, 3]), **counts
        )
        self.result = dict(checked=True, report=self.report)
        self.stdout = encode(
            dict(
                spec=ENTRY,
                model="one_proc",
                version=1,
                outcome=dict(kind="ok"),
                passed=True,
                expectation_matched=True,
                trace=[],
                seen_set="plain",
                distinct_by_depth=[1, 2, 3],
                **counts,
            )
        )

    def records(self) -> bytes:
        return b"".join(
            b"#273 " + k.encode() + b" " + encode(v) + b"\n"
            for k, v in dict(
                graph=self.graph, input=self.settings, ir=self.ir, result=self.result
            ).items()
        )

    def test_reviewed_deltas_share_one_report_and_ir(self) -> None:
        self.assertEqual(ARGS[1], ENTRY)
        data = observe(self.records(), self.stdout, self.files)
        rows = json.loads(data["comparisons.json"])
        baseline = json.loads(data["baseline.request.json"])
        self.assertEqual(meta(data["baseline.request.json"])["sha256"], PIN)
        for name, delta in (("baseline", []), ("changed-body", ["files"]), ("missing-edge", ["edges"])):
            row = rows[name]
            raw = data[name + ".request.json"]
            request = json.loads(raw)
            self.assertEqual([k for k in baseline if baseline[k] != request[k]], delta)
            self.assertEqual(row["request"], meta(raw))
            self.assertEqual(row["matches_pin"], not delta)
            self.assertEqual(row["report"], meta(self.stdout))
            self.assertEqual(row["ir"], meta(encode(self.ir)))
        self.assertEqual(json.loads(data["missing-edge.request.json"])["edges"], [])
        self.assertEqual(
            json.loads(data["changed-body.request.json"])["files"][LEAF],
            meta(data["changed-body.spock"]),
        )

    def test_changed_import_observed_with_same_report(self) -> None:
        self.graph["imports"][0][1] = self.graph["imports"][0][1].replace("==", "!=")
        with self.assertRaisesRegex(ValueError, "parsed bytes"):
            observe(self.records(), self.stdout, self.files)

    def test_missing_resolution_with_same_bytes(self) -> None:
        self.graph["edges"] = []
        with self.assertRaisesRegex(ValueError, "baseline"):
            observe(self.records(), self.stdout, self.files)

    def test_wrong_invariant_body(self) -> None:
        self.ir["fns"][1]["body"]["kind"]["Binary"][0] = "Ne"
        with self.assertRaisesRegex(ValueError, "invariant call"):
            observe(self.records(), self.stdout, self.files)

    def test_incomplete_or_cached_search(self) -> None:
        self.result["checked"] = False
        with self.assertRaisesRegex(ValueError, "uncached"):
            observe(self.records(), self.stdout, self.files)
        self.result["checked"] = True
        self.report["unchecked"] = ["pending"]
        with self.assertRaisesRegex(ValueError, "complete"):
            observe(self.records(), self.stdout, self.files)

    def test_multiple_checks(self) -> None:
        with self.assertRaisesRegex(ValueError, "one check"):
            observe(self.records() * 2, self.stdout, self.files)
