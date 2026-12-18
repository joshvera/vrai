"""Replay public clean sessions with one changed observation through the real driver."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

from adapter import drive
from projection import Projection, Unmodelled
from v1 import DRIVER, OUT, save
from verify import delivery_order, projected_differences, verify


# Source, step, raw path, substitute value, expected field
CASES = [
    ("Seen", 1, "parents.1.state.0", 4, "parents[1].state.kind"),
    ("Seen", 1, "parents.1.state.1", 4, "parents[1].state.tag"),
    ("Seen", 1, "initial.1.2", 1, "initial[1].held"),
    ("Seen", 1, "initial.1.1", [2, 0], "prior.initial"),
    ("BothBad", 2, "worker", 9, "worker"),
    ("BothBad", 2, "worker", True, "worker"),
    ("BothBad", 2, "pos.0", 4, "delivery.pos.outer"),
    ("BothBad", 2, "pos.1", {}, "delivery.pos.inner"),
    ("BothBad", 2, "state.0", 4, "delivery.state.kind"),
    ("BothBad", 2, "state.1", 4, "delivery.state.tag"),
    ("BothBad", 2, "checks", [], "provisional.checks"),
    ("BothBad", 2, "checks.0.1", [2, 0], "provisional.state"),
    ("BothBad", 2, "checks.0.2", "no", "checks[0].held"),
    ("BothBad", 2, "inserted.0.pos", None, "inserted[0].pos"),
    ("BothBad", 4, "barrier.rows.0.state", [], "rows[0].state"),
    ("BothBad", 4, "barrier.violations.0.0", [0, 900], "violations.row"),
    ("BothBad", 4, "problem.trace", [], "witness.trace"),
    ("BothBad", 4, "problem.trace.0.state", [1, 1], "witness.parent"),
    ("BothBad", 4, "problem.trace.1.state", [2, 1], "witness.row"),
    ("BothBad", 4, "barrier.parents.1.state", [0, 0], "prior.orphan"),
    ("Seen", 4, "barrier.parents.1.state", [0, 0], "prior.orphan"),
    ("BothBad", 4, "barrier.rows.0.id", None, "rows[0].id"),
    ("BothBad", 4, "barrier.violations", [False], "violations[0]"),
    ("BothBad", 4, "problem.trace.0.state", [9, 0], "witness.parent.state.kind"),
    ("BothBad", 4, "problem.trace.1.state", [2, 9], "witness.child.state.tag"),
    ("BothBad", 4, "barrier.parents.0.state.0", 40, "parents[0].state.kind"),
    ("Descent", 2, "worker", -1, "worker"),
    ("Descent", 6, "barrier.rows.0.state.1", 3, "rows[0].state.tag"),
    ("Roots", 6, "problem.trace", [], "witness.trace"),
    ("BothBad", 5, "rows.0.pos.1", False, "rows[0].pos.inner"),
]


def substitute(target: dict, key: str, replacement: object) -> None:
    *prefix, leaf = [int(k) if k.isdecimal() else k for k in key.split(".")]
    for part in prefix:
        target = target[part]
    target[leaf] = replacement


def replay(path: Path, panel: str) -> None:
    # The only stand-in is the engine pipe. Require every delivered command
    # including drain through inspection, or the adapter must fail this run.
    engine = path / "serve"
    engine.write_text("""#!/usr/bin/env python3
import json
from pathlib import Path
raw = json.loads(Path(__file__).with_name("raw.json").read_text())
slots = {"3": "Three", "5": "Five", "7": "Seven", "9": "Nine"}
order = Path(__file__).with_name("order").read_text()
for command, data in zip(["begin", *map(slots.get, order), "finish", "inspect"], raw, strict=True):
    assert input() == command
    print("KEEP", json.dumps(data), flush=True)
print("test result: ok. 1 passed;")
""")
    engine.chmod(0o700)
    order = (path / "order").read_text()
    fixture = OUT / f"{panel}.spock"
    requested = (path / "requested").read_text()
    data = drive(DRIVER, engine, fixture, panel, requested, path)
    verify(data, panel, DRIVER, fixture)
    save(path / "evidence.json", data)


class EvidenceTests(unittest.TestCase):
    def test_two_parents_cannot_orphan_a_check(self) -> None:
        raw = json.loads((OUT / "Seen-39/evidence.json").read_text())["engine"]
        finish = raw[3]
        finish["barrier"]["parents"][1]["state"] = [0, 0]
        with self.assertRaises(Unmodelled) as failure:
            Projection(4, False).publication(finish["barrier"], raw[0]["initial"], finish["problem"])
        error = failure.exception
        self.assertEqual((error.step, error.field, error.raw),
                         (4, "prior.orphan", ["State::valid", [2, 1], True]))

    def test_missing_check_cannot_be_reused(self) -> None:
        start = json.loads((OUT / "Seen-39/evidence.json").read_text())["engine"][0]
        start["parents"][1]["state"] = [0, 0]
        with self.assertRaises(Unmodelled) as failure:
            Projection(1, False).prior(start, start["initial"][:1])
        self.assertEqual(failure.exception.field, "prior.reused")

    def test_step_one_rejects_contradictory_session(self) -> None:
        panel = "BothGood"
        source = OUT / "BothGood-39/evidence.json"
        for length, drain, failure in [
            (6, [], "request prefix"),
            (2, ["Nine", "Three", "junk"], "canonical drain"),
            (2, ["Nine", "Three", "finish", "inspect"], "canonical drain"),
            (2, ["Three", "Nine", "inspect"], "canonical drain"),
        ]:
            with self.subTest(requests=length, drain=drain):
                bundle = json.loads(source.read_text())
                bundle["requests"] = bundle["requests"][:length]
                bundle["drain"] = drain
                bundle["events"] = bundle["events"][:1]
                bundle["drive"] = {"status": "unmodelled", "step": 1, "field": "parents",
                                   "raw": None, "reason": "expected array",
                                   "trace": json.dumps(bundle["events"][0])}
                with self.assertRaisesRegex(ValueError, failure):
                    verify(bundle, panel, DRIVER, OUT / f"{panel}.spock")

    def test_requests_must_match_the_trace(self) -> None:
        for path, value, reason in [
            ("requests.1.args", ["Seen"], "request prefix"),
            ("requests.2.action", "State::finish_level", "request prefix"),
            ("requests.4.action", "State::inspect", "request prefix"),
            ("events.2.args", ["Nine"], "event differs from request"),
            ("drain", ["inspect"], "canonical drain"),
        ]:
            with self.subTest(path=path):
                data = json.loads((OUT / "BothGood-39/evidence.json").read_text())
                substitute(data, path, value)
                with self.assertRaisesRegex(ValueError, reason):
                    verify(data, "BothGood", DRIVER, OUT / "BothGood.spock")


class ProjectionTests(unittest.TestCase):
    def test_projected_fields(self) -> None:
        # Change otherwise well-typed values after projection. The oracle must
        # reject the first changed state even for fields built by the adapter.
        changes = [
            (1, "phase", "Ready"), (1, "panel", "Drop"), (1, "pending", []),
            (2, "batch.arrivals.0.worker", "Left"),
            (2, "batch.arrivals.0.item.parent", "P"),
            (2, "batch.arrivals.0.item.key", "L"),
            (2, "batch.arrivals.0.item.rep", "A"),
            (2, "batch.arrivals.0.item.pos.outer", 0),
            (2, "batch.arrivals.0.item.pos.inner", 1),
            (2, "provisional.0.violated", False),
            (4, "batch.result.frontier", []), (4, "batch.result.witness", []),
            (5, "observed.witness", []), (5, "observed.frontier.0.violated", False),
            (1, "batch.result.prior", []),
        ]
        for step, field, value in changes:
            with self.subTest(step=step, field=field):
                panel = "Seen" if field.endswith(".prior") else "BothBad"
                source = OUT / f"{panel}-93" / "evidence.json"
                bundle = json.loads(source.read_text())
                events = bundle["events"][:step + 1]
                substitute(events[step]["state"], field, value)
                text = "".join(json.dumps(e["state"]) + "\n" for e in events)
                reports = []
                for _ in range(2):
                    run = subprocess.run([DRIVER, "keep_protocol.spock", panel, "93"], input=text,
                                         text=True, capture_output=True, check=True, timeout=30)
                    report = json.loads(run.stdout.splitlines()[-1])["drive"]
                    self.assertEqual((report["status"], report["step"]), ("rejected", step))
                    diff = projected_differences(panel, "93", events, report)
                    self.assertEqual(len(diff), 1)
                    path = "".join(f"[{k}]" if k.isdecimal() else "." + k for k in field.split("."))
                    self.assertTrue(diff[0].startswith(f"step[{step}]{path}:"), diff)
                    reports.append((report, diff))
                self.assertEqual(*reports)
                print("projected", diff[0])
        print("VOCAB projected", len(changes))

    def test_mutations(self) -> None:
        for number, (panel, step, key, replacement, field) in enumerate(CASES):
            with self.subTest(panel=panel, step=step, path=key):
                order = {"Seen": "39", "Descent": "9357", "Roots": "9357"}.get(panel, "93")
                source = OUT / f"{panel}-{order}" / "evidence.json"
                raw = json.loads(source.read_text())["engine"]
                substitute(raw[step - 1], key, replacement)
                reports = []
                for attempt in range(2):
                    path = OUT / f"projection-{number}-{attempt}"
                    path.mkdir()
                    (path / "order").write_text(order)
                    # At begin the entire batch drains in canonical order,
                    # independently of the order originally offered.
                    (path / "requested").write_text(order[::-1] if step == 1 else order)
                    save(path / "raw.json", raw)
                    subprocess.run([sys.executable, "-B", __file__, path, panel],
                                   check=True, timeout=30)
                    data = json.loads((path / "evidence.json").read_text())
                    self.assertEqual(data["engine"], raw)
                    self.assertEqual(delivery_order(data, panel), order)
                    self.assertIn("hand", data)
                    self.assertEqual(len(data["events"]), step)
                    self.assertEqual(len(data["drain"]), len(raw) - step)
                    reports.append(data["drive"])
                self.assertEqual(*reports)
                report = reports[0]
                self.assertEqual(report["status"], "unmodelled")
                self.assertEqual((report["step"], report["field"]), (step, field))
                self.assertTrue(report["reason"])
                self.assertIn("raw", report)
                print("mutation", number, step, field, "reproduced")
        print("VOCAB mutations", len(CASES))


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
