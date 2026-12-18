"""Map bridge observations to the keep vocabulary. Never infer a missing row."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from schedules import Json


@dataclass
class Unmodelled(Exception):
    step: int
    field: str
    raw: object
    reason: str


@dataclass
class Projection:
    step: int
    roots: bool

    def read(self, obj: object, key: str, prefix: str = "") -> Any:
        if not isinstance(obj, dict) or key not in obj:
            raise Unmodelled(self.step, prefix + key, obj, "missing field")
        return obj[key]

    def array(self, value: Any, field: str, size: int | None = None) -> list:
        if not isinstance(value, list) or (size is not None and len(value) != size):
            reason = "expected array" if size is None else f"expected {size} elements"
            raise Unmodelled(self.step, field, value, reason)
        return value

    def one(self, matches: list, field: str, raw: object) -> Any:
        if len(matches) != 1:
            raise Unmodelled(self.step, field, raw, f"expected one match, found {len(matches)}")
        return matches[0]

    def number(self, value: Any, field: str, options: range) -> int:
        if type(value) is not int or value not in options:
            raise Unmodelled(self.step, field, value, f"expected integer in {options}")
        return value

    def state(self, value: Any, field: str, context: bool = False) -> list:
        kind, tag = self.array(value, field, 2)
        self.number(kind, field + ".kind", range(4) if context else range(2, 4))
        self.number(tag, field + ".tag", range(2))
        return value

    def item(self, entry: Json, field: str, initial: bool = False) -> Json:
        pos = self.read(entry, "pos", field + ".")
        outer, inner = self.array(pos, field + ".pos", 2)
        self.number(outer, field + ".pos.outer", range(2))
        self.number(inner, field + ".pos.inner", range(1 << 32))
        kind, tag = self.state(self.read(entry, "state", field + "."), field + ".state")
        return {"pos": {"outer": outer, "inner": inner},
                "parent": "Initial" if initial or self.roots else ("P", "Q")[outer],
                "key": ("K", "L")[kind - 2], "rep": ("A", "B")[tag]}

    def checks(self, data: Json, field: str) -> list:
        checks = self.array(self.read(data, field), field)
        for i, check in enumerate(checks):
            path = f"{field}[{i}]"
            _, state, held = self.array(check, path, 3)
            self.state(state, path + ".state", field == "initial")
            if type(held) is not bool:
                raise Unmodelled(self.step, path + ".held", held, "expected boolean")
        return checks

    def prior(self, snapshot: Json, initial: list) -> list[Json]:
        parents = self.array(self.read(snapshot, "parents"), "parents", 0 if self.roots else 2)
        rows = []
        claimed = []
        for i, parent in enumerate(parents):
            field = f"parents[{i}]"
            state = self.state(self.read(parent, "state", field + "."), field + ".state", True)
            # Kinds 0 and 1 are real context parents, never protocol rows.
            matches = [j for j, (_, s, _) in enumerate(initial) if s == state]
            index = self.one(matches, "prior.initial", state)
            claimed.append(index)
            if state[0] in (2, 3):
                rows.append({"item": self.item(parent, field, True), "violated": not initial[index][2]})
        # Check the reverse join too, including context parents. Prefer the
        # orphaned check when a duplicate parent displaced a distinct row.
        for j, check in enumerate(initial):
            if j not in claimed:
                raise Unmodelled(self.step, "prior.orphan", check, "initial check has no parent")
        for j in claimed:
            if claimed.count(j) > 1:
                raise Unmodelled(self.step, "prior.reused", initial[j], "multiple parents share a check")
        return rows

    def delivery(self, data: Json) -> tuple[Json, list[Json]]:
        worker = self.number(self.read(data, "worker"), "worker", range(2))
        arrival = {"worker": ("Left", "Right")[worker], "item": self.item(data, "delivery")}
        inserted = self.array(self.read(data, "inserted"), "inserted")
        checks = self.checks(data, "checks")
        if len(inserted) > 1 or len(checks) != len(inserted):
            raise Unmodelled(self.step, "provisional.checks", {"checks": checks, "inserted": inserted},
                             "expected one check per insertion and at most one insertion")
        rows = []
        for row, (_, state, held) in zip(inserted, checks, strict=True):
            item = self.item(row, "inserted[0]")
            if state != row["state"]:
                raise Unmodelled(self.step, "provisional.state", [state, row["state"]],
                                 "check and insertion disagree")
            rows.append({"item": item, "violated": not held})
        return arrival, rows

    def identifier(self, value: Any, field: str) -> list:
        worker, index = self.array(value, field, 2)
        self.number(worker, field + ".worker", range(2))
        self.number(index, field + ".index", range(1 << 64))
        return value

    def publication(self, snapshot: Json, initial: list, problem: Json | None) -> Json:
        prior = self.prior(snapshot, initial)
        rows = self.array(self.read(snapshot, "rows"), "rows")
        ids, frontier = [], []
        for i, row in enumerate(rows):
            field = f"rows[{i}]"
            ident = self.identifier(self.read(row, "id", field + "."), field + ".id")
            if ident in ids:
                raise Unmodelled(self.step, field + ".id", ident, "duplicate row id")
            ids.append(ident)
            frontier.append({"item": self.item(row, field), "violated": False})
        for i, violation in enumerate(self.array(self.read(snapshot, "violations"), "violations")):
            field = f"violations[{i}]"
            ident, _ = self.array(violation, field, 2)
            self.identifier(ident, field + ".id")
            index = self.one([j for j, key in enumerate(ids) if key == ident], "violations.row", ident)
            if frontier[index]["violated"]:
                raise Unmodelled(self.step, field, violation, "duplicate violation")
            frontier[index]["violated"] = True
        witness = []
        if problem is not None:
            trace = self.array(self.read(problem, "trace", "witness."), "witness.trace",
                               1 if self.roots else 2)
            index = None
            if not self.roots:
                parent = self.state(self.read(trace[0], "state", "witness.parent."),
                                    "witness.parent.state", True)
                index = self.one([i for i, p in enumerate(snapshot["parents"]) if p["state"] == parent],
                                 "witness.parent", parent)
            child = self.state(self.read(trace[-1], "state", "witness.child."), "witness.child.state")
            matches = [row for row in rows if row["state"] == child
                       and (self.roots or row["pos"][0] == index)]
            row = self.one(matches, "witness.row", trace)
            witness.append({"item": self.item(row, "witness.row"), "violated": True})
        return {"prior": prior, "frontier": frontier, "witness": witness}
