"""Check four-slot engine evidence against the registered inventory, outside the bridge."""
from __future__ import annotations

from pathlib import Path

from schedules import PANELS, POSITIONS, Json, expected_states
from verify import VALID, equal, replay


def verify_four(bundle: Json, panel: str, order: str, driver: Path, fixture: Path) -> Json:
    hand = PANELS[panel]
    roots = panel == "Roots"
    raw = bundle["engine"]
    start, *sent, finish, inspect = raw
    equal((start["group"], start["view"]), ([], "State::key"), "key regime")
    parents = [] if roots else [[0, 0], [1, 1]]
    equal([p["state"] for p in start["parents"]], parents, "context")
    equal(start["initial"], [[VALID, p, True] for p in parents], "context checks")
    equal(bundle["drive"]["status"], "match", "drive")
    actual = [e["state"] for e in bundle["events"]]
    for state in actual:
        state["provisional"].sort(key=lambda r: tuple(r["item"]["pos"][k] for k in ("outer", "inner")))
    equal(actual, expected_states(panel, tuple(map(int, order))), "hand observations")
    deliveries = {int(s): d for s, d in zip(order, sent, strict=True)}
    first, lowest = {}, {}
    provisional = []
    edges = []
    for slot, d in deliveries.items():
        outer, inner = POSITIONS[slot]
        key, tag, truth = hand.columns[slot]
        state = [2 if key == "K" else 3, int(tag == "B")]
        parent = None if roots else parents[outer]
        equal((d["worker"], d["pos"], d["state"], d["parent"], d["lookup"], d["renamer_inputs"]),
              (outer, [outer, inner], state, parent, state[:1], []), f"slot {slot}")
        fresh = key not in first
        equal(d["checks"], [[VALID, state, truth == "+"]] if fresh else [], "provisional check")
        if fresh:
            (row,) = d["inserted"]
            equal((row["pos"], row["state"], row["id"][0]), (d["pos"], state, outer), "insert")
            first[key] = row
            if truth == "!":
                provisional.append([row["id"], VALID])
        else:
            equal(d["inserted"], [], "duplicate")
        lower = []
        if not fresh and slot < lowest[key]:
            lower = [{"stored": {**first[key], "pos": d["pos"]}, "pos": d["pos"], "candidate": state}]
        equal(d["lowered"], lower, "intermediate lower mark")
        lowest[key] = min(slot, lowest.get(key, slot))
        equal(sorted(d["violations"]), sorted(provisional), "pending failures")
    for slot, cell in hand.columns.items():
        d = deliveries[slot]
        edges.append(replay(driver, fixture, False, d["parent"], d["state"],
                            "pass" if cell[2] == "+" else "fail"))
    bundle["ordered_yields"] = edges
    barrier = finish["barrier"]
    equal(inspect, barrier, "inspection")
    equal(barrier["parents"], start["parents"], "context after keep")
    rows, rechecks, violations = [], [], []
    for slot in hand.frontier:
        cell = hand.columns[slot]
        d, original = deliveries[slot], first[cell[0]]
        rows.append({"id": original["id"], "pos": d["pos"], "state": d["state"]})
        if original["pos"] != d["pos"]:
            rechecks.append([VALID, d["state"], cell[2] == "+"])
        if cell[2] == "!":
            violations.append([original["id"], VALID])
    equal(barrier["rows"], rows, "stored frontier")
    equal(sorted(barrier["violations"]), sorted(violations), "retained failures")
    equal(finish["rechecks"], rechecks, "fresh checks")
    problem = None
    if hand.witness is not None:
        d = deliveries[hand.witness]
        path = [{"action": None, "args": [], "state": d["state"] if roots else d["parent"]}]
        if not roots:
            path.append({"action": "State::next", "args": [], "state": d["state"]})
        problem = {"name": VALID, "trace": path}
    equal(finish["problem"], problem, "first violation")
    if problem:
        trace = finish["problem"]["trace"]
        bundle["witness_replay"] = replay(driver, fixture, False,
                                          None if roots else trace[0]["state"], trace[-1]["state"],
                                          "fail", trace[-1]["action"], trace[-1]["args"])
    return actual[-1]["observed"]
