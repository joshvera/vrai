"""Fail closed on missing path evidence, even when the reference drive accepts."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess

from schedules import Json, PANELS, SLOTS, expected_states, require

VALID = "State::valid"
SLOT_IDS = {name: str(slot) for slot, name in SLOTS.items()}


class Mismatch(ValueError):
    def __init__(self, field: str, actual: object, want: object):
        self.field = field
        super().__init__(f"{field}: got {actual!r}, expected {want!r}")


def equal(actual: object, want: object, field: str) -> None:
    if actual != want:
        raise Mismatch(field, actual, want)


def differences(want: object, got: object, path: str) -> list[str]:
    """Compare without editing the hand table. Its rows also occur in earlier inputs."""
    if isinstance(want, dict) and isinstance(got, dict) and want.keys() == got.keys():
        return [d for k in want for d in differences(want[k], got[k], f"{path}.{k}")]
    if isinstance(want, list) and isinstance(got, list) and len(want) == len(got):
        return [d for i, v in enumerate(want) for d in differences(v, got[i], f"{path}[{i}]")]
    return [] if type(want) is type(got) and want == got else [f"{path}: {want} -> {got}"]


def replay(driver: Path, fixture: Path, symmetric: bool, source: list | None, target: list,
           verdict: str, action: str = "State::next", args: tuple = ()) -> Json:
    def state(pair: list) -> Json:
        kind, tag = pair
        return {"kind": kind, "tag": ["a", "b"][tag] if symmetric else tag}

    edge = [{"state": state(target)}] if source is None else [
        {"state": state(source)}, {"action": action, "args": list(args), "state": state(target)}]
    text = "".join(json.dumps(e) + "\n" for e in edge)
    result = subprocess.run([driver, "edge", fixture], text=True, input=text,
                            capture_output=True, timeout=30)
    require(result.returncode == 0, f"edge replay {edge}: {result.stderr}")
    report = json.loads(result.stdout)
    equal(report["verdict"], verdict, "replayed verdict")
    return {"input": edge, **report}


def verify_pair_raw(bundle: Json, panel: str, order: str, driver: Path, fixture: Path) -> None:
    raw = bundle["engine"]
    start, first, second, finish, inspect = raw
    symmetric = panel in ("BothBad", "BothGood")
    equal(start["group"], [["Tag", [[1, 0]]]] if symmetric else [], "nonidentity group")
    equal(start["view"], None if symmetric else "State::key", "view")
    parents = start["parents"]
    context = [[0, 0], [1, 0] if symmetric else [2 if panel == "Seen" else 1, 1]]
    equal([p["state"] for p in parents], context, "parents")
    equal(parents[0]["id"] != parents[1]["id"], True, "distinct parents")
    if panel == "Seen":
        equal(parents[1]["pos"], [1, 0], "earlier KB initial position")
    equal(start["initial"], [[VALID, p, True] for p in context], "real initial checks")

    snapshot = finish["barrier"]
    equal(snapshot["parents"], parents, "prior after keep")
    equal(inspect, snapshot, "inspection")
    hand = PANELS[panel]
    deliveries = {int(s): d for s, d in zip(order, [first, second], strict=True)}
    if symmetric:
        # Only the Tag coordinate varies. Both atom values are ordered by
        # declaration, so integer/index tuple order is Spock order here.
        ka, kb = deliveries[3]["state"], deliveries[9]["state"]
        swap = start["group"][0][1][0]
        equal([ka[0], swap[ka[1]]], kb, "whole-state permutation")
        equal(ka != kb, True, "nontrivial orbit")
        least = min(ka, kb)
        bundle["orbit"] = {"identity": [0, 1], "swap": swap, "KA": ka, "KB": kb, "least": least}
    ids: dict[int, list] = {}
    failures: list = []
    edges = {}
    replaced = order == "93" and panel not in ("Separate", "Seen")
    for slot, d in deliveries.items():
        cell = hand.columns[slot]
        p = 0 if slot == 3 else 1
        state = [2 if cell[0] == "K" else 3, 0 if cell[1] == "A" else 1]
        equal((d["worker"], d["pos"], d["parent"], d["state"]),
              (p, [p, 0], context[p], state), f"slot {slot} delivery")
        equal(d["renamer_inputs"], [state] if symmetric else [], "renamer call")
        equal(d["lookup"], least if symmetric else state[:1], "actual lookup")
        held = cell[2] == "+"
        edges[slot] = replay(driver, fixture, symmetric, context[p], state,
                             "pass" if held else "fail")
        fresh = (slot == 9 if panel == "Seen" else panel == "Separate" or d is first)
        equal(d["checks"], [[VALID, state, held]] if fresh else [], "provisional")
        if fresh:
            equal(len(d["inserted"]), 1, "inserted count")
            row = d["inserted"][0]
            equal((row["state"], row["pos"]), (state, [p, 0]), "insertion")
            ids[slot] = row["id"]
            equal(ids[slot][0], p, "inserting worker")
            if not held:
                failures.append([row["id"], VALID])
        else:
            equal(d["inserted"], [], "duplicate or old key")
        equal(d["violations"], failures, "pending violations")
        if replaced and d is second:
            equal(d["lowered"], [{"stored": {"id": ids[9], "pos": [0, 0], "state": [2, 1]},
                                  "pos": [0, 0], "candidate": [2, 0]}], "reached lower position")
        else:
            equal(d["lowered"], [], "unexpected replacement")
    bundle["ordered_yields"] = [edges[3], edges[9]]
    equal(finish["rechecks"], [[VALID, [2, 0], hand.columns[3][2] == "+"]]
          if replaced else [], "winner recheck")
    rows = snapshot["rows"]
    equal(len(rows), len(hand.frontier), "published count")
    final_failures = []
    for slot, row in zip(hand.frontier, rows, strict=True):
        ident = ids[9 if replaced else slot]
        target = deliveries[slot]["state"]
        equal(row, {"id": ident, "pos": deliveries[slot]["pos"], "state": target}, "stored row")
        if hand.columns[slot][2] == "!":
            final_failures.append([ident, VALID])
    equal(snapshot["violations"], final_failures, "retained violations")
    problem = finish["problem"]
    if hand.witness is None:
        equal(problem, None, "unexpected problem")
    else:
        edge = deliveries[hand.witness]
        child = edge["state"]
        equal(problem, {"name": VALID, "trace": [
            {"action": None, "args": [], "state": edge["parent"]},
            {"action": "State::next", "args": [], "state": child}]}, "actual problem")
        parent, step = problem["trace"]
        bundle["witness_replay"] = replay(driver, fixture, symmetric, parent["state"], step["state"],
                                          "fail", step["action"], step["args"])


def delivery_order(bundle: Json, panel: str) -> str:
    """Bind the oracle's last request to its step. Only the engine may drain."""
    report = bundle["drive"]
    requests = bundle["requests"]
    pending = [SLOTS[k] for k in sorted(PANELS[panel].columns)]
    finish = len(pending) + 2
    last = finish + 1
    if report["status"] == "match":
        step = report.get("steps")
        require(type(step) is int and step == last, "match must reach inspect")
    else:
        require(report["status"] in ("rejected", "unmodelled"), "missing semantic verdict")
        step = report.get("step")
        require(type(step) is int and 1 <= step <= last, "invalid rejection step")

    require(isinstance(requests, list) and len(requests) == step + 1, "request prefix length")
    require(requests[0] == {"init": True} and requests[0]["init"] is True and
            requests[1] == {"action": "State::begin_level", "args": [panel]},
            "request prefix must initialize and begin the panel")
    delivered = []
    for request in requests[2:finish]:
        choices = [s for s in pending if request == {"action": "State::discover", "args": [s]}]
        require(len(choices) == 1, "request prefix must discover a pending slot")
        delivered.append(choices[0])
        pending.remove(choices[0])
    terminal = [{"action": "State::finish_level", "args": []},
                {"action": "State::inspect", "args": []}]
    ending = requests[finish:]
    require(ending == terminal[:len(ending)], "request prefix ending")
    drain = pending + ["finish", "inspect"][len(ending):]
    require(bundle.get("drain") == drain, "expected canonical drain after last request")
    require(len(bundle["engine"]) == last, "incomplete raw session")

    # Init has no action. An unmodelled request has no projected event.
    events = bundle["events"]
    require(len(events) == len(requests) - int(report["status"] == "unmodelled"),
            "projected request prefix length")
    for i, event in enumerate(events):
        action = {k: v for k, v in event.items() if k != "state"}
        require(action == (requests[i] if i else {}), f"event differs from request at step {i}")
    return "".join(SLOT_IDS[slot] for slot in delivered + pending)


def verify(bundle: Json, panel: str, driver: Path, fixture: Path) -> str:
    """Check the complete raw session first, independently of the oracle prefix."""
    from four import verify_four_raw

    order = delivery_order(bundle, panel)
    raw_check = verify_four_raw if len(order) == 4 else verify_pair_raw
    try:
        raw_check(bundle, panel, order, driver, fixture)
    except Mismatch as mismatch:
        bundle["hand"] = {"status": "rejected", "field": mismatch.field, "reason": str(mismatch)}
    except (KeyError, IndexError, TypeError, ValueError) as error:
        # Malformed raw evidence is not a hand-table discrepancy. Preserve the
        # independently obtained oracle verdict without converting an exception.
        bundle["hand"] = {"status": "unresolved", "error": type(error).__name__, "reason": str(error)}
    else:
        bundle["hand"] = {"status": "match"}

    bundle["projected_differences"] = projected_differences(
        panel, order, bundle["events"], bundle["drive"])
    return order


def projected_differences(panel: str, order: str, events: list[Json], report: Json) -> list[str]:
    """Compare just the projected prefix. This makes no claim about a raw session."""
    expected = expected_states(panel, tuple(map(int, order)))
    actual = copy.deepcopy([event["state"] for event in events])
    for state in actual:
        state["provisional"].sort(key=lambda row: tuple(row["item"]["pos"][k]
                                                       for k in ("outer", "inner")))
    if report["status"] == "match":
        equal(len(actual), len(expected), "complete projected trace")
    else:
        require(report["status"] in ("rejected", "unmodelled"), "missing semantic verdict")
        equal([json.loads(line) for line in report["trace"].splitlines()],
              events, "oracle prefix")
        equal(len(actual), report["step"] + int(report["status"] == "rejected"), "prefix length")
    return [
        diff for i, state in enumerate(actual)
        for diff in differences(expected[i], state, f"step[{i}]")
    ]


def matched_answer(bundle: Json) -> Json:
    equal(bundle["drive"]["status"], "match", "drive")
    equal(bundle["hand"], {"status": "match"}, "raw hand table")
    equal(bundle["projected_differences"], [], "full observations against hand answers")
    return bundle["events"][-1]["state"]["observed"]
