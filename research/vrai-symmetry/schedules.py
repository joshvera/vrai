"""Experimental V0 reference only. Check the model before trusting any schedules."""

from __future__ import annotations

import json
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path
from typing import Any

MODEL = Path("keep_protocol.spock")
SLOTS = {3: "Three", 5: "Five", 7: "Seven", 9: "Nine"}
POSITIONS = {3: (0, 0), 5: (0, 1), 7: (0, 2), 9: (1, 0)}
Json = dict[str, Any]


@dataclass(frozen=True)
class Panel:
    columns: dict[int, str]
    frontier: tuple[int, ...]
    witness: int | None


# Hand answers in registration order, independent of the model's publish function.
PANELS = {
    "Drop": Panel({3: "KA+", 9: "KB!"}, (3,), None),
    "Find": Panel({3: "KA!", 9: "KB+"}, (3,), 3),
    "BothBad": Panel({3: "KA!", 9: "KB!"}, (3,), 3),
    "BothGood": Panel({3: "KA+", 9: "KB+"}, (3,), None),
    "Separate": Panel({3: "KA+", 9: "LB!"}, (3, 9), 9),
    "Seen": Panel({3: "KA+", 9: "LB+"}, (9,), None),
    "Split": Panel({3: "KA+", 5: "LB+", 7: "KB+", 9: "LA+"}, (3, 5), None),
    "Descent": Panel({3: "KA!", 5: "KA!", 7: "KB!", 9: "KB!"}, (3,), 3),
    "Roots": Panel({3: "LB!", 5: "KA!", 7: "LA!", 9: "KB!"}, (3, 5), 3),
}
OBLIGATIONS = {
    1: ["BothGood-39"], 2: ["BothGood-93"], 3: ["Descent-9735"],
    4: ["Descent-9375"], 5: ["Split-9753"], 6: ["BothBad-93"],
    7: ["Seen-39", "Seen-93"], 8: ["Roots-9753"], 9: ["BothGood-93"],
    10: ["Drop-93"], 11: ["Find-93", "BothBad-93"], 12: ["Roots-5379"],
}
EXPECTED = dict(schedules=84, deliveries=312, insertions=134, published=134,
                changed=70, concrete_changes=64, witnesses=54)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def row(slot: int, cell: str, initial: bool) -> Json:
    outer, inner = POSITIONS[slot]
    parent = "Initial" if initial else ("Q" if slot == 9 else "P")
    return {"item": {"pos": {"outer": outer, "inner": inner}, "parent": parent,
                     "key": cell[0], "rep": cell[1]}, "violated": cell[2] == "!"}


def expected_states(name: str, order: tuple[int, ...]) -> list[Json]:
    panel = PANELS[name]
    rows = {s: row(s, cell, name == "Roots") for s, cell in panel.columns.items()}
    prior = [row(9, "KB+", True)] if name == "Seen" else []
    empty = {"prior": [], "frontier": [], "witness": []}
    answer = {"prior": prior, "frontier": [rows[s] for s in panel.frontier],
              "witness": [rows[panel.witness]] if panel.witness else []}
    arrivals: list[Json] = []
    pending = list(panel.columns)
    inserted: dict[str, int] = {}

    def state(phase: str) -> Json:
        ready = phase == "Ready"
        finished = phase in ("Closed", "Inspected")
        result = answer if finished else {**empty, "prior": [] if ready else prior}
        return {
            "phase": phase, "panel": "BothGood" if ready else name,
            "pending": [] if ready else [SLOTS[s] for s in pending],
            "batch": {"arrivals": arrivals.copy(), "result": result},
            "provisional": [] if finished else [rows[s] for s in sorted(inserted.values())],
            "observed": answer if phase == "Inspected" else empty,
        }

    states = [state("Ready"), state("Open")]
    for s in order:
        pending.remove(s)
        item = rows[s]["item"]
        arrivals.append({"worker": "Right" if s == 9 else "Left", "item": item})
        if not (prior and item["key"] == "K"):
            inserted.setdefault(item["key"], s)
        states.append(state("Open"))
    return states + [state("Closed"), state("Inspected")]


def measure(states: list[Json]) -> Counter[str]:
    # Count actual matched rows. A lower position can retain the same representative.
    first = {r["item"]["key"]: r["item"] for r in states[-3]["provisional"]}
    answer = states[-1]["observed"]
    final = [r["item"] for r in answer["frontier"]]
    return Counter(
        schedules=1, deliveries=len(states[-1]["batch"]["arrivals"]),
        insertions=len(first), published=len(final),
        changed=sum(d["pos"] != first[d["key"]]["pos"] for d in final),
        concrete_changes=sum(d["rep"] != first[d["key"]]["rep"] for d in final),
        witnesses=len(answer["witness"]),
    )


def invoke(binary: Path, prefix: Path, args: list[str], code: int) -> Json:
    command = [str(binary), *args, "--json"]
    run = subprocess.run(command, capture_output=True, text=True)
    prefix.with_suffix(".json").write_text(run.stdout)
    prefix.with_suffix(".stderr").write_text(run.stderr)
    prefix.with_suffix(".run").write_text(json.dumps({"argv": command, "exit": run.returncode}))
    require(run.returncode == code,
            f"{prefix}: expected exit {code}, got {run.returncode}\n{run.stderr}\n{run.stdout[:3000]}")
    report = json.loads(run.stdout)
    require(report["model"] == "keep_protocol" and report["unchecked"] == [],
            f"{prefix}: wrong model or unchecked properties")
    return report


def check(binary: Path, model: Path, prefix: Path, invariant: str | None = None) -> Json:
    result = invoke(binary, prefix, ["check", str(model), "--model", "keep_protocol",
                                    "--no-cache", "--ignore-expect"], 12 if invariant else 0)
    want = {"kind": "invariant", "name": "State::" + invariant} if invariant else {"kind": "ok"}
    require(result["outcome"] == want, f"{prefix}: expected {want}, got {result['outcome']}")
    return result


def schedules(binary: Path, output: Path) -> Json:
    counts: Counter[str] = Counter()
    inventory: dict[str, Json] = {}
    for name, panel in PANELS.items():
        for order in permutations(sorted(panel.columns)):
            label = name + "-" + "".join(map(str, order))
            require(label not in inventory, f"duplicate schedule {label}")
            trace = output / f"{label}.jsonl"
            events = [
                {"state": {"phase": "Ready"}},
                {"action": "State::begin_level", "args": [name]},
                *[{"action": "State::discover", "args": [SLOTS[s]]} for s in order],
                {"action": "State::finish_level", "args": []},
                {"action": "State::inspect", "args": []},
            ]
            trace.write_text("".join(json.dumps(event) + "\n" for event in events))
            result = invoke(binary, output / label, ["trace", str(MODEL), str(trace),
                            "--require-all-properties", "--max-stutters", "0"], 0)
            steps = result["behavior"]
            require(result["outcome"]["kind"] == "matches" and
                    result["matched"] == result["states"] == len(events) and
                    [step["line"] for step in steps] == list(range(1, len(events) + 1)),
                    f"{label}: missing or extra steps")
            states = [step["state"] for step in steps]
            for i, (actual, want) in enumerate(zip(states, expected_states(name, order), strict=True)):
                # Only these two multi-element fields are sets. Preserve publication order.
                actual["pending"].sort(key=list(SLOTS.values()).index)
                actual["provisional"].sort(key=lambda r: (r["item"]["pos"]["outer"],
                                                          r["item"]["pos"]["inner"]))
                require(actual == want, f"{label} step {i}: expected {want}, got {actual}")
            observed = measure(states)
            counts.update(observed)
            inventory[label] = {"panel": name, "slots": order, "counts": observed,
                                "answer": states[-1]["observed"]}
    require(dict(counts) == EXPECTED, f"expected {EXPECTED}, got {counts}")
    for number, examples in OBLIGATIONS.items():
        require(all(example in inventory for example in examples), f"missing obligation {number}")
    return {"counts": counts, "obligations": OBLIGATIONS, "inventory": inventory}


@dataclass(frozen=True)
class Control:
    name: str
    panel: str
    invariant: str
    edit: str  # Changed Report field, or the insertion check in submit.
    difference: Json


def controls() -> list[Control]:
    good = row(3, "KA+", False)
    wrong_parent = {**good, "item": {**good["item"], "parent": "Q"}}
    return [
        Control("missing-key", "Drop", "key_coverage", "frontier: []", {"frontier": []}),
        Control("extra-key", "Seen", "key_coverage",
                "frontier: [Row { item: delivery(f, Three).item, violated: false }, ordered(rows)[0]]",
                {"frontier": [good, row(9, "LB+", False)]}),
        Control("stale-position", "Descent", "provenance",
                "frontier: [Row { item: delivery(f, Five).item, violated: true }]",
                {"frontier": [row(5, "KA!", False)]}),
        Control("mixed-state", "BothGood", "provenance",
                "frontier: [Row { item: Discovery { pos: position(Three), parent: P, key: K, rep: B }, violated: false }]",
                {"frontier": [row(3, "KB+", False)]}),
        Control("mixed-parent", "BothGood", "provenance",
                "frontier: [Row { item: Discovery { pos: position(Three), parent: Q, key: K, rep: A }, violated: false }]",
                {"frontier": [wrong_parent]}),
        Control("changed-prior", "Seen", "publication", "prior: {}", {"prior": []}),
        Control("reversed", "Separate", "publication", "frontier: [ordered(rows)[1], ordered(rows)[0]]",
                {"frontier": [row(9, "LB!", False), good]}),
        Control("missing-check", "Drop", "insertion_checks", "first && f != Drop", {"provisional": []}),
        Control("stale-violation", "Drop", "first_problem",
                "witness: [Row { item: delivery(f, Nine).item, violated: true }]",
                {"witness": [row(9, "KB!", False)]}),
        Control("lost-violation", "Find", "first_problem", "witness: []", {"witness": []}),
    ]


def broken_copy(source: str, control: Control) -> str:
    if control.invariant == "insertion_checks":
        anchor = "let checked = if first {"
        replacement = "let checked = if " + control.edit + " {"
    else:
        anchor = "Report { prior: old, frontier: ordered(rows), witness }"
        replacement = (f"let correct = {anchor};\n"
                       f"    if f == {control.panel} {{ Report {{ ..correct, {control.edit} }} }}"
                       " else { correct }")
    require(source.count(anchor) == 1, f"{control.name}: ambiguous source edit")
    return source.replace(anchor, replacement)


def counterexample(binary: Path, output: Path, control: Control) -> Json:
    prefix = output / control.name
    model = prefix.with_suffix(".spock")
    model.write_text(broken_copy(MODEL.read_text(), control))
    report = check(binary, model, prefix, control.invariant)
    final = report["trace"][-1]["state"]
    if control.invariant == "insertion_checks":
        require(final["phase"] == "Open" and len(final["batch"]["arrivals"]) == 1,
                f"{prefix}: expected the first insertion")
        actual = {"provisional": final["provisional"]}
    else:
        require(final["phase"] == "Inspected", f"{prefix}: expected inspection")
        actual = final["observed"]
    require(final["panel"] == control.panel and
            all(actual[k] == v for k, v in control.difference.items()),
            f"{prefix}: wrong counterexample {final}")
    return {"control": control.name, "outcome": report["outcome"], "trace": report["trace"]}


def main(binary: Path, output: Path) -> None:
    output.mkdir(exist_ok=True)
    summary: Json = {"stage": "frozen model", "status": "incomplete"}
    try:
        summary["clean"] = check(binary, MODEL, output / "clean")
        summary["stage"] = "broken references"
        summary["counterexamples"] = []
        for control in controls():
            summary["counterexamples"].append(counterexample(binary, output, control))
        summary["stage"] = "schedule replay"
        summary.update(schedules(binary, output))
        summary["status"] = "passed"
        print(f"{summary['counts']}, {len(OBLIGATIONS)} obligations, "
              f"{len(summary['counterexamples'])} specific counterexamples")
    except Exception as exc:
        summary["error"] = str(exc)
        raise
    finally:
        (output / "reference.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
