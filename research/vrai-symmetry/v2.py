"""Run the preregistered clean inventory before any seeded or end-to-end work."""
from __future__ import annotations

from collections import Counter
from itertools import permutations
import json
import os
from pathlib import Path

from adapter import drive
from fixtures import FIXTURES, FOUR
from matrix import matrix
from schedules import EXPECTED, OBLIGATIONS, PANELS, POSITIONS, Json, measure, require
from v1 import DRIVER, M0, OUT, digest, save
from verify import delivery_order, equal, matched_answer, verify

BINARY = OUT / "clean"


def exercise(panel: str, requested: str, folder: Path, seed: int | None = None) -> Json:
    folder.mkdir()
    fixture = OUT / f"{panel}.spock"
    binding = {"sha": os.environ["GITHUB_SHA"], "reference": M0,
               "panel": panel, "seed": seed, "delivery": "controlled", "backend": "VM",
               "sha256": {p.name: digest(p) for p in (fixture, BINARY, DRIVER, Path("keep_protocol.spock"))}}
    save(folder / "binding.json", binding)
    data = drive(DRIVER, BINARY, fixture, panel, requested, folder, seed)
    save(folder / "evidence.json", data)
    order = delivery_order(data)
    binding.update(order=order, drain=data["drain"])
    save(folder / "binding.json", binding)
    verify(data, panel, DRIVER, fixture)
    save(folder / "evidence.json", data)
    answer = matched_answer(data)
    equal(sorted(order), sorted(requested), "slot inventory")
    if seed is None:
        equal(order, requested, "delivery order")
    counts = measure([e["state"] for e in data["events"]])
    equal(data["drive"]["steps"], len(order) + 3, "through inspect")
    require(data["drive"]["steps"] <= 32, "input cap")
    print(folder.name, panel, order, "match")
    return {"panel": panel, "order": order, "answer": answer, "counts": counts,
            "drive": data["drive"], "engine": data["engine"], "orbit": data.get("orbit")}


def deterministic() -> tuple[Json, Counter[str]]:
    inventory, answers = {}, {}
    counts: Counter[str] = Counter()
    for name, panel in PANELS.items():
        for slots in permutations(sorted(panel.columns)):
            order = "".join(map(str, slots))
            label = f"{name}-{order}"
            require(label not in inventory, f"duplicate {label}")
            record = exercise(name, order, OUT / label)
            equal(record["answer"], answers.setdefault(name, record["answer"]), label)
            inventory[label] = record
            counts.update(record["counts"])
    equal(dict(counts), EXPECTED, "measured coverage")
    equal(len(inventory), 84, "schedule count")
    equal(sorted(OBLIGATIONS), list(range(1, 13)), "obligations")
    for examples in OBLIGATIONS.values():
        require(all(label in inventory for label in examples), "missing witness")
    # The detailed verifier checks every intermediate lowering and fresh predicate log.
    for label, sequence in {"Descent-9735": [7, 3], "Descent-9375": [3],
                            "Roots-9753": [5, 3]}.items():
        lower = [entry["pos"] for d in inventory[label]["engine"][1:-2] for entry in d["lowered"]]
        equal(lower, [list(POSITIONS[i]) for i in sequence], label)
    save(OUT / "inventory.json", inventory)
    print("deterministic", counts, "12 obligations")
    return inventory, counts


def seeds(inventory: Json, numbers: range) -> Json:
    seeded = {}
    for seed in numbers:
        # Choose the fixture round-robin. Drive picks each delivery from the
        # enabled slots on a fresh instance, using the actual seed.
        name = list(PANELS)[seed % len(PANELS)]
        offered = "".join(map(str, sorted(PANELS[name].columns)))
        record = exercise(name, offered, OUT / f"seed-{seed}", seed)
        equal(record, inventory[name + "-" + record["order"]], f"seed {seed} replay")
        seeded[str(seed)] = record
    equal(len(seeded), len(numbers), "seed count")
    return seeded


def campaign() -> None:
    inventory, counts = deterministic()
    seeded = seeds(inventory, range(64))
    save(OUT / "seeded.json", seeded)
    reports = matrix(BINARY, OUT / "matrix")
    save(OUT / "normalized.json", {"inventory": inventory, "seeds": seeded, "reports": reports,
                                   "counts": counts, "obligations": OBLIGATIONS})
    summary = {"sha": os.environ["GITHUB_SHA"], "counts": counts, "obligations": OBLIGATIONS,
               "seeds": len(seeded), "matrix": len(reports) * 4, "history": ["pr55", "c2", "c3", "c4"],
               "normalized_sha256": digest(OUT / "normalized.json"),
               "arm": os.environ["V2_ARM"], "baseline": os.environ["V2_BASELINE"]}
    save(OUT / "v2.json", summary)
    print(json.dumps(summary, sort_keys=True))
    if summary["arm"] == "clean":
        equal(summary["baseline"], "", "first clean run")
    else:
        require(summary["arm"] in ("repeat", "warm_contract"), "unknown V2 contract arm")
        equal(f'{summary["sha"]}:{summary["normalized_sha256"]}', summary["baseline"],
              "revision, normalized evidence and coverage vs first clean run")


if __name__ == "__main__":
    require(BINARY.is_file() and DRIVER.is_file(), "missing clean build")
    for name, source in {**FIXTURES, **FOUR}.items():
        (OUT / f"{name}.spock").write_text(source)
    campaign()
