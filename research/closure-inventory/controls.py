"""Check emitted JSON against the pinned model and request rows under -OO."""
import argparse
from collections import Counter
import json
import sys

from inventory import LEDGER, snapshot
from props import parse_expectations, require


def check(document: dict) -> None:
    rows = parse_expectations(LEDGER, None, snapshot(LEDGER))
    names = {name for name, kind in rows if kind == "model"}
    models = document["models"]
    require(len(names) == 264 and models.keys() == names, "model coverage")
    requests = {(name, claim) for name, claim in rows if claim.startswith("temporal ")}
    require(len(requests) == 151 and requests == {
        (name, claim) for name, row in models.items() for claim in row["temporal"]
    }, "temporal coverage")

    sizes = Counter(name for name, claim in rows if claim != "model" and name in names)
    for name, row in models.items():
        settings, lean, rust = rows[name, "model"]
        policy, fair, *options = settings.split()
        declared, expanded, binders = map(int, fair.removeprefix("fair=").split("/"))
        binding = next((v.split("=")[1] for v in options if v.startswith("bindings=")), None)
        require(type(row["request_count"]) is int, f"{name}: request_count must be an integer")
        require(row["bindings_sha256"] == binding and row["request_count"] == sizes[name],
                f"{name}: instance or request count")
        require(row["fairness_declared"] is bool(declared)
                and type(row["lean_expansion"]) is type(row["ir_binders"]) is int
                and (row["lean_expansion"], row["ir_binders"]) == (expanded, binders),
                f"{name}: fairness")
        require(row["constrained"] is ("constrained" in options), f"{name}: constraints")
        require((row["policy"], row["lean"], row["rust"]) == (policy, lean, rust),
                f"{name}: evidence provenance")
        if policy != "run" or "constrained" in options:
            require(row["closure"] == "unchecked", f"{name}: missing closure evidence")
        elif lean == "machine closure not shown":
            require(row["closure"] == "unestablished", f"{name}: inconclusive closure")
        else:
            require(row["closure"] == "prerequisite_passed", f"{name}: recorded prerequisite")
        for claim, result in row["temporal"].items():
            _, answer, engine = rows[name, claim]
            require((result["lean"], result["rust"]) == (answer, engine), f"{name}: CLI")
            error = answer.removeprefix("unsupported:") if answer.startswith(
                "unsupported:translator:") else None
            expected = "translated" if error is None else "unsupported"
            require((result["translation"], result["error"]) == (expected, error),
                    f"{name}: translation")
            require(result["antecedent"] == "unchecked", f"{name}: missing antecedent evidence")

    fair_only = [r for r in models.values() if r["fairness_declared"] and not r["temporal"]]
    require(Counter(r["closure"] for r in fair_only) == {"unchecked": 18, "prerequisite_passed": 5},
            "fairness without temporal requests")
    counts = document["counts"]
    for field, value in counts.items():
        require(type(value) is int, f"{field} must be an integer")
    require(counts == dict(models=264, requests=557, fair=100, fair_without_temporal=23, fair_without_requests=2,
                           constrained=33, unchecked=172, unestablished=2, demonstrated_failures=0,
                           prerequisite_passed=90, translated=110, unsupported=41,
                           unchecked_antecedents=151), "snapshot totals")
    print("PASS", json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.parse_args()
    check(json.load(sys.stdin))
