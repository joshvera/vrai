"""Experimental #163 snapshot of F0019 observations, interpreted per F0023."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "ci"))
from props import parse_expectations, require, unique

BASE = "ee94f371f70268a3602b3efdc0ec319ab429ec07"
LEDGER = "ci/props_expected.txt"
CENSUS = "research/translation-gaps/inventory.jsonl"
PINS = {
    LEDGER: "ef53960cb69f8d080d1c8b18b8db90ae18c83a2e6a724b32b4737483f2fad894",
    CENSUS: "5038de39a0da475d965033de74da5ca01caec639a8e0cfd0467351030ee449be",
}


def snapshot(path: str) -> list[str]:
    data = (ROOT / path).read_bytes()
    require(sha256(data).hexdigest() == PINS[path], f"snapshot changed: {path}")
    return data.decode().splitlines()


def closure(policy: str, lean: str, constrained: bool) -> str:
    # Only an actual props run can supply evidence. See propsLine / propsBlocker.
    if constrained or policy != "run":
        return "unchecked"
    if lean == "machine closure not shown":
        return "unestablished"
    if lean in {"ok", "open", "safety not shown"}:
        return "prerequisite_passed"
    raise ValueError(f"unrecognized closure evidence: {lean}")


def report() -> dict:
    ledger = parse_expectations(LEDGER, None, snapshot(LEDGER))
    lines = snapshot(CENSUS)
    census = unique(((r["model"], r) for r in map(json.loads, lines[1:])), CENSUS)
    keys = {(name, claim) for name, row in census.items()
            for claim in ["model", *row["requests"]]}
    require(census and keys == {k for k in ledger if not k[0].startswith("testbed@")},
            "empty or divergent model/request inventory")
    models = {}
    counts = Counter(models=len(census), requests=len(keys) - len(census), demonstrated_failures=0)
    for name, row in census.items():
        settings, lean, rust = ledger[name, "model"]
        policy, _, metadata = settings.partition(" ")
        require(metadata == row["settings"] and row["accepted"] is True
                and "fairness" not in row["ignored"], f"unreconciled fairness: {name}")
        match = re.fullmatch(r"fair=([01])/(\d+)/(\d+)(?: bindings=([0-9a-f]{64}))?( constrained)?",
                             metadata)
        require(match, f"bad settings: {name}")
        declared, expanded, binders, bindings, constraint = match.groups()
        fair = declared == "1"
        constrained = bool(constraint)
        evidence = closure(policy, lean, constrained)
        temporal = {}
        for claim, request in row["requests"].items():
            if not claim.startswith("temporal "):
                continue
            mode, answer, engine = ledger[name, claim]
            require(mode == policy and answer == request["cli"], f"request mismatch: {name} {claim}")
            error = request["error"]
            translation = "unsupported" if error is not None else "translated"
            temporal[claim] = dict(translation=translation, error=error, lean=answer, rust=engine,
                                   antecedent="unchecked")
            counts[translation] += 1
            counts["unchecked_antecedents"] += 1
        counts["fair"] += fair
        counts["fair_without_temporal"] += fair and not temporal
        counts["fair_without_requests"] += fair and not row["requests"]
        counts["constrained"] += constrained
        counts[evidence] += 1
        models[name] = dict(bindings_sha256=bindings, fairness_declared=fair,
                            lean_expansion=int(expanded), ir_binders=int(binders),
                            constrained=constrained, policy=policy, lean=lean, rust=rust,
                            closure=evidence, request_count=len(row["requests"]), temporal=temporal)
    require(counts["unchecked_antecedents"] > 0, "empty temporal inventory")
    return dict(base=BASE, sha256=PINS, counts=counts, models=models)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.parse_args()
    print(json.dumps(report(), sort_keys=True, indent=2))
