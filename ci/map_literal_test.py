"""F0019. Compare literal key collisions, masked errors and ordinary updates."""

import json
from pathlib import Path
import subprocess
import tempfile

from elabdiff import spock_report

PIPELINE = Path("formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path("spock/target/release")
SPEC = Path("ci/map_literal/keys.spock")
CASES = {
    "duplicate_constant": ("error", "unsafe"),
    "duplicate_computed": ("error", "unsafe"),
    "duplicate_tag": ("error", "unsafe"),
    "valid_updates": ("ok", "safe"),
}


def compare(work: Path) -> None:
    graph = work / "keys.json"
    data = subprocess.check_output([BIN / "examples/surface_ast_dump", SPEC])
    graph.write_bytes(data)
    lowered = json.loads(data)["lowered"]
    if lowered != dict.fromkeys(CASES):
        raise SystemExit(f"Expected every map model to lower, got {lowered}")
    subprocess.run([BIN / "examples/ir_dump", work, SPEC], check=True)

    for name, (outcome, verdict) in CASES.items():
        rust = spock_report(BIN / "spock", ".", str(SPEC), name, [], 30, {"SPOCK_VM": "1"})
        if not rust or rust["outcome"]["kind"] != outcome:
            raise SystemExit(f"{name}: expected Spock {outcome}, got {rust}")
        if outcome == "error" and "a map literal with a key twice" not in rust["outcome"]["message"]:
            raise SystemExit(f"{name}: wrong error: {rust['outcome']}")

        # A false predicate also refutes safety. Check for actual evaluation
        # errors against the IR at both states, including the non-collision.
        ir = work / f"ci_map_literal_keys__{name}.json"
        report = json.loads(subprocess.check_output(
            [PIPELINE, "trirdiff", graph, SPEC, name, ir, "32", "0", "1"]))
        if report["states"] != 2 or report["truncated"]:
            raise SystemExit(f"{name}: expected both reachable states, got {report}")
        predicates = {"constant", "computed", "distinct", "masked", "opposite_tags", "repeated_tag"}
        if set(report["predicates"]) != predicates or report["skipped"]:
            raise SystemExit(f"{name}: incomplete predicate comparison: {report}")
        if report["mismatched"] or report["inconclusive"]:
            raise SystemExit(f"{name}: Spock IR comparison failed: {report}")

        lean = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
        if lean.get("verdict") != verdict or lean["ignored"]:
            raise SystemExit(f"{name}: expected Lean {verdict}, got {lean}")
        print(name, rust["outcome"], lean, report)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
