"""F0019. Distinguish whole-value bindings from nested constructor tests."""

import json
from pathlib import Path
import subprocess
import tempfile

from elabdiff import spock_report

PIPELINE = Path("formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path("spock/target/release")
CASES = {
    Path("ci/variant_binder.spock"): {"action_binder", "variant_binder"},
    Path("ci/positional_variant.spock"): {"positional_action", "positional_expr"},
    Path("ci/named_variant.spock"): {"named_action", "named_expr"},
}


def compare(work: Path, spec: Path, expected: set[str]) -> None:
    graph = work / f"{spec.stem}.json"
    data = subprocess.check_output([BIN / "examples/surface_ast_dump", spec])
    graph.write_bytes(data)
    lowered = json.loads(data)["lowered"]
    if lowered != dict.fromkeys(expected):
        raise SystemExit(f"{spec}: expected all of {sorted(expected)} to lower, got {lowered}")
    subprocess.run([BIN / "examples/ir_dump", work, spec], check=True)
    for name in lowered:
        # A wrong branch can still produce exactly one successor.
        ir = work / f"ci_{spec.stem}__{name}.json"
        report = json.loads(subprocess.check_output(
            [PIPELINE, "trirdiff", graph, spec, name, ir, "32", "0", "1"]))
        if report["states"] != 2 or report["truncated"]:
            raise SystemExit(f"{name}: expected both reachable states, got {report}")
        if set(report["predicates"]) != {"accepts", "stays_zero"} or report["skipped"]:
            raise SystemExit(f"{name}: incomplete predicate coverage: {report}")
        if report["mismatched"] or report["inconclusive"]:
            raise SystemExit(f"{name}: Spock IR comparison failed: {report}")

        rust = spock_report(BIN / "spock", ".", str(spec), name, [], 30, {"SPOCK_VM": "1"})
        lean = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
        if not rust or rust["outcome"]["kind"] != "invariant":
            raise SystemExit(f"{name}: expected a Spock invariant violation, got {rust}")
        if lean.get("verdict") != "unsafe":
            raise SystemExit(f"{name}: expected Lean to report unsafe, got {lean}")
        print(name, rust["outcome"], lean, report)


def reject_repeated_field(work: Path) -> None:
    spec = Path("ci/repeated_variant.spock")
    model = "repeated_field"
    reason = "field flag is matched twice"
    data = json.loads(subprocess.check_output([BIN / "examples/surface_ast_dump", spec]))
    if data["lowered"] != {model: reason}:
        raise SystemExit(f"{model}: expected Rust to reject the repeated field, got {data['lowered']}")

    # Lean must find the duplicate even if the exporter reports success.
    data["lowered"][model] = None
    graph = work / f"{spec.stem}.json"
    graph.write_text(json.dumps(data))
    lean = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, model]))
    if lean.get("rejected") != reason:
        raise SystemExit(f"{model}: expected Lean to reject the repeated field, got {lean}")
    print(model, "both checkers rejected", reason)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        reject_repeated_field(Path(tmp))
        for path, models in CASES.items():
            compare(Path(tmp), path, models)
