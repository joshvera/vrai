"""F0019 Result and struct patterns against the corresponding Spock VM profile."""

import json
from pathlib import Path
import subprocess
import tempfile

from elabdiff import spock_report

PIPELINE = Path("formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path("spock/target/release")
EXPERIMENTAL = Path("spock/target/result-patterns/release/spock")
ORDERS = Path("spock/examples/order_pipeline.spock")
STRUCT_LET = "unsupported struct patterns in let bindings"
UNSAFE = {"unchecked_discount", "result_binder", "wrap_value", "wrap_step", "wrap_try", "wrap_struct"}
REFUSED = {
    "missing": "this pattern doesn't say field m; add it or `..`",
    "wrong_error": "`?` cannot convert error type `Bool` to `Int`",
    "wrap_struct": STRUCT_LET,
    "wrap_struct_correct": STRUCT_LET,
    "validated_orders": STRUCT_LET,
    "unchecked_discount": STRUCT_LET,
}


def compare(work: Path) -> None:
    files = [ORDERS, *sorted(Path("ci/result_patterns").glob("*.spock"))]
    seen = set()
    for spec in files:
        data = subprocess.check_output([BIN / "examples/surface_ast_dump", spec])
        graph = work / (spec.stem + ".json")
        graph.write_bytes(data)
        for name, reason in json.loads(data)["lowered"].items():
            if name in seen:
                raise SystemExit(f"{name}: duplicate model")
            seen.add(name)
            if reason != REFUSED.get(name):
                raise SystemExit(f"{name}: unexpected Spock lowering result: {reason}")
            lean = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
            binary = BIN / "spock"
            if reason is not None:
                if lean.get("rejected") != reason:
                    raise SystemExit(f"{name}: expected {reason!r}, got {lean}")
                print(name, "default refusal", reason)
                if reason != STRUCT_LET:
                    continue
                binary = EXPERIMENTAL
                lean = json.loads(subprocess.check_output(
                    [PIPELINE, "verdict", "--experimental-struct-lets", graph, name]))

            rust = spock_report(binary, ".", str(spec), name, [], 30, {"SPOCK_VM": "1"})
            outcome, verdict = ("invariant", "unsafe") if name in UNSAFE else ("ok", "safe")
            if not rust or rust["outcome"]["kind"] != outcome or lean.get("verdict") != verdict:
                raise SystemExit(f"{name}: expected {outcome}/{verdict}, got {rust}, {lean}")
            print(name, rust["outcome"], lean)
            if verdict == "safe":
                if lean["distinct"] != rust["distinct"] or lean["distinct"] <= 1:
                    raise SystemExit(f"{name}: expected matching nontrivial counts: {lean}, {rust}")
                if name == "propagate" and lean["distinct"] != 4:
                    raise SystemExit(f"{name}: expected four states, got {lean}")
    expected = set(REFUSED) | UNSAFE | {"propagate", "wrap_correct", "wrap_try_correct"}
    if seen != expected:
        raise SystemExit(f"Result fixture mismatch: {seen ^ expected}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
