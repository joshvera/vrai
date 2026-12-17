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
UNSAFE = {"unchecked_discount", "result_binder"}
REFUSED = {
    "missing": "this pattern doesn't say field m; add it or `..`",
    "wrong_error": "`?` cannot convert error type `Bool` to `Int`",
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
            assert name not in seen, name
            seen.add(name)
            assert reason == REFUSED.get(name), (name, reason)
            lean = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
            if reason is not None:
                assert lean.get("rejected") == reason, (name, lean)
                print(name, "default refusal", reason)
                if spec != ORDERS:
                    continue

            binary = BIN / "spock"
            if spec == ORDERS:
                binary = EXPERIMENTAL
                lean = json.loads(subprocess.check_output(
                    [PIPELINE, "verdict", "--experimental-struct-lets", graph, name]))
            rust = spock_report(binary, ".", str(spec), name, [], 30, {"SPOCK_VM": "1"})
            assert rust, name
            print(name, rust["outcome"], lean)
            if name in UNSAFE:
                assert rust["outcome"]["kind"] == "invariant", rust
                assert lean.get("verdict") == "unsafe", lean
            else:
                assert rust["outcome"]["kind"] == "ok", rust
                assert lean.get("verdict") == "safe", lean
                assert lean["distinct"] == rust["distinct"] > 1, (lean, rust)
                if name == "propagate":
                    assert lean["distinct"] == 4, lean
    assert seen == set(REFUSED) | UNSAFE | {"propagate"}, seen


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
