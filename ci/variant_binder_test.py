"""F0019. A later constructor must not bypass an earlier whole-value binding."""

import json
from pathlib import Path
import subprocess
import tempfile

from elabdiff import spock_report

PIPELINE = Path("formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path("spock/target/release")
SPEC = Path("ci/variant_binder.spock")


def compare(work: Path) -> None:
    graph = work / "variant.json"
    data = subprocess.check_output([BIN / "examples/surface_ast_dump", SPEC])
    graph.write_bytes(data)
    lowered = json.loads(data)["lowered"]
    assert lowered == {"action_binder": None, "variant_binder": None}, lowered
    subprocess.run([BIN / "examples/ir_dump", work, SPEC], check=True)
    for name in lowered:
        # A wrong branch can still produce exactly one successor.
        ir = work / f"ci_variant_binder__{name}.json"
        report = json.loads(subprocess.check_output(
            [PIPELINE, "trirdiff", graph, SPEC, name, ir, "32", "0", "1"]))
        assert report["states"] == 2 and not report["truncated"], report
        assert set(report["predicates"]) == {"accepts", "stays_zero"}, report
        assert not report["skipped"], report
        assert report["mismatched"] == report["inconclusive"] == 0, report

        rust = spock_report(BIN / "spock", ".", str(SPEC), name, [], 30, {"SPOCK_VM": "1"})
        lean = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
        assert rust and rust["outcome"]["kind"] == "invariant", rust
        assert lean.get("verdict") == "unsafe", lean
        print(name, rust["outcome"], lean, report)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
