"""F0019 guarded expressions against Spock's lowerer, IR and VM."""

import json
from pathlib import Path
import subprocess
import tempfile

from elabdiff import spock_report

PIPELINE = Path("formal/Pipeline/.lake/build/bin/pipeline")
BIN = Path("spock/target/release")
SOURCES = Path("ci/match_guards")
REFUSALS = {
    "capture": "every alternative must bind y, with one type",
    "action_guard": "unsupported action match guards",
    "step_guard": "unsupported action match guards",
    "ill_typed": "expected `Bool`, found `Int`",
    "incomplete": "this `match` doesn't cover every value; add an arm or `_`",
}


def compare(work: Path) -> None:
    sources = sorted(SOURCES.glob("*.spock"))
    dump = subprocess.check_output([BIN / "examples/surface_ast_dump", *sources])
    spec = SOURCES / "functions.spock"
    subprocess.run([BIN / "examples/ir_dump", work, spec], check=True)
    seen = set()
    for line in dump.splitlines():
        entry = json.loads(line)
        graph = work / (Path(entry["entry"]).stem + ".json")
        graph.write_bytes(line)
        for name, error in entry["lowered"].items():
            if name in seen:
                raise SystemExit(f"{name}: duplicate model")
            seen.add(name)
            verdict = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
            if error != REFUSALS.get(name):
                raise SystemExit(f"{name}: unexpected Spock lowering result: {error}")
            if error is not None:
                if verdict.get("rejected") != error:
                    raise SystemExit(f"{name}: expected {error!r}, got {verdict}")
                continue

            # Six initial states, one reached division by zero, five successors.
            # The positive model omits the zero input and checks their exact values.
            ir = work / f"ci_match_guards_functions__{name}.json"
            report = json.loads(subprocess.check_output(
                [PIPELINE, "trirdiff", graph, spec, name, ir, "32", "0", "1"]))
            if report["states"] != {"guards": 11, "positive": 10}[name] or report["truncated"]:
                raise SystemExit(f"{name}: incomplete state comparison: {report}")
            if report["skipped"] or set(report["predicates"]) != {"masked", "correct"}:
                raise SystemExit(f"{name}: incomplete predicate comparison: {report}")
            if report["mismatched"] or report["inconclusive"]:
                raise SystemExit(f"{name}: Spock IR comparison failed: {report}")
            print(name, report)
            if name == "positive":
                rust = spock_report(BIN / "spock", ".", str(spec), name, [], 30, {"SPOCK_VM": "1"})
                if not rust or rust["outcome"]["kind"] != "ok" or verdict.get("verdict") != "safe":
                    raise SystemExit(f"{name}: expected safe in both engines, got {rust}, {verdict}")
                if rust["distinct"] != 10 or verdict["distinct"] != 10:
                    raise SystemExit(f"{name}: expected ten states, got {rust}, {verdict}")
    expected = set(REFUSALS) | {"guards", "positive"}
    if seen != expected:
        raise SystemExit(f"Guard fixture mismatch: {seen ^ expected}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
