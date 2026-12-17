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
            assert name not in seen, name
            seen.add(name)
            verdict = json.loads(subprocess.check_output([PIPELINE, "verdict", graph, name]))
            assert error == REFUSALS.get(name), (name, error)
            if error is not None:
                assert verdict.get("rejected") == error, (name, verdict)
                continue

            # Six initial states, one reached division by zero, five successors.
            # The positive model omits the zero input and checks their exact values.
            ir = work / f"ci_match_guards_functions__{name}.json"
            report = json.loads(subprocess.check_output(
                [PIPELINE, "trirdiff", graph, spec, name, ir, "32", "0", "1"]))
            assert report["states"] == {"guards": 11, "positive": 10}[name], report
            assert not report["truncated"] and not report["skipped"], report
            assert report["mismatched"] == report["inconclusive"] == 0, report
            assert set(report["predicates"]) == {"masked", "correct"}, report
            print(name, report)
            if name == "positive":
                rust = spock_report(BIN / "spock", ".", str(spec), name, [], 30, {"SPOCK_VM": "1"})
                assert rust and rust["outcome"]["kind"] == "ok", rust
                assert verdict["verdict"] == "safe", verdict
                assert rust["distinct"] == verdict["distinct"] == 10, (rust, verdict)
    assert seen == set(REFUSALS) | {"guards", "positive"}, seen


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
