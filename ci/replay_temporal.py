"""F0023 experimental replay of the frozen temporal violation cohort."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from props import decode, exact, require, unique

SPOCK = Path("spock")
EXPORT = "target/release/examples/ast_dump"
CLI = "target/release/spock"


def capture(spec: str, model: str, prop: str) -> dict:
    graph = decode(subprocess.check_output([EXPORT, "--inventory", spec], cwd=SPOCK, timeout=60))
    ir = unique(((row["model"], row) for row in graph["inventory"]), spec)[model]
    require(graph["entry"] == spec and graph["lowered"][model] is None and
            ir["temporal"].count(prop) == 1, f"{spec} {model}: missing property {prop}")
    run = subprocess.run([CLI, "check", spec, "--model", model, "--json",
                          "--ignore-expect", "--no-cache"], cwd=SPOCK, stdout=subprocess.PIPE,
                         timeout=240)
    require(run.returncode == 13, f"{spec} {model}: exit {run.returncode}")
    report = decode(run.stdout)
    unchecked = report["unchecked"]
    require(isinstance(unchecked, list) and len(unchecked) == len(set(unchecked))
            and set(unchecked) <= set(ir["temporal"]), f"{spec} {model}: bad unchecked list")
    return dict(spec=spec, model=model, property=prop, graph=graph, report=report)


def controls(case: dict) -> list[tuple[str, dict, str]]:
    if case["spec"] == "examples/sensor_trace.spock":
        wrong = deepcopy(case)
        wrong["report"]["trace"][0]["state"]["buffered"] = False
        return [("wrong initial value", wrong, "error: not initial")]
    if case["spec"] == "examples/tide_ferry.spock":
        strong = deepcopy(case)
        strong["report"]["model"] = strong["model"] = "recurring_windows"
        return [("strong fairness", strong, "error: unfair cycle")]
    if case["spec"] != "specs/real_time_hour_clock.spock":
        return []
    report = case["report"]
    crossed = deepcopy(report)
    crossed["outcome"]["name"] = "State::another"
    broken = deepcopy(report)
    broken["trace"][-1]["state"]["t"] += 100
    no_loop = dict(report)
    del no_loop["back_to"]
    return [(label, dict(case, report=changed), expected) for label, changed, expected in [
        ("wrong property", crossed, "error: report identity"),
        ("unchecked", dict(report, unchecked=[case["property"]]), "error: unchecked property"),
        ("illegal transition", broken, "error: illegal edge"),
        ("missing loop", no_loop, "error: missing loop"),
        ("bad index", dict(report, back_to=len(report["trace"])), "error: invalid loop index"),
        ("satisfying stutter", dict(report, trace=report["trace"][:1], back_to=0), "spurious"),
    ]]


def main(out: Path) -> None:
    out.mkdir(exist_ok=True)
    inputs = out / "inputs.jsonl"
    expected = {}
    with inputs.open("w") as sink:
        rows = [line.split(" | ") for line in Path("ci/props_expected.txt").read_text().splitlines()
                if line.endswith(" | unknown:reported violation")]
        require(len(rows) == 21, "temporal violation cohort changed")
        for key, claim, _, lean, _ in rows:
            spec, model = key.split()
            kind, prop = claim.split()
            require(kind == "temporal", key)
            case = capture(spec, model, prop)
            expected_result = ("out of fragment: " + lean.removeprefix("unsupported:")
                               if lean.startswith("unsupported:translator:") else "confirmed")
            for ident, data, result in [(f"{key} {prop}", case, expected_result), *controls(case)]:
                require(ident not in expected, f"duplicate {ident}")
                expected[ident] = result
                print(json.dumps(dict(data, id=ident)), file=sink)
    require(len(expected) == 29, "missing replay controls")
    replay = subprocess.check_output(["lake", "env", "lean", "--run", "scripts/replay_temporal.lean",
                                      str(inputs.resolve())], cwd="formal/Pipeline", timeout=600)
    actual = unique(map(decode, replay.splitlines()), "replay")
    exact("replay", expected, actual)
    with (out / "results.txt").open("w") as log:
        for ident, want in expected.items():
            message = f"{ident} | {actual[ident]}"
            if actual[ident] != want:
                message += f" (expected {want})"
            print(message, file=log)
            print(message)
    require(actual == expected, "temporal replay changed")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
