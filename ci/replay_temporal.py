"""F0023 experimental replay of the frozen temporal violation cohort."""
from collections.abc import Iterator
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from props import decode, exact, require, unique
from validate_temporal import refutes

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


def export_program(spec: str, model: str) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp).resolve() / "program.json"
        subprocess.run([CLI, "check", spec, "--model", model, "--no-cache", "--ir-json", path],
                       cwd=SPOCK, timeout=60, check=True)
        return decode(path.read_bytes())


def ir_controls(case: dict) -> Iterator[tuple[str, dict, str]]:
    """Synthetic negative witnesses. Use sibling models for changed settings."""
    report = case["report"]
    trace = report["trace"]
    model = case["model"]

    def other(selected: str, prop: str) -> dict:
        program = export_program(case["spec"], selected)
        outcome = dict(kind="property", name=prop)
        return dict(case, model=selected, property=prop, program=program,
                    report=dict(report, model=selected, outcome=outcome, unchecked=[]))

    def path(*steps: dict) -> dict:
        return dict(case, report=dict(report, trace=steps))

    if model == "one_change":
        yield "two changes allowed", other("two_changes", "State::respond_in_time"), "spurious"
        yield "before trigger", path(trace[0]), "spurious"
    elif model == "recovery_not_inevitable":
        yield "illegal closing edge", dict(case, report=dict(report, back_to=1)), "error: illegal closure"
    elif model == "no_rollback":
        yield "both exits reachable", other("recoverable", case["property"]), "spurious"
    elif model == "unfair_parking":
        ordinary = deepcopy(case)
        ordinary["program"]["model"]["fairness"] = []
        yield "park without fairness", ordinary, "spurious"
        yield "false is not phase zero", path(dict(state=dict(phase=False))), "error: unreachable state"
    elif model in ("skip_native", "missing_signoff"):
        signed = dict(state=dict(trace[0]["state"], stage="Signed"))
        yield f"{model} with signature", path(trace[0], signed, *trace[1:]), "spurious"
        yield f"{model} shortcut", path(trace[0], trace[-1]), "error: illegal edge"
    elif model == "revise_ready_native":
        cancel = dict(state=dict(trace[0]["state"], stage="Cancelled"))
        yield "cancel before ready", path(trace[0], cancel), "spurious"
    elif model == "ship_held_native":
        # Repeat Ready under hold via touch. The previous distinct state
        # was unheld, though the immediately preceding state is held.
        yield "held stutter", path(*trace[:-1], trace[-2]), "spurious"
    elif model == "scheduler_can_refuse":
        yield "random retry only", other("fair_coin", case["property"]), "spurious"
    elif model == "may_lose":
        yield "no losing draw", other("retry", case["property"]), "spurious"
        yield "loss still permits a chance", other(model, "State::has_a_chance"), "spurious"
    elif model == "may_park":
        yield "no parking choice", other("retry", case["property"]), "spurious"
        yield "wrong program", dict(case, program=export_program(case["spec"], "retry")), "error: IR identity"


def check_ir(cases: dict, out: Path) -> dict[str, str]:
    results = {}
    with (out / "ir-inputs.jsonl").open("w") as sink:
        for ident, case in cases.items():
            for label, data, want in [(ident, case, "confirmed"), *ir_controls(case)]:
                require(label not in results, f"duplicate IR check {label}")
                print(json.dumps(dict(data, id=label)), file=sink)
                try:
                    result = "confirmed" if refutes(data) else "spurious"
                except ValueError as exc:
                    result = f"error: {exc}"
                require(result == want, f"{label}: expected {want}, got {result}")
                results[label] = result
    require(len(cases) == 13 and len(results) == 30, "missing IR witnesses or controls")
    return results


def main(out: Path) -> None:
    out.mkdir(exist_ok=True)
    inputs = out / "inputs.jsonl"
    # A failed recapture must not leave an earlier run's refutations in place.
    verdicts = out / "validated.jsonl"
    verdicts.write_text("")
    expected = {}
    ir_cases = {}
    requests = {}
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
            request = f"{key} {prop}"
            requests[request] = (spec, model, prop)
            if expected_result != "confirmed":
                ir_cases[request] = dict(spec=spec, model=model, property=prop,
                                         report=case["report"], program=export_program(spec, model))
            for ident, data, result in [(request, case, expected_result), *controls(case)]:
                require(ident not in expected, f"duplicate {ident}")
                expected[ident] = result
                print(json.dumps(dict(data, id=ident)), file=sink)
    require(len(expected) == 29, "missing replay controls")
    validated = check_ir(ir_cases, out)
    replay = subprocess.check_output(["lake", "env", "lean", "--run", "scripts/replay_temporal.lean",
                                      str(inputs.resolve())], cwd="formal/Pipeline", timeout=600)
    actual = unique(map(decode, replay.splitlines()), "replay")
    exact("replay", expected, actual)
    (out / "lean-results.jsonl").write_bytes(replay)
    require(actual == expected, f"Lean replay changed: {actual}")
    actual.update(validated)
    with (out / "results.txt").open("w") as log:
        for ident, result in actual.items():
            route = "IR" if ident in validated else "Lean"
            message = f"{ident} | {route} | {result}"
            print(message, file=log)
            print(message)
    # These are new runs. Never retroactively promote the frozen inventory.
    require(len(actual) == 46, "control identity collision")
    with verdicts.open("w") as sink:
        for ident, (spec, model, prop) in requests.items():
            require(actual[ident] == "confirmed", f"{ident}: unvalidated report")
            print(json.dumps(dict(spec=spec, model=model, property=prop, status="refuted",
                                  replay="IR" if ident in ir_cases else "Lean", id=ident)), file=sink)
    print(f"Confirmed {len(requests)} fresh reports, {len(actual) - len(requests)} controls passed")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
