"""End-to-end proof_only tests for a trusted experimental installation."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from driver import require
from driver_report import report_for
from finite_cases import SPECS, variants
from induction_control import control, later_start, message_controls, parametric_control, table_controls
from signed_cases import fixtures


def expect(actual: object, expected: object) -> None:
    if actual != expected:
        raise ValueError(f"expected {expected!r}, observed {actual!r}")


def contains(text: str, part: str) -> None:
    require(part in text, f"expected {part!r} in {text!r}")


def check(cli: Path, source: Path, model: str, exit_code: int, *options: str,
          strategy: str = "auto") -> dict:
    flag = "--experimental-certify" + ("" if strategy == "auto" else "=" + strategy)
    proc = subprocess.run([cli, "check", source, "--model", model, flag, *options],
                          capture_output=True)
    result = report_for(proc.stdout, proc.returncode, source.name, model, strategy)
    if proc.returncode != exit_code:
        raise RuntimeError(f"{source}/{model}: {proc.returncode}: {result.get('error')}")
    print(source.name, model, result.get("strategy"), result["verdict"], result["wall_ms"], flush=True)
    return result


def filtered_fixture(out: Path, predicate: str) -> Path:
    source = (SPECS / "lost_update.spock").read_text()
    path = out / "filtered.spock"
    path.write_text(source.replace("    fn terminated",
                                  f"    fn admits(self) -> Bool {{ {predicate} }}\n\n    fn terminated")
                    .replace("    deadlock = false;",
                             "    deadlock = false;\n    constraints = [State::admits];"))
    return path


def filtered_cases(cli: Path, out: Path) -> None:
    capped = check(cli, SPECS / "fifo.spock", "three_messages", 15)
    expect(capped["evidence"]["conclusion"]["status"], "inconclusive")
    safe = check(cli, filtered_fixture(out, "self.x == 0"), "one_proc", 0)
    expect(len(safe["artifact"]["evidence"]["closure"]["states"]), 2)
    expect(safe["verification"][0]["phase"], "FilteredVerify")
    expect([m["status"] for m in safe["evidence"]["mandatory"] if m["subject"] == "constraints"],
           ["established"])
    source = filtered_fixture(out, "self.x <= 2")
    failure = check(cli, source, "two_procs", 1)
    expect(failure["evidence"]["claims"][0]["status"], "refuted")
    artifact = failure["artifact"]
    witness = out / "filtered.json"
    witness.write_text(json.dumps(artifact))
    check(cli, source, "two_procs", 1, "--witness", str(witness))
    # This trace still refutes the plain model but ends outside the selected constraint.
    excluded = filtered_fixture(out, "exists p: Proc { self.pc[p] != Done }")
    withheld = check(cli, excluded, "two_procs", 15)
    contains(withheld["evidence"]["conclusion"]["obligation"], "excluded successor")
    original = artifact["surface"]
    artifact["surface"] = json.loads(subprocess.check_output(
        [cli.parent / "proof-only" / "surface_ast_dump", excluded.name], cwd=out))
    witness.write_text(json.dumps(artifact))
    check(cli, excluded, "two_procs", 150, "--witness", str(witness))
    source = filtered_fixture(out, "self.x <= 2")
    artifact["surface"] = original
    del artifact["evidence"]["failure"]["trace"][1]
    witness.write_text(json.dumps(artifact))
    check(cli, source, "two_procs", 150, "--witness", str(witness))
    for predicate, reason in [
        ("self.x > 0", "no admitted initial"),
        ("1 / self.x == 1", "initial constraint fault"),
    ]:
        result = check(cli, filtered_fixture(out, predicate), "two_procs", 15)
        contains(result["evidence"]["conclusion"]["obligation"], reason)


def finite_cases(cli: Path, out: Path) -> None:
    source = SPECS / "lost_update.spock"
    safe = check(cli, source, "one_proc", 0)
    expect(safe["evidence"]["method"], "finite_closure")
    expect(len(safe["artifact"]["evidence"]["closure"]["states"]), 3)
    fail = check(cli, source, "two_procs", 1)
    expect(fail["evidence"]["claims"][0]["status"], "refuted")
    trace = fail["artifact"]["evidence"]["failure"]["trace"]
    expect(len(trace), 5)
    witness = out / "trace.json"
    witness.write_text(json.dumps(fail["artifact"]))
    replay = check(cli, source, "two_procs", 1, "--witness", str(witness))
    expect(replay["strategy"], "replay")
    expect(replay["evidence"]["conclusion"], fail["evidence"]["conclusion"])
    require(replay["invocation"] != fail["invocation"], "invocation reused")
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    del trace[1]
    witness.write_text(json.dumps(fail["artifact"]))
    check(cli, source, "two_procs", 150, "--witness", str(witness))
    witness.write_text(json.dumps(safe["artifact"]))
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    limited = check(cli, source, "one_proc", 15, "--max-distinct", "1")
    expect(limited["evidence"]["conclusion"]["status"], "inconclusive")
    filtered_cases(cli, out)
    variants(out)
    for name, model, why in [
        ("bounds", "three_data", "generated"),
        ("blocked", "one_proc", "deadlock"),
        ("overflow", "one_proc", "stepFault"),
        ("mixed", "one_proc", {"predicateFault": {"slot": 1}}),
    ]:
        result = check(cli, out / f"{name}.spock", model, 1)
        report = result["evidence"]
        expect(report["conclusion"]["failure"], why)
        require(not any(row["status"] == "refuted" for row in report["claims"]),
                "a mandatory violation refuted a user claim")


def family_path(surface: dict, model: str, plan: dict) -> dict:
    # The M7 data use chronological writes and sum tags. Propose full
    # states. The kernel independently checks all starts, edges and slots.
    def tag(path: list) -> dict:
        value = {"flag": {"b": False}}
        for bit in reversed(path):
            value = {"inr" if bit else "inl": {"v": value}}
        return value

    def state(rows: list) -> dict:
        return {"map": {"entries": [[{"atom": {"id": i}}, tag(p)]
                                   for i, p in enumerate(rows)]}}

    size = plan["size"]
    rows = [plan["initial"]] * size
    path = [state(rows)]
    for index, label in plan["writes"]:
        rows[index] = label
        path.append(state(rows))
    reason = dict(invariant=dict(owner="State", member="consistent", occurrence=0, slot=0))
    return dict(surface=surface, selection=model, carrier="RM", size=size,
                evidence=dict(failure=dict(reason=reason, trace=path[::-1])))


def induction_cases(cli: Path, out: Path) -> None:
    lost = SPECS / "lost_update.spock"
    store = SPECS / "key_value_store.spock"
    commit = SPECS / "tcommit.spock"
    fixtures(lost, out)
    aux = out / "aux.spock"
    strengthened = (out / "strong.spock").read_text().replace(
        "[State::no_lost_update, State::phases]",
        "[State::no_lost_update];\n    inductive = [State::phases]")
    aux.write_text(strengthened)
    answer = check(cli, aux, "one_proc", 0)
    expect(answer["strategy"], "inductive")
    expect(answer["artifact"]["subject"]["inductive"], [["State", "phases"]])
    expect(len(answer["evidence"]["claims"]), 1)
    aux.write_text(strengthened.replace("inductive = [State::phases]",
                                        "inductive = [State::terminated]"))
    failed = check(cli, aux, "one_proc", 15)
    contains(failed["evidence"]["conclusion"]["obligation"], "initialization")
    weak = check(cli, lost, "one_proc", 15, strategy="inductive")
    contains(weak["evidence"]["conclusion"]["obligation"], "InductionSafety")
    check(cli, store, "small", 0, strategy="inductive")
    control(store, out / "no_open.spock")
    opened = check(cli, out / "no_open.spock", "small", 15, strategy="inductive")
    contains(opened["evidence"]["conclusion"]["obligation"], "InductionAdvance")
    fixed = check(cli, commit, "three_rms", 0, strategy="inductive")
    expect(fixed["evidence"]["method"], "induction")
    family = check(cli, commit, "three_rms", 0, "--family", "RM")
    expect(family["evidence"]["method"], "parametric_induction")
    expect(family["artifact"]["subject"]["anchor"], 3)
    refused = check(cli, commit, "three_rms", 15, "--family", "Proc")
    expect(refused["evidence"]["conclusion"]["status"], "unsupported")
    parametric_control(commit, out)
    mutant = check(cli, out / "mutant.spock", "three_rms", 15, "--family", "RM")
    contains(mutant["evidence"]["conclusion"]["obligation"], "ParametricStep")
    plan = json.loads((out / "witness.json").read_text())
    path = out / "family.json"
    for source, expected in [(out / "mutant.spock", 1), (commit, 150)]:
        sample = check(cli, source, "three_rms", 1 if expected == 1 else 0, strategy="finite")
        data = family_path(sample["artifact"]["surface"], "three_rms", plan)
        path.write_text(json.dumps(data))
        answer = check(cli, source, "three_rms", expected, "--family", "RM", "--witness", str(path))
        if expected == 1:
            expect(answer["evidence"]["conclusion"]["size"], 2)
            expect(answer["evidence"]["method"], "replay")
        data["size"] = 0
        path.write_text(json.dumps(data))
        check(cli, source, "three_rms", 150, "--family", "RM", "--witness", str(path))


def regressions(cli: Path, out: Path) -> None:
    variants(out)
    for model, source, count in [
        ("three_data", SPECS / "channel.spock", 12),
        ("three_data", SPECS / "asynch_interface.spock", 12),
        ("five", SPECS / "simple.spock", 723),
        ("five", out / "smaller.spock", 51),
        ("three_data", out / "domain.spock", 8),
    ]:
        result = check(cli, source, model, 0)
        expect(len(result["artifact"]["evidence"]["closure"]["states"]), count)
    for model, source, slot in [
        ("three_disks", "hanoi.spock", 1),
        ("three_each", "missionaries_and_cannibals.spock", 0),
    ]:
        result = check(cli, SPECS / source, model, 1)
        expect(result["evidence"]["conclusion"]["slot"], slot)
    cap = check(cli, SPECS / "kvstore.spock", "three_keys", 15)
    contains(cap["evidence"]["conclusion"]["obligation"], "1024")

    fixtures(SPECS / "lost_update.spock", out)
    table_controls(SPECS / "simple.spock", out)
    message_controls(SPECS / "nbacc_ray97.spock", out)
    later_start(SPECS / "asynch_interface.spock", out / "later.spock")
    family = check(cli, out / "later.spock", "three_data", 15, "--family", "RM")
    expect(family["evidence"]["conclusion"]["status"], "unsupported")
    contains(family["evidence"]["conclusion"]["reason"], "sole atom carrier")
    indicator = Path(__file__).resolve().parent / "fixtures" / "indicator.spock"
    for model in ("boolean", "direct", "comparison", "explicit"):
        answer = check(cli, indicator, model, 0, strategy="inductive")
        expect(answer["evidence"]["method"], "induction")
    guarded = indicator.with_name("guarded.spock")
    checked = check(cli, guarded, "guarded", 0, strategy="inductive")
    expect(checked["evidence"]["method"], "induction")
    open_goal = check(cli, guarded, "exposed", 15, strategy="inductive")
    contains(open_goal["evidence"]["conclusion"]["obligation"], "InductionSafety")
    fault = check(cli, guarded, "exposed", 1)
    expect(fault["evidence"]["conclusion"]["status"], "required_violation")
    expect(fault["evidence"]["conclusion"]["failure"], "stepFault")
    expect(len(fault["artifact"]["evidence"]["failure"]["trace"]), 1)
    for model, source in [
        ("three_data", SPECS / "channel.spock"),
        ("five", SPECS / "simple.spock"),
        ("eight", SPECS / "simple_regular.spock"),
        ("two", out / "receipt.spock"),
    ]:
        result = check(cli, source, model, 0, strategy="inductive")
        expect(result["evidence"]["method"], "induction")
    for model, source, phase in [
        ("three_data", "later.spock", "initialization"),
        ("five", "missing.spock", "InductionSafety"),
        ("one_proc", "overflow.spock", "InductionSafety"),
        ("two", "unsent.spock", "InductionAdvance"),
    ]:
        result = check(cli, out / source, model, 15, strategy="inductive")
        contains(result["evidence"]["conclusion"]["obligation"], phase)


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as root:
        finite_cases(Path(sys.argv[1]).resolve(), Path(root))
        induction_cases(Path(sys.argv[1]).resolve(), Path(root))
        regressions(Path(sys.argv[1]).resolve(), Path(root))
