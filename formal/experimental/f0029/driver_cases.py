"""End-to-end proof_only tests for a trusted experimental installation."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from finite_cases import SPECS, variants
from induction_control import control, later_start, message_controls, parametric_control, table_controls
from signed_cases import fixtures


def check(cli: Path, source: Path, model: str, exit_code: int, *options: str,
          strategy: str = "auto") -> dict:
    flag = "--experimental-certify" + ("" if strategy == "auto" else "=" + strategy)
    proc = subprocess.run([cli, "check", source, "--model", model, flag, *options],
                          capture_output=True)
    result = json.loads(proc.stdout)
    if proc.returncode != exit_code or result["exit"] != exit_code:
        raise RuntimeError(f"{source}/{model}: {proc.returncode}: {result.get('error')}")
    assert result["policy"] == "proof_only"
    if exit_code == 150:
        assert result["verdict"] == "evidence_failure" and result.get("evidence") is None
    else:
        report = result["evidence"]
        assert report["engine"] == "not_run" and report["policy"] == "proof_only"
        if exit_code in (0, 1):
            assert report["verifier"] == "stock_lean_kernel"
            assert report["receipt"] and result["verification"]
    print(source.name, model, result["strategy"], result["verdict"], result["wall_ms"], flush=True)
    return result


def finite_cases(cli: Path, out: Path) -> None:
    source = SPECS / "lost_update.spock"
    safe = check(cli, source, "one_proc", 0)
    assert safe["evidence"]["method"] == "finite_closure"
    assert len(safe["artifact"]["evidence"]["closure"]["states"]) == 3
    fail = check(cli, source, "two_procs", 1)
    assert fail["evidence"]["claims"][0]["status"] == "refuted"
    trace = fail["artifact"]["evidence"]["failure"]["trace"]
    assert len(trace) == 5
    witness = out / "trace.json"
    witness.write_text(json.dumps(fail["artifact"]))
    replay = check(cli, source, "two_procs", 1, "--witness", str(witness))
    assert replay["strategy"] == "replay"
    assert replay["evidence"]["conclusion"] == fail["evidence"]["conclusion"]
    assert replay["invocation"] != fail["invocation"]
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    del trace[1]
    witness.write_text(json.dumps(fail["artifact"]))
    check(cli, source, "two_procs", 150, "--witness", str(witness))
    witness.write_text(json.dumps(safe["artifact"]))
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    limited = check(cli, source, "one_proc", 15, "--max-distinct", "1")
    assert limited["evidence"]["conclusion"]["status"] == "inconclusive"
    refusal = check(cli, SPECS / "fifo.spock", "three_messages", 15)
    assert refusal["evidence"]["conclusion"]["status"] == "unsupported"
    variants(out)
    for name, model, why in [
        ("bounds", "three_data", "generated"),
        ("blocked", "one_proc", "deadlock"),
        ("overflow", "one_proc", "stepFault"),
        ("mixed", "one_proc", {"predicateFault": {"slot": 1}}),
    ]:
        result = check(cli, out / f"{name}.spock", model, 1)
        report = result["evidence"]
        assert report["conclusion"]["failure"] == why
        assert not any(row["status"] == "refuted" for row in report["claims"])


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
    assert answer["strategy"] == "inductive"
    assert answer["artifact"]["subject"]["inductive"] == [["State", "phases"]]
    assert len(answer["evidence"]["claims"]) == 1
    aux.write_text(strengthened.replace("inductive = [State::phases]",
                                        "inductive = [State::terminated]"))
    failed = check(cli, aux, "one_proc", 15)
    assert "initialization" in failed["evidence"]["conclusion"]["obligation"]
    weak = check(cli, lost, "one_proc", 15, strategy="inductive")
    assert "InductionSafety" in weak["evidence"]["conclusion"]["obligation"]
    check(cli, store, "small", 0, strategy="inductive")
    control(store, out / "no_open.spock")
    opened = check(cli, out / "no_open.spock", "small", 15, strategy="inductive")
    assert "InductionAdvance" in opened["evidence"]["conclusion"]["obligation"]
    fixed = check(cli, commit, "three_rms", 0, strategy="inductive")
    assert fixed["evidence"]["method"] == "induction"
    family = check(cli, commit, "three_rms", 0, "--family", "RM")
    assert family["evidence"]["method"] == "parametric_induction"
    assert family["artifact"]["subject"]["anchor"] == 3
    refused = check(cli, commit, "three_rms", 15, "--family", "Proc")
    assert refused["evidence"]["conclusion"]["status"] == "unsupported"
    parametric_control(commit, out)
    mutant = check(cli, out / "mutant.spock", "three_rms", 15, "--family", "RM")
    assert "ParametricStep" in mutant["evidence"]["conclusion"]["obligation"]
    plan = json.loads((out / "witness.json").read_text())
    path = out / "family.json"
    for source, expected in [(out / "mutant.spock", 1), (commit, 150)]:
        sample = check(cli, source, "three_rms", 1 if expected == 1 else 0, strategy="finite")
        data = family_path(sample["artifact"]["surface"], "three_rms", plan)
        path.write_text(json.dumps(data))
        answer = check(cli, source, "three_rms", expected, "--family", "RM", "--witness", str(path))
        if expected == 1:
            assert answer["evidence"]["conclusion"]["size"] == 2
            assert answer["evidence"]["method"] == "replay"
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
        assert len(result["artifact"]["evidence"]["closure"]["states"]) == count
    for model, source, slot in [
        ("three_disks", "hanoi.spock", 1),
        ("three_each", "missionaries_and_cannibals.spock", 0),
    ]:
        result = check(cli, SPECS / source, model, 1)
        assert result["evidence"]["conclusion"]["slot"] == slot
    cap = check(cli, SPECS / "kvstore.spock", "three_keys", 15)
    assert "1024" in cap["evidence"]["conclusion"]["obligation"]

    fixtures(SPECS / "lost_update.spock", out)
    table_controls(SPECS / "simple.spock", out)
    message_controls(SPECS / "nbacc_ray97.spock", out)
    later_start(SPECS / "asynch_interface.spock", out / "later.spock")
    for model, source in [
        ("three_data", SPECS / "channel.spock"),
        ("five", SPECS / "simple.spock"),
        ("eight", SPECS / "simple_regular.spock"),
        ("two", out / "receipt.spock"),
    ]:
        result = check(cli, source, model, 0, strategy="inductive")
        assert result["evidence"]["method"] == "induction"
    for model, source, phase in [
        ("three_data", "later.spock", "initialization"),
        ("five", "missing.spock", "InductionSafety"),
        ("one_proc", "overflow.spock", "InductionSafety"),
        ("two", "unsent.spock", "InductionAdvance"),
    ]:
        result = check(cli, out / source, model, 15, strategy="inductive")
        assert phase in result["evidence"]["conclusion"]["obligation"]


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as root:
        finite_cases(Path(sys.argv[1]).resolve(), Path(root))
        induction_cases(Path(sys.argv[1]).resolve(), Path(root))
        regressions(Path(sys.argv[1]).resolve(), Path(root))
