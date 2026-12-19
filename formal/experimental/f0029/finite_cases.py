"""Regression inputs for the experimental finite driver, separate from the driver."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys

SPECS = Path(__file__).resolve().parents[3] / "spock" / "specs"


def variants(out: Path) -> None:
    def edit(original: str, name: str, old: str, new: str) -> None:
        text = (SPECS / (original + ".spock")).read_text()
        if text.count(old) != 1:
            raise ValueError(f"expected one edit site for {name}")
        (out / (name + ".spock")).write_text(text.replace(old, new))

    edit("simple", "smaller", "const N = 5;", "const N = 3;")
    edit("simple", "assumption", "const N = 5;", "const N = 0;")
    edit("asynch_interface", "domain", "{d1, d2, d3}", "{d1, d2}")
    edit("asynch_interface", "bounds", "rdy: 1 - self.rdy", "rdy: 2")
    terminal = (SPECS / "lost_update.spock").read_text()
    if terminal.count("deadlock = false;") != 2:
        raise ValueError("expected two deadlock switches")
    (out / "blocked.spock").write_text(terminal.replace("deadlock = false;", "deadlock = true;"))
    edit("lost_update", "overflow", "x: 0,", "x: 9223372036854775807,")
    edit("lost_update", "fault", "self.x == self.pc.len()", "self.x + 9223372036854775807 == 0")
    both = (out / "fault.spock").read_text().replace(
        "all p: Proc { self.pc[p] == Done } ==> self.x", "1"
    ).replace("[State::no_lost_update]", "[State::terminated, State::no_lost_update]")
    (out / "mixed.spock").write_text(both)


def corruptions(out: Path) -> None:
    def read(case: str) -> dict:
        return json.loads((out / case / "candidate.json").read_text())

    def save(case: str, artifact: dict) -> None:
        (out / (case + ".json")).write_text(json.dumps(artifact))

    artifact = read("one")
    artifact["evidence"]["closure"]["states"].pop()
    save("drop", artifact)
    artifact = read("two")
    artifact["evidence"]["failure"]["trace"].pop(1)
    save("skip", artifact)
    for key, value in (("member", "terminated"), ("occurrence", 1), ("slot", 1)):
        artifact = read("two")
        artifact["evidence"]["failure"]["reason"]["invariant"][key] = value
        save(key, artifact)
    artifact = read("two")
    artifact["evidence"]["failure"]["reason"] = "stepFault"
    save("wrongFault", artifact)
    artifact = read("error")
    artifact["evidence"]["failure"]["reason"] = read("two")["evidence"]["failure"]["reason"]
    save("falseProperty", artifact)
    artifact = read("one")
    artifact["surface"] = read("commit")["surface"]
    save("wrongAST", artifact)
    artifact = read("mixed")
    artifact["evidence"]["failure"]["reason"] = read("two")["evidence"]["failure"]["reason"]
    artifact["evidence"]["failure"]["reason"]["invariant"]["member"] = "terminated"
    save("suppressFault", artifact)


@dataclass(frozen=True)
class Case:
    key: str
    source: Path
    model: str
    expect: dict
    limit: int = 1024
    recheck: str = ""

    def check(self, folder: Path, status: int) -> None:
        actual = json.loads((folder / "result.json").read_text())
        rejected = "log" in self.expect
        certified = self.expect["outcome"].startswith("certified ")
        if certified:
            actual_scope = {"entry": self.source.name, "selection": self.model, "scope": "finite safety"}
            if not actual_scope.items() <= actual.items():
                raise AssertionError(f"{self.key}: unexpected input or claim scope {actual}")
        if (not self.expect.items() <= actual.items() or rejected != (status != 0)
                or (folder / "claim.json").exists() != certified):
            raise AssertionError(f"{self.key}: exit {status}, {actual}, expected {self.expect}")
        if rejected:
            log = (folder / "FiniteVerify.log").read_text()
            stats = json.loads(log.strip().splitlines()[-1])
            if stats["exit"] != 1 or stats["stop_reason"] is not None:
                raise AssertionError(f"{self.key}: missing a normal checker rejection")
        if bool(self.recheck) == (folder / "FiniteGenerate.log").exists():
            raise AssertionError(f"{self.key}: incorrect search/recheck separation")


def safe(states: int, generated: int, *names: str, deadlock: bool = True) -> dict:
    return dict(outcome="certified safe", entries=states, generated=generated,
                invariants=[["State", name] for name in names], deadlock=deadlock)


def bad(states: int, why: str | dict) -> dict:
    return dict(outcome="certified violation", traceStates=states, failure=why)


def named(states: int, member: str, slot: int = 0) -> dict:
    return bad(states, dict(invariant=dict(member=member, owner="State", occurrence=0, slot=slot)))


def cases(out: Path) -> list[Case]:
    lost = SPECS / "lost_update.spock"
    interface = SPECS / "asynch_interface.spock"
    one = safe(3, 0, "no_lost_update", deadlock=False)
    two = named(5, "no_lost_update")
    return [
        Case("one", lost, "one_proc", one),
        Case("commit", SPECS / "tcommit.spock", "three_rms", safe(34, 0, "consistent", deadlock=False)),
        Case("async", interface, "three_data", safe(12, 1)),
        Case("chan", SPECS / "channel.spock", "three_data", safe(12, 1)),
        Case("simple", SPECS / "simple.spock", "five", safe(723, 1, "p_correct", "inv")),
        Case("two", lost, "two_procs", two),
        Case("hanoi", SPECS / "hanoi.spock", "three_disks", named(8, "not_solved", 1)),
        Case("river", SPECS / "missionaries_and_cannibals.spock", "three_each", named(12, "solution")),
        Case("N3", out / "smaller.spock", "five", safe(51, 1, "p_correct", "inv")),
        Case("domain2", out / "domain.spock", "three_data", safe(8, 1)),
        Case("badBound", out / "bounds.spock", "three_data", bad(2, "generated")),
        Case("dead", out / "blocked.spock", "one_proc", bad(3, "deadlock")),
        Case("error", out / "overflow.spock", "one_proc", bad(2, "stepFault")),
        Case("predicate", out / "fault.spock", "one_proc", bad(3, dict(predicateFault=dict(slot=0)))),
        Case("mixed", out / "mixed.spock", "one_proc", bad(1, dict(predicateFault=dict(slot=1)))),
        Case("falseAssumption", out / "assumption.spock", "five",
             dict(outcome="inconclusive", reason="load: F0029.Machine.Load.rejected 0")),
        Case("unsupported", SPECS / "fifo.spock", "three_messages",
             dict(outcome="unsupported", reason="model frame or policy")),
        Case("limit", lost, "one_proc", dict(outcome="inconclusive", reason="more than 1 states"), 1),
        Case("initlimit", interface, "three_data",
             dict(outcome="inconclusive", reason="initial frontier exceeds 1 states"), 1),
        Case("checkSafe", lost, "one_proc", one, recheck="one/candidate.json"),
        Case("checkTrace", lost, "two_procs", two, recheck="two/candidate.json"),
    ]


def damaged(out: Path) -> list[Case]:
    lost = SPECS / "lost_update.spock"
    invalid = dict(outcome="inconclusive", reason="kernel did not verify candidate", log="FiniteVerify.log")
    mismatch = dict(invalid, reason="malformed artifact or wrong input")
    return [
        Case("drop", lost, "one_proc", invalid, recheck="drop.json"),
        *(Case(k, lost, "two_procs", invalid, recheck=k + ".json")
          for k in ("skip", "member", "slot", "occurrence", "wrongFault")),
        Case("falseProperty", out / "overflow.spock", "one_proc", invalid, recheck="falseProperty.json"),
        Case("suppressFault", out / "mixed.spock", "one_proc", invalid, recheck="suppressFault.json"),
        Case("swapped", lost, "two_procs", mismatch, recheck="one/candidate.json"),
        Case("wrongAST", lost, "one_proc", mismatch, recheck="wrongAST.json"),
    ]


def main(runner: str, modules: str, dump: str, out: Path) -> None:
    out.mkdir()
    variants(out)

    def run(case: Case) -> None:
        folder = out / case.key
        result = subprocess.run([
            "just", "experimental-certified", runner, modules, dump, case.source,
            case.model, folder, str(case.limit), str(out / case.recheck) if case.recheck else "",
        ], check=False)
        case.check(folder, result.returncode)
        if case.expect.get("reason") == "kernel did not verify candidate":
            subprocess.run(["just", "experimental-rejection", runner, modules, folder], check=True)

    for case in cases(out):
        run(case)
    corruptions(out)
    for case in damaged(out):
        run(case)


if __name__ == "__main__":
    main(*sys.argv[1:4], Path(sys.argv[4]))
