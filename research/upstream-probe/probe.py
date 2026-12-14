"""Experimental locked upstream CLI baseline for #319."""
import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
P2 = HERE.parent / "upstream-parity"
sys.path.insert(0, str(P2))
from verify import CASES

EXPECTED = {"unchanged": "ok", "disabled_success": "diverges", "mutation": "diverges"}


def parity(log: Path, status: int) -> str:
    labels = (log / "p2.stdout").read_text().splitlines()
    required = [(case, mode) for case in CASES for mode in ("default", "--exact")]
    if len(required) != 26 or len(set(required)) != 26 or len(labels) != 26:
        raise ValueError("incomplete or duplicate P2 cases")
    failed = 0
    for (fixture, mode), line in zip(required, labels, strict=True):
        model = fixture.model
        label = f"{model} {mode}"
        case = log / f"{model}-{mode.removeprefix('--')}"
        code = int((case / "exit").read_text())
        if code < 0:
            raise ValueError(f"{label} terminated by signal {-code}")
        if line.startswith(f"FAIL {label}:"):
            failed += 1
        else:
            expected = 150 if fixture.diagnostic else 12 if fixture.violation else 0
            if line != f"PASS {label}" or code != expected:
                raise ValueError(f"inconsistent result for {label}, exit {code}")
    if status != int(failed > 0):
        raise ValueError(f"P2 exit {status} disagrees with {failed} failures")
    return f"{failed} of 26 P2 differences" if failed else "pass"


def refusal(log: Path, status: int) -> str:
    reports = json.loads((log / "refusal.stdout").read_text())
    if not isinstance(reports, list) or len(reports) != len(EXPECTED):
        raise ValueError("incomplete refusal report")
    seen = set()
    differences = []
    for report in reports:
        name = report["name"]
        expected = EXPECTED[name]
        actual = report["actual"]
        if (name in seen or report["mode"] != "drive" or report["model"] != "single"
                or type(report["seeds_run"]) is not int or report["seeds_run"] != 1
                or report["expected"] != expected
                or actual not in ("diverges", "ok") or report["passed"] is not (actual == expected)):
            raise ValueError(f"unexpected refusal result: {report}")
        seen.add(name)
        wire = (log / f"{name}.jsonl").read_text().splitlines()
        reset, step, quit_op = map(json.loads, wire)
        if (reset["request"]["op"] != "reset" or reset["request"]["seed"] != 0
                or reset["reply"] != {"state": {"tx": []}}
                or step["request"] != {"op": "step", "action": "State::rollback_tx", "args": ["t1"]}
                or step["reply"] != {
                    "outcome": "took" if name == "disabled_success" else "refused",
                    "state": {"tx": ["t1"] if name == "mutation" else []},
                } or quit_op != {"request": {"op": "quit"}}):
            raise ValueError(f"wrong driver exchange for {name}")
        if actual != expected:
            differences.append(f"{name} got {actual}, expected {expected}")
    if status != int(bool(differences)):
        raise ValueError(f"refusal exit {status} disagrees with {differences}")
    return ", ".join(differences) or "pass"


def compare(root: Path) -> int:
    binary = root / "target/release/spock"
    # P2 accepts a single executable path. Create a private launcher in the fresh target.
    recorder = root / "record"
    with os.fdopen(os.open(recorder, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o700), "wb") as out:
        out.write((HERE / "record.py").read_bytes())
    checks = (
        ("p2", P2, ["just", "experimental-verify", str(recorder), "--guards", "--patterns"], parity),
        ("refusal", HERE, [str(binary), "test", "--local", "refusal.spock", "--json", "--seed", "0"], refusal),
    )
    failed = False
    for vm in ("0", "1"):
        log = root / "evidence" / f"vm-{vm}"
        log.mkdir()
        env = dict(os.environ, SPOCK_VM=vm, PROBE_LOG=str(log), PROBE_CLI=str(binary))
        for name, cwd, command, grade in checks:
            (log / f"{name}.command.json").write_text(json.dumps(command))
            try:
                with (
                    (log / f"{name}.stdout").open("wb") as out,
                    (log / f"{name}.stderr").open("wb") as err,
                ):
                    run = subprocess.run(
                        command, cwd=cwd, env=env, stdout=out, stderr=err,
                        timeout=60 if name == "refusal" else 810,
                    )
                (log / f"{name}.exit").write_text(f"{run.returncode}\n")
                result = grade(log, run.returncode)
            except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
                result = f"incomplete evidence: {error}"
            print(f"SPOCK_VM={vm} {name}: {result}", flush=True)
            (log / f"{name}.result").write_text(result + "\n")
            failed |= result != "pass"
    return int(failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("root", type=Path)
    sys.exit(compare(parser.parse_args().root.resolve(strict=True)))
