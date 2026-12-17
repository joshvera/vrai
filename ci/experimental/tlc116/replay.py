"""Check the complete #116 inventory and replay only hash-verified inputs on Actions."""
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from controls import HERE, SPOCK, tlc

IDENTITIES = "37bcc00c941c26ada2d8dd6cbf65f69e1918267dc809b8e1e2607a3281edba87"
# Direct PBT targets, indexed by campaign generation. The other 14 depend on parent pools.
DIRECT = {"2218d529": 280, "dd17421f": 758, "e668e5a6": 173}


def validate(ids: list[str]) -> None:
    digest = hashlib.sha256("".join(h + "\n" for h in sorted(ids)).encode()).hexdigest()
    if len(ids) != 17 or len(set(ids)) != 17 or digest != IDENTITIES:
        raise ValueError("wrong recursion inventory")


def inventory(path: Path) -> dict[str, str]:
    with path.open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t")
                if "recursion deeper than 100000" in r["first_diagnostic_line"]]
    ids = [r["entry_hash"] for r in rows]
    validate(ids)
    for bad in (ids[:-1], ids[:-1] + ids[:1]):
        try:
            validate(bad)
        except ValueError:
            continue
        raise ValueError("accepted a missing or duplicate entry")
    if any(r["status_line"] != "Spock exited with status 1" for r in rows):
        raise ValueError("unexpected original wrapper status")
    return {r["entry_hash"]: r["first_diagnostic_line"] for r in rows}


def wrapper(work: Path, directory: str) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        [sys.executable, "-B", HERE / directory / "spock_tlc.py", "FuzzInput.json", "FuzzInput.cfg"],
        cwd=work, env=dict(os.environ, SPOCK=str(SPOCK), SPOCK_CACHE_DIR=str(work / directory / "cache")),
        capture_output=True, timeout=30,
    )


def replay(work: Path, identity: str, diagnostic: str, payload: bytes | None) -> bool:
    args = ["java", "-Xmx512m", "-cp", ".:fuzz/target/fuzztla.jar",
            "io.github.tlaplus.hardening.workflow.input.Recover", str(work), identity]
    if payload is None:
        args.append(str(DIRECT[identity[:8]]))
    decode = subprocess.run(args, input=payload, capture_output=True, timeout=150)
    if decode.returncode:
        print(identity, "decode failed", decode.returncode)
        return False
    if (work / "FuzzInput.cfg").read_text() != "SPECIFICATION Spec\nINVARIANT Inv\n":
        print(identity, "unexpected TLC configuration")
        return False
    oracle = tlc(work)
    overflow = re.search(rb"Overflow when computing -?\d+\^\d+", oracle.stdout) is not None
    before = wrapper(work, "original")
    after = wrapper(work, "fuzz/script/spock")
    limit = before.returncode == 1 and before.stdout.strip() == diagnostic.encode()
    evaluation = after.returncode == 75 and after.stdout.startswith(b"Spock evaluation error:")
    print(identity, f"TLC={oracle.returncode} power_overflow={overflow}",
          f"before={before.returncode} exact_limit={limit}",
          f"after={after.returncode} evaluation={evaluation}", flush=True)
    return oracle.returncode in (75, 76) and overflow and limit and evaluation


def run(inputs: list[bytes] | None = None) -> None:
    cases = inventory(Path("inventory/02gen-crash.tsv"))
    if inputs is None:
        selected = {h: None for h in cases if h[:8] in DIRECT}
        if len(selected) != len(DIRECT):
            sys.exit("missing direct PBT case")
    else:
        ids = [hashlib.sha256(data).hexdigest() for data in inputs]
        validate(ids)
        selected = dict(zip(ids, inputs, strict=True))
    passed = 0
    for h, data in selected.items():
        with TemporaryDirectory() as tmp:
            try:
                passed += replay(Path(tmp), h, cases[h], data)
            except subprocess.TimeoutExpired:
                print(h, "timeout")
    print(f"{passed}/{len(selected)} matched, {len(cases)-len(selected)} outside this replay")
    if passed != len(selected):
        sys.exit(1)


if __name__ == "__main__":
    run()
