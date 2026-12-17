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


def replay(work: Path, identity: str, diagnostic: str) -> bool:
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


def run() -> None:
    cases = inventory(Path("inventory/02gen-crash.tsv"))
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "targets").write_text("\n".join(cases))
        decode = subprocess.run([
            "java", "-Xmx512m", "-cp", ".:fuzz/target/fuzztla.jar",
            "io.github.tlaplus.hardening.workflow.input.Recover", tmp,
        ], capture_output=True, timeout=360)
        if decode.returncode:
            # Never log generated modules or diagnostic text containing model fragments.
            missing = re.search(rb"missing draw in generation [0-9]+", decode.stderr)
            kind = re.search(rb'Exception in thread "main" ([a-zA-Z0-9.$]+)', decode.stderr)
            if kind:
                print("decoder exception", kind[1].decode())
            sys.exit(missing.group().decode() if missing else "decoder failed")
        validate([d.name for d in root.iterdir() if d.is_dir()])
        passed = 0
        for h, diagnostic in cases.items():
            try:
                passed += replay(root / h, h, diagnostic)
            except subprocess.TimeoutExpired:
                print(h, "timeout")
        print(f"{passed}/{len(cases)} matched")
        if passed != len(cases):
            sys.exit(1)


if __name__ == "__main__":
    run()
