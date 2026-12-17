"""Exercise the same end-to-end regression on both sides of the proposed fork patch."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SPOCK = HERE / "engine/target/debug/spock"
TLC = HERE / "fuzz/target/tla2tools.jar"


def tlc(work: Path) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run([
        "java", "-XX:ActiveProcessorCount=1", "-XX:TieredStopAtLevel=1", "-Xmx512m",
        "-XX:+ExitOnOutOfMemoryError", "-cp", f"{TLC}:{HERE}/fuzz/target/fuzztla.jar:{HERE}",
        "io.github.tlaplus.hardening.workflow.tlc.Oracle", "-workers", "1", "-deadlock",
        "-fp", "61", "-seed", "-5623430450950767257", "-noGenerateSpecTE",
        "-metadir", "meta", "-config", "FuzzInput", "FuzzInput"
    ], cwd=work, capture_output=True, timeout=30)


def check_tlc(inv: str, code: int, outcome: bytes) -> None:
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "FuzzInput.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        (work / "FuzzInput.tla").write_text(
            "---- MODULE FuzzInput ----\nEXTENDS Integers\nVARIABLE step\n"
            "Init == step = 0\nNext == UNCHANGED step\n"
            f"Inv == {inv}\n====\n"
        )
        run = tlc(work)
        print("TLC", inv, run.returncode, flush=True)
        if run.returncode != code or outcome not in run.stdout:
            sys.exit(run.stdout + run.stderr)


def check_spock(directory: str, *, fixed: bool) -> None:
    with TemporaryDirectory() as cache:
        run = subprocess.run(
            [sys.executable, "-B", f"{directory}/tests/test_spock.py", "-v"],
            env=dict(os.environ, SPOCK=str(SPOCK), SPOCK_CACHE_DIR=cache),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180,
        )
    print(run.stdout, flush=True)
    if "Ran 2 tests" not in run.stdout or "skipped" in run.stdout:
        sys.exit("missing end-to-end coverage")
    if fixed:
        if run.returncode or not run.stdout.rstrip().endswith("OK"):
            sys.exit("patched translator failed")
    elif run.returncode != 1 or "pow_deep" not in run.stdout or not all(marker in run.stdout for marker in (
        "1 != 75", "status 150: error limit:",
        "recursion deeper than 100000", "FAILED (failures=1)",
    )):
        sys.exit("did not reproduce the single expected recursion failure")


if __name__ == "__main__":
    check_spock("original", fixed=False)
    check_spock("fuzz/script/spock", fixed=True)
    check_tlc("step = 0", 0, b"No error has been found")
    check_tlc("step = 1", 12, b"Invariant Inv is violated")
    check_tlc("2^100001 = 0", 75, b"Overflow when computing 2^100001")
    check_tlc("2^31 = 0", 75, b"Overflow when computing 2^31")
    check_tlc("(-2)^31 = (-2147483647 - 1)", 0, b"No error has been found")
