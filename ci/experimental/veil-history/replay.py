"""Replay an independent, earlier Veil build against the parser from run 49492483368."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REVISION = "4f8e28acef403f5315d91b584de621e70ebc727f"
GATE_JOB = "repos/joshvera/vrai/actions/jobs/150842470925/logs"
JOB_SHA = "bc886bc9c4b628a3c0f02d3fb9d55af2006d793c1abfdb65719cc73082bea9d7"
# Only these two digests come from the original failure summary.
ORIGINAL_BUILD = "7ad6ffa3c254305bd1b96df886078264013892ee500d302fcd8dbfa8971e9fa2"
ORIGINAL_MATRIX = "39df4e1b8979fd01c0016182d90a108c83252ac91d29a9dc40dcbdf736d1d3da"
OF = "InteropVeil.ofTrans.eq_def"
TO = "InteropVeil.toTrans.eq_def"
REQUIRED = "InteropVeil.lentil_action_eq"  # Also axiom-free in the independent build.


def checked(data: bytes, expected: str) -> bytes:
    if sha256(data).hexdigest() != expected:
        raise ValueError("evidence digest mismatch")
    return data


def historical_inputs(work: Path) -> None:
    def read(name: str) -> bytes:
        return subprocess.check_output(["git", "show", f"{REVISION}:ci/experimental/veil-v2/{name}"])

    index = checked(read("inputs.sha256"), "a121836a451cdae0d10722233e09c426ee61d375dcc5870ad0022899e0ccde8e")
    pins = {Path(path).name: digest for digest, path in map(str.split, index.decode().splitlines())}
    for name in ("gate.py", "hosted.py", "limits.py", "matrix.sh", "roots.txt", "packages.json"):
        (work / name).write_bytes(checked(read(name), pins[name]))


def build_output(path: str) -> bytes:
    raw = Path(path).read_bytes() if path else subprocess.check_output(
        ["gh", "api", "--allow-escape-sequences", GATE_JOB])
    # Entire Lake step, including warnings and footer. Only remove Actions timestamps.
    log = re.sub(rb"(?m)^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{7}Z ", b"", checked(raw, JOB_SHA))
    step = log.partition(b"##[group]Run lake build 2>&1 | tee build.log\n")[2]
    data = step.partition(b"##[endgroup]\n")[2].partition(b"##[group]")[0]
    return checked(data, "1d8eca259479733191fd4b27516bb497f2f19b7ca5105e184bca70df35fdc9c2")


def check_matrix(work: Path, data: bytes) -> None:
    (work / "build.log").write_bytes(data)
    result = subprocess.check_output(["bash", "-eo", "pipefail", "matrix.sh"],
                                     cwd=work, env={"LC_ALL": "C", "PATH": "/usr/bin:/bin"})
    # BSD uniq -c pads to four columns. The original runner used GNU's seven.
    checked(re.sub(rb"(?m)^ *(\d+) ", lambda m: m[1].rjust(7) + b" ", result), ORIGINAL_MATRIX)


def replay(work: Path, data: bytes) -> None:
    historical_inputs(work)
    sys.path.insert(0, str(work))
    import gate
    import hosted

    gate.require(gate.digest(data) != ORIGINAL_BUILD, "expected an independent witness")
    for removed in ((), (OF,), (TO,), (OF, TO), (OF, TO, REQUIRED), (OF, REQUIRED)):
        sample = data
        for name in removed:
            pattern = rb"(?m)^info: InteropVeil\.lean:\d+:\d+: '" + re.escape(name.encode())
            sample, count = re.subn(pattern + rb"' does not depend on any axioms\n", b"", sample)
            gate.require(count == 1, "expected one axiom-free row")
        check_matrix(work, sample)
        difference = sorted({OF, TO}.symmetric_difference(removed))
        try:
            rows = gate.reports(sample, 0, "parent")
        except ValueError as exc:
            gate.require(difference and str(exc) == f"wrong parent roots {difference}",
                         "unexpected parser failure")
            gate.require(hosted.PARSE_STOPS["wrong parent roots "] == "inventory", "stop changed")
        else:
            gate.require(not difference and set(rows) == set(gate.OLD), "unexpected acceptance")
    print("Historical parser rejects the independent Gate build for exactly the two extra equations.")
    print("Only removing both restores the 63 required roots. All six matrices match.")
    print("The original build digest differs. Its precise row difference remains unknown.")


if __name__ == "__main__":
    try:
        with tempfile.TemporaryDirectory() as directory:
            replay(Path(directory), build_output(sys.argv[1]))
    except (OSError, ValueError, subprocess.CalledProcessError):
        sys.exit("Historical replay failed. Check the pinned inputs, job availability and controls.")
