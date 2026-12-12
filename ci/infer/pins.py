"""Frozen pre-NV0 inputs for all three measurement commands."""
import re
import subprocess

SPOCK_COMMIT = "a479346c9a67738c8d30a55178e95256cce05bb3"
SPOCK_VERSION = "0.15.0"
Z3_VERSION = "Z3 version 5.4.2 - 64 bit"
JOBS = 4
COMMON = ["--no-cache", "--workers", "1"]
CHECK = ["--json", "--ignore-expect", *COMMON]
PROVE = ["--json", *COMMON, "--timeout", "5"]
SYMBOLIC = [*CHECK, "--symbolic", "--depth", "1", "--timeout", "5"]
DUMP = [*COMMON, "--no-vacuity", "--dump-smt", "--ignore-expect", "--timeout", "10"]
PROVE_WALL_S = 180
CHECK_WALL_S = 120
TRIAGE_WALL_S = 20
DUMP_WALL_S = 300
NV0_Z3_S = 20


def verify(binary: str) -> None:
    version = subprocess.check_output([binary, "--version"], text=True).strip()
    z3 = subprocess.check_output(["z3", "--version"], text=True).strip()
    print(version, z3, sep="\n", flush=True)
    match = re.fullmatch(r"spock ([\d.]+) \(([a-f0-9]{7,40})\)", version)
    if not match or match[1] != SPOCK_VERSION or not SPOCK_COMMIT.startswith(match[2]):
        raise SystemExit(f"Build spock {SPOCK_VERSION} from clean {SPOCK_COMMIT}")
    if z3 != Z3_VERSION:
        raise SystemExit(f"Expected {Z3_VERSION}")


if __name__ == "__main__":
    print(SPOCK_COMMIT)
