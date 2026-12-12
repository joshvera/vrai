"""Run the experimental F0026 probes against a pinned Git tree."""
import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BASE = "a80f373bcb24e8981b6776a2644d60c52d64260e"
HERE = Path(__file__).resolve().parent
CASES = {
    "constructor": "SROA retained make",
    "unused": "COI retained bump",
    "direct": "entries before second yield",
    "guarded": "entries before second yield",
    "disabled": "disabled branch entered",
    "admission": "expected failed admission",
}
RED_ONLY = {
    "duplicate": "entries before first yield",
    "trailing": "entries after last yield",
}


def mutate(path: Path, old: str, new: str) -> None:
    source = path.read_text()
    if source.count(old) != 1:
        raise ValueError(f"expected one {old!r} in {path}")
    path.write_text(source.replace(old, new))


def build(root: Path, target: Path, red: bool) -> Path:
    subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout",
                    HERE.parents[1], root], check=True)
    subprocess.run(["git", "checkout", "-q", "--detach", BASE], cwd=root, check=True)
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if actual != BASE:
        raise ValueError(f"unexpected checkout {actual}")
    print(f"{root.name} checkout {actual}", flush=True)
    src = root / "spock/crates/spock_engine/src"
    with (src / "lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)]\nmod optimizer_probe;\n")
    probe = src / "optimizer_probe.rs"
    probe.write_bytes((HERE / "probe.rs").read_bytes())
    for name in ("constructor.spock", "unused.spock", "choices.spock"):
        (src / name).write_bytes((HERE / name).read_bytes())
    if red:
        with probe.open("a") as tests:
            tests.write((HERE / "red.rs").read_text())
        # Feed the original sites to both post-pass checks and force cache misses.
        for result in ("flat", "coi"):
            mutate(probe, f"let after = sites(&{result}.program,", "let after = sites(&p,")
        mutate(probe, "run(&p, id, bypass)", "run(&p, id, true)")
        mutate(src / "unused.spock", "x < 255u8", "x <= 255u8")
        # Enter the disabled arm without overflowing or changing its successor.
        mutate(src / "choices.spock", "if self.ok", "if !self.ok")
        mutate(src / "choices.spock", "else { x + 1u8 }", "else { x - 1u8 }")
    command = ["cargo", "+1.97", "test", "--locked", "--offline", "--target-dir",
               target, "-p", "spock_engine", "--lib", "--no-run",
               "--message-format=json-render-diagnostics"]
    output = subprocess.check_output(command, cwd=root / "spock", text=True)
    artifacts = map(json.loads, output.splitlines())
    binary, = (Path(a["executable"]) for a in artifacts if a.get("executable")
               and a["target"]["name"] == "spock_engine" and a["profile"]["test"])
    return binary


def digest(binary: Path) -> str:
    with binary.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_result(result: subprocess.CompletedProcess[str], case: str, reason: str | None) -> None:
    # Parse libtest's single summary and require the exact test and failure.
    lines = result.stdout.splitlines()
    summaries = re.findall(
        r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; .*$",
        result.stdout, re.MULTILINE,
    )
    expected = ("FAILED", "0", "1", "0") if reason else ("ok", "1", "0", "0")
    if (result.returncode != (101 if reason else 0) or summaries != [expected]
            or lines.count(f"test optimizer_probe::{case} ... {expected[0]}") != 1):
        raise RuntimeError(f"unexpected test outcome for {case}")
    if reason and not any(line in (reason, f"assertion `left == right` failed: {reason}")
                          for line in lines):
        raise RuntimeError(f"wrong failure for {case}, expected {reason}")


def verify(work: Path) -> None:
    if not CASES or not RED_ONLY or CASES.keys() & RED_ONLY.keys():
        raise ValueError("empty or overlapping case inventory")
    print(f"base {BASE} scratch {work.parent} Python {sys.version.split()[0]} "
          f"optimize={sys.flags.optimize}", flush=True)
    for tool in (["git"], ["just"], ["cargo", "+1.97"], ["rustc", "+1.97"]):
        subprocess.run([*tool, "--version"], check=True)
    for phase in ("red", "green"):
        red = phase == "red"
        binary = build(work / phase, work.parent / "target", red)
        pin = digest(binary)
        print(f"{phase} SHA-256 {pin}", flush=True)
        cases = CASES | RED_ONLY if red else CASES
        for case, reason in cases.items():
            if digest(binary) != pin:
                raise ValueError(f"binary changed before {case}")
            result = subprocess.run([binary, "--exact", f"optimizer_probe::{case}",
                                     "--nocapture", "--color", "never"], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            print(result.stdout, flush=True)
            print(f"{phase} {case} exit={result.returncode}", flush=True)
            check_result(result, case, reason if red else None)
        print(f"{phase} verified {len(cases)} cases", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("scratch")
    args = parser.parse_args()
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    with TemporaryDirectory(dir="/private/tmp", prefix="contracts-opt.") as fresh:
        scratch = Path(args.scratch or fresh).resolve()
        if (scratch.parent != Path("/private/tmp") or scratch.stat().st_uid != os.getuid()
                or scratch.stat().st_mode & 0o077):
            raise ValueError("expected a private directory under /private/tmp")
        with TemporaryDirectory(dir=scratch) as work:
            verify(Path(work))
