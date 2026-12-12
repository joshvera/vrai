"""Run the experimental F0026 probes against a pinned Git tree."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BASE = "026b3b7d83910f67043a9cea2dc61aa9182c3b4e"
HERE = Path(__file__).resolve().parent
CASES = {
    "constructor": "SROA retained make",
    "unused": "COI retained bump",
    "direct": "entry at yield 1",
    "guarded": "entry at yield 1",
    "disabled": "disabled branch entered",
    "admission": "expected failed admission",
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
    src = root / "spock/crates/spock_engine/src"
    with (src / "lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)]\nmod optimizer_probe;\n")
    probe = src / "optimizer_probe.rs"
    probe.write_bytes((HERE / "probe.rs").read_bytes())
    for name in ("constructor.spock", "unused.spock", "choices.spock"):
        (src / name).write_bytes((HERE / name).read_bytes())
    if red:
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


def verify(work: Path) -> None:
    print(f"base {BASE}", flush=True)
    for phase in ("red", "green"):
        binary = build(work / phase, work.parent / "target", phase == "red")
        pin = digest(binary)
        print(f"{phase} sha256 {pin}", flush=True)
        if not CASES:
            raise ValueError("empty case inventory")
        for case, reason in CASES.items():
            if digest(binary) != pin:
                raise ValueError(f"binary changed before {case}")
            result = subprocess.run([binary, "--exact", f"optimizer_probe::{case}",
                                     "--nocapture"], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            print(result.stdout, flush=True)
            if phase == "red":
                ok = (result.returncode == 101 and reason in result.stdout
                      and "0 passed; 1 failed" in result.stdout)
            else:
                ok = result.returncode == 0 and "1 passed; 0 failed" in result.stdout
            if not ok:
                raise RuntimeError(f"unexpected {phase} result for {case}")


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
