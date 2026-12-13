"""Build isolated, locked binaries for the F0014 migration comparison."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

BASE = "ee94f371f70268a3602b3efdc0ec319ab429ec07"


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def build(work, side, rev):
    root = work / side
    git("clone", "-q", "--local", "--no-hardlinks", "--no-checkout", ".", root)
    git("-C", root, "checkout", "-q", "--detach", rev)
    if git("-C", root, "rev-parse", "HEAD") != rev:
        raise SystemExit(f"wrong checkout for {side}")
    print(side, rev, flush=True)
    spock = root / "spock"
    shutil.copy(root / "tools/spock/ir_dump.rs", spock / "crates/spock_types/examples/ir_dump.rs")
    log = work / f"{side}.log"
    with log.open("w") as out:
        def cargo(command, *args):
            subprocess.run(["cargo", "+1.97", command, "--locked", "--profile", "gate", "-j5", *args],
                           cwd=spock, check=True, stdout=out, stderr=subprocess.STDOUT)

        cargo("build", "-p", "spock-cli", "--bin", "spock", "-p", "spock_types",
              "--example", "ir_dump", "--example", "ast_dump")
        cargo("test", "-p", "spock_types", "--lib", "effects::cases", "--",
              "--nocapture", "--test-threads=1")
    tests = re.findall(r"\((target/gate/deps/spock_types-[a-f0-9]+)\)", log.read_text())
    if len(tests) != 1:
        raise SystemExit(f"missing test binary in {log}")
    for path in [tests[0], "target/gate/spock", "target/gate/examples/ir_dump", "target/gate/examples/ast_dump"]:
        print("SHA-256", sha256((spock / path).read_bytes()).hexdigest(), spock / path, flush=True)


if __name__ == "__main__":
    os.environ.update(GIT_NO_REPLACE_OBJECTS="1", SPOCK_TWINS="1", CARGO_TERM_COLOR="never")
    for key in ["CARGO_TARGET_DIR", "SPOCK_BLESS"]:
        os.environ.pop(key, None)
    candidate = git("rev-parse", "--verify", "--end-of-options", sys.argv[2] + "^{commit}")
    work = Path(sys.argv[1]).resolve()
    work.mkdir()
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(build, work, side, rev) for side, rev in [("base", BASE), ("head", candidate)]]
        for job in jobs:
            job.result()
