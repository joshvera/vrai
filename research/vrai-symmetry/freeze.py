"""Build the public V3 freeze from two completed hosted artifacts and pinned trees."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from evaluation import CANDIDATE, REFERENCE
from schedules import require
from v1 import M0, save
from verify import equal

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "candidate"
PILOT = BASE / "research/vrai-symmetry"
RESULTS = PILOT / "results"
ORIGINAL = "06414217baf8801a062ef88c47fbabb4ea87b4a7ed8137c5a13bde07d6b66e3d"
PORT = "1d359b6d6a0e8da54186bf2570a23c8df0635789622ac2cb67ca2ade3a458324"
TARGET = BASE / "spock/crates/spock_engine/tests/symmetry.rs"
COMMAND = ["cargo", "+1.97", "test", "--locked", "-p", "spock_engine", "--test", "symmetry",
           "--config", 'profile.dev.package."*".opt-level=0']


def sha(path: Path) -> str:
    require(path.is_file() and path.stat().st_size > 0 and not path.is_symlink(), str(path))
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory() -> None:
    # Build after trial() restores the final history span. Use the default
    # feature set, not the keep-bridge lib test binary.
    proc = subprocess.run([*COMMAND, "--no-run", "--message-format=json-render-diagnostics"],
                          cwd=BASE / "spock", stdout=subprocess.PIPE, text=True, check=True)
    (exe,) = [v["executable"] for line in proc.stdout.splitlines()
              if (v := json.loads(line)).get("executable") and v["target"]["name"] == "symmetry"]
    shutil.copy2(exe, RESULTS / "comparator")
    listing = subprocess.check_output([exe, "--list"], text=True)
    names = re.findall(r"^(.+): test$", listing, re.M)
    verify_names(names)
    (RESULTS / "inventory.txt").write_text(listing)
    save(RESULTS / "baseline.json", {
        "candidate": CANDIDATE, "source": sha(TARGET), "tests": names, "command": COMMAND,
        "cwd": "spock", "features": "default", "filters": [], "harness_threads": "default",
        "environment": {k: os.getenv(k) for k in ("CARGO_PROFILE_TEST_DEBUG", "CARGO_PROFILE_DEV_DEBUG",
                                                   "SPOCK_VM", "RUST_TEST_THREADS")},
        "races": {"max_distinct": 100000, "one_worker_reference": 1,
                  "workers": [2, 4, 8, 12], "repetitions": 3, "progress": False},
        "executable": sha(RESULTS / "comparator")})


def verify_names(names: list[str]) -> None:
    source = re.findall(r"^#\[test\]\s+fn (\w+)\(", TARGET.read_text(), re.M)
    equal(len(set(source)), 16, "candidate comparator test count")
    equal(sorted(names), sorted(source), "entire comparator")


def artifact_hashes(folder: Path, index: str, paths: list[Path]) -> None:
    records = (folder / index).read_text().splitlines()
    for path in paths:
        record = sha(path) + "  ./" + str(path.relative_to(folder))
        equal(records.count(record), 1, f"artifact identity {path.name}")


def freeze() -> None:
    clean = ROOT / "clean-evidence"
    history = ROOT / "history-evidence"
    runs = [os.environ["SOURCE_RUN"], os.environ["HISTORY_RUN"]]
    require(all(re.fullmatch("[1-9][0-9]*", r) for r in runs) and len(set(runs)) == 2, "source IDs")
    summary = json.loads((clean / "v2.json").read_text())
    equal((summary["sha"], summary["arm"], summary["normalized_sha256"]),
          (CANDIDATE, "clean", REFERENCE), "accepted clean reference")
    equal(sha(clean / "normalized.json"), REFERENCE, "normalized artifact")
    equal((clean / "revision").read_text().strip(), CANDIDATE, "clean revision")
    for folder, run in zip((clean, history), runs, strict=True):
        require(f"revision={CANDIDATE} run={run} attempt=1 " in (folder / "build.log").read_text(),
                "source workflow identity")
    equal(json.loads((history / "adapter.json").read_text())["sha256"], sha(PILOT / "adapter.py"),
          "history loaded candidate adapter")
    controls = json.loads((history / "history.json").read_text())["controls"]
    equal([(r["name"], r["status"]) for r in controls],
          [(n, "killed") for n in ("pr55", "c2", "c3", "c4")], "history controls")
    settings = json.loads((history / "baseline.json").read_text())
    verify_names(settings["tests"])
    equal(settings["tests"], re.findall(r"^(.+): test$", (history / "inventory.txt").read_text(), re.M),
          "listed test names")
    equal((settings["source"], settings["command"], settings["candidate"], settings["executable"]),
          (sha(TARGET), COMMAND, CANDIDATE, sha(history / "comparator")), "comparator binding")
    equal((history / "control-sources.sha256").read_text().splitlines(),
          [f"{sha(HERE / f)}  {f}" for f in ("faults.py", "drive.rs")], "history scorer")
    fixtures = sorted(clean.glob("*.spock"))
    equal(len(fixtures), 20, "generated fixtures")
    a = [clean / f for f in ("clean", "driver", "revision", "binaries.sha256", "normalized.json",
                            "inventory.json", "seeded.json", "v2.json", "build.log")] + fixtures
    b = [history / f for f in ("clean", "driver", "comparator", "adapter.json", "inventory.txt",
                                "baseline.json", "build.log", "history.json", "control-sources.sha256")]
    artifact_hashes(clean, "SHA256SUMS", a)
    artifact_hashes(history, "V3SUMS", b)
    files = [*a, *b, clean / "SHA256SUMS", history / "V3SUMS", TARGET,
             BASE / "spock/Cargo.lock", BASE / "reference/spock/Cargo.lock",
             BASE / "spock/crates/spock_engine/src/search/keep_bridge.rs",
             BASE / "ci/rule_mutation.py", BASE / "ci/rule_sites.py",
             ROOT / ".github/workflows/vrai-symmetry.yml",
             *(PILOT / f for f in ("adapter.py", "fixtures.py", "drive.rs", "four.py", "v1.py",
                                   "v2.py", "matrix.py", "schedules.py", "verify.py", "justfile",
                                   "keep_protocol.spock", "PREREGISTRATION.md", "test_matrix.py")),
             *(HERE / f for f in ("drive.rs", "faults.py", "evaluation.py", "freeze.py",
                                  "timing.py", "justfile", "V3-PLAN.md"))]
    save(RESULTS / "provenance.json", {"candidate": CANDIDATE, "reference": M0,
         "controller": os.environ["CONTROLLER"], "clean_run": runs[0], "history_run": runs[1],
         "original_sha256": ORIGINAL, "recorded_port_sha256": PORT,
         "runner": "ubuntu-24.04", "memory": "12g", "cache": "none"})
    files.append(RESULTS / "provenance.json")
    # Commitments are public hash values only. Neither is a local input.
    lines = [f"# original SHA256 {ORIGINAL}", f"# recorded port SHA256 {PORT}",
             f"# candidate {CANDIDATE} reference {M0}"]
    lines += [f"{sha(p)}  {p.relative_to(ROOT)}" for p in sorted(files)]
    dest = RESULTS / "FROZEN.sha256"
    dest.write_text("\n".join(lines) + "\n")
    subprocess.run(["sha256sum", "--check", dest], cwd=ROOT, check=True)


if __name__ == "__main__":
    {"inventory": inventory, "freeze": freeze}[sys.argv[1]]()
