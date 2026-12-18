"""Bind the public keep checks and hosted evidence to a merged candidate."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from schedules import EXPECTED, OBLIGATIONS, require
from v1 import M0, save
from verify import equal

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "candidate"
PILOT = BASE / "research/vrai-symmetry"
RESULTS = PILOT / "results"
CANDIDATE = "fe7348d005f4c8db5fe1cef3a6aa2bace1b0bb71"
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


def freeze() -> None:
    """Freeze the public candidate. There is no panel or seal input here."""
    summary = json.loads((RESULTS / "v2.json").read_text())
    normalized = RESULTS / "normalized.json"
    equal((summary["sha"], summary["arm"], summary["normalized_sha256"]),
          (CANDIDATE, "clean", sha(normalized)), "clean reference")
    equal((RESULTS / "revision").read_text().strip(), CANDIDATE, "clean revision")
    equal((summary["counts"], summary["seeds"], summary["matrix"]),
          (EXPECTED, 64, 100), "clean coverage")
    equal(summary["obligations"], {str(k): v for k, v in OBLIGATIONS.items()}, "obligations")
    binding = json.loads((RESULTS / "adapter.json").read_text())
    equal((binding["candidate"], binding["sha256"]), (CANDIDATE, sha(PILOT / "adapter.py")),
          "loaded adapter")
    for batch, names in (("dev1", ["M1", "M2", "M3"]), ("dev2", ["M4", "M5", "M6"]),
                         ("history", ["pr55", "c2", "c3", "c4"])):
        rows = json.loads((RESULTS / f"{batch}.json").read_text())["controls"]
        equal([(r["name"], r["status"]) for r in rows], [(n, "killed") for n in names], batch)
        require(all(r["detail"] for r in rows), f"missing {batch} discrepancies")

    run = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    require(f"revision={CANDIDATE} run={run} attempt={attempt} " in
            (RESULTS / "build.log").read_text(), "build identity")
    inventory()
    fixtures = sorted(RESULTS.glob("*.spock"))
    equal(len(fixtures), 20, "generated fixtures")
    save(RESULTS / "provenance.json", {
        "candidate": CANDIDATE, "reference": M0, "controller": os.environ["CONTROLLER"],
        "engine_tree": os.environ["ENGINE_TREE"], "runner": "ubuntu-24.04",
        "memory": "12g", "cache": "none", "run": run,
        "attempt": attempt, "normalized_sha256": sha(normalized),
        "scope": "Public inputs only. Scoring amendment remains a draft. No seal.",
    })
    files = [
        *fixtures, TARGET, TARGET.parent / "common/mod.rs",
        BASE / "spock/crates/spock_engine/src/search.rs",
        BASE / "spock/crates/spock_engine/src/compile.rs",
        *(BASE / "spock/redteam/engine/symmetry_corpus" / f for f in
          ("pr55_partial_reads.spock", "c2_choose_ties.spock", "c3_choose_ties.spock",
           "c4_choose_ties.spock")),
        BASE / "spock/Cargo.lock", BASE / "reference/spock/Cargo.lock",
        BASE / "spock/crates/spock_engine/src/search/keep_bridge.rs",
        BASE / "spock/crates/spock_trace/src/drive.rs",
        BASE / "reference/spock/crates/spock_trace/src/drive.rs",
        BASE / ".github/workflows/vrai-symmetry.yml",
        ROOT / ".github/workflows/vrai-symmetry.yml",
        *(BASE / "ci" / f"{name}.py" for name in
          ("rule_mutation", "rule_sites", "backenddiff", "elabdiff", "walkdiff", "refusals")),
        *(PILOT / f for f in ("adapter.py", "projection.py", "fixtures.py", "drive.rs", "four.py",
                              "v1.py", "v2.py", "matrix.py", "schedules.py", "verify.py", "justfile",
                              "keep_protocol.spock", "PREREGISTRATION.md", "SCORING-DRAFT.md",
                              "test_matrix.py", "test_vocab.py", "test_projection.py")),
        *(HERE / f for f in ("public_controls.py", "public_freeze.py", "justfile")),
        *(RESULTS / f for f in ("clean", "driver", "revision", "binaries.sha256", "normalized.json",
                                "inventory.json", "seeded.json", "v2.json", "build.log", "SHA256SUMS",
                                "comparator", "inventory.txt", "baseline.json", "adapter.json",
                                "dev1.json", "dev2.json", "history.json", "provenance.json")),
    ]
    equal(len(set(files)), len(files), "unique paths")
    lines = [f"# candidate {CANDIDATE} reference {M0}", f"# controller {os.environ['CONTROLLER']}"]
    lines += [f"{sha(p)}  {p.relative_to(ROOT)}" for p in sorted(files)]
    dest = RESULTS / "FROZEN.sha256"
    dest.write_text("\n".join(lines) + "\n")
    subprocess.run(["sha256sum", "--check", "--strict", dest], cwd=ROOT, check=True)
    print(f"FROZEN {sha(dest)} entries={len(files)} candidate={CANDIDATE}")


if __name__ == "__main__":
    freeze()
