"""Hosted V1. Run the clean candidate before applying M2 alone in scratch."""
from __future__ import annotations

from dataclasses import asdict
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from adapter import drive
from fixtures import FIXTURES
from schedules import Json, require
from verify import equal, matched_answer, replay, verify

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "ci"))
from rule_mutation import BuildError, trial
from rule_sites import Mutant

OUT = Path("results").resolve()
DRIVER = OUT / "driver"
SEARCH = "crates/spock_engine/src/search.rs"
M0 = "b18fba7a1bb736e42f23f5a0e7fe0fd8beeb8b01"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path: Path, value: Json) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def build(work: Path, name: str) -> Path:
    cmd = ["cargo", "+1.97", "test", "--locked", "--no-run", "--lib", "-p", "spock_engine",
           "--features", "keep-bridge", "--message-format=json-render-diagnostics",
           "--config", 'profile.dev.package."*".opt-level=0']
    result = subprocess.run(cmd, cwd=work, text=True, stdout=subprocess.PIPE, timeout=360)
    if result.returncode:
        raise BuildError(f"{name} build exit {result.returncode}")
    (binary,) = [v["executable"] for line in result.stdout.splitlines()
                 if (v := json.loads(line)).get("executable") and v["target"]["name"] == "spock_engine"]
    return Path(shutil.copy2(binary, OUT / name))


def run(binary: Path, panel: str, order: str, repeat: str = "") -> Json:
    label = f"{binary.name}-{panel}-{order}{repeat}"
    folder = OUT / label
    folder.mkdir()
    fixture = OUT / f"{panel}.spock"
    binding = {"sha": os.environ["GITHUB_SHA"], "reference": M0, "panel": panel,
               "order": order, "delivery": "controlled", "backend": "VM",
               "sha256": {p.name: digest(p) for p in (fixture, binary, DRIVER, Path("keep_protocol.spock"))}}
    save(folder / "binding.json", binding)
    bundle = drive(DRIVER, binary, fixture, panel, order, folder)
    save(folder / "evidence.json", bundle)
    verify(bundle, panel, DRIVER, fixture)
    save(folder / "evidence.json", bundle)
    print(label, bundle["drive"]["status"], bundle["projected_differences"], flush=True)
    return bundle


def campaign(work: Path) -> None:
    source = (work / SEARCH).read_text()
    clean = build(work, "clean")
    subprocess.run([clean, "--exact", "search::keep_probe::both_good_rechecks_only_on_replacement"],
                   check=True, timeout=30)
    reports = {}
    for panel, text in FIXTURES.items():
        (OUT / f"{panel}.spock").write_text(text)
        forward = matched_answer(run(clean, panel, "93"))
        reverse = matched_answer(run(clean, panel, "39"))
        equal(forward, reverse, "cross-order publication")
        reports[panel] = forward
    equal(len(reports), 6, "clean panel count")
    save(OUT / "clean.json", reports)

    # Drop a recorded replacement at the barrier after lower_mark succeeded.
    anchor = ".flat_map(|f| std::mem::take(&mut f.kept))"
    equal(source.count(anchor), 1, "unique M2 site")
    offset = source.index(anchor)
    mutant = Mutant("keep.M2", "keep", SEARCH, source[:offset].count("\n") + 1, offset,
                    anchor, anchor + ".take(0)", digest(work / SEARCH))
    save(OUT / "M2.json", asdict(mutant))

    def compare() -> str:
        candidate = build(work, "M2")
        require(digest(clean) != digest(candidate), "identical clean and M2 binary")
        rejected = run(candidate, "BothBad", "93")
        equal(rejected["drive"]["status"], "rejected", "M2 conformance")
        equal(rejected["drive"]["step"], 4, "M2 finish")
        equal(rejected["hand"]["field"], "winner recheck", "M2 raw discrepancy")
        equal(rejected["projected_differences"],
              [f"step[4].batch.result.{field}[0].item.rep: A -> B"
               for field in ("frontier", "witness")], "M2 differences")
        equal(matched_answer(run(candidate, "BothBad", "39")), reports["BothBad"], "M2 reverse control")
        parent, child = rejected["engine"][-2]["problem"]["trace"]
        save(OUT / "M2-edge.json", replay(DRIVER, OUT / "BothBad.spock", True,
             parent["state"], child["state"], "impossible", child["action"], child["args"]))
        again = run(candidate, "BothBad", "93", "-replay")
        equal(again["drive"], rejected["drive"], "M2 drive replay")
        path = OUT / "M2-BothBad-93"
        trace = (path / "trace.jsonl").read_bytes()
        equal((OUT / "M2-BothBad-93-replay/trace.jsonl").read_bytes(), trace, "independent replay")
        return rejected["projected_differences"][0]

    status, detail = trial(work, mutant, compare)
    save(OUT / "v1.json", {"clean": reports, "M2": status, "detail": detail})
    require(status == "killed", f"M2 {status}: {detail}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        candidate = shutil.copytree(ROOT / "spock", Path(scratch) / "spock",
                                    ignore=shutil.ignore_patterns("target"))
        campaign(candidate)
