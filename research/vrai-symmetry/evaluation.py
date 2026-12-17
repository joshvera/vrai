"""Verify the public V3 archive and active inputs before loading the frozen scorer.

The scorer itself is one of the 68 reviewed files. Run its original bytes
from the archive, never a second editable copy from the trial checkout.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

CANDIDATE = "f0207aa42deab92288467ddf76d595a1f44676e1"
REFERENCE = "b9711caf3367e047361e35808158530706270708de4ec2a133f1d00808ff1cac"
MANIFEST = "0eca2ce0bc405ee5471ebee1fa472c1790ff2283fafeaa60d34cf06790ef811d"
HERE = Path(__file__).resolve().parent
PILOT = "candidate/research/vrai-symmetry"
# Transitive imports of the pinned v1 -> rule_mutation build helpers.
# These four modules are not scoring inputs in the original manifest.
CI_IMPORTS = {
    "backenddiff": "2e5b198b9b7fcb0fd53c9abf9a3296dbe484e4ab51acd5cc565c7c3a7924d455",
    "elabdiff": "6ff9267dad978202153e604d5f7c0b8d7d8b045be804fb4f022adade5c0c76f4",
    "walkdiff": "9a5ec6315bf421d88ad3aef951763562bc8aa7e0a8afa38d42aa3c4b82784a96",
    "refusals": "09ff8573bb33bb269731ed710b43a39960f2262135eacb3fdda07deca2481991",
}


def check(path: Path, expected: str, label: str) -> None:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or linked input: {label}")
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"digest mismatch: {label} (expected {expected}, got {actual})")


def archive(root: Path) -> dict[str, str]:
    # Authenticate the exact bytes before using any paths from the index.
    raw = (HERE / "FROZEN.sha256").read_bytes()
    if hashlib.sha256(raw).hexdigest() != MANIFEST:
        raise ValueError("unreviewed FROZEN.sha256")
    records = {}
    for line in raw.decode().splitlines():
        if line.startswith("#"):
            continue
        digest, name = line.split("  ", 1)
        if name in records or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError(f"invalid freeze entry: {name}")
        records[name] = digest
    if len(records) != 68 or records["clean-evidence/normalized.json"] != REFERENCE:
        raise ValueError("incomplete or inconsistent freeze")
    for name, digest in records.items():
        check(root / name, digest, name)
    return records


def stage_modules(root: Path, stage: Path, records: dict[str, str]) -> Path:
    # Import only the authenticated source files, without ambient packages,
    # shadow modules, cached bytecode or the patched engine source tree.
    sources = {name: digest for name, digest in records.items()
               if name.endswith(".py") and name.startswith("candidate/")}
    sources.update({f"candidate/ci/{k}.py": v for k, v in CI_IMPORTS.items()})
    scorer = "research/vrai-symmetry/evaluation.py"
    sources[scorer] = records[scorer]
    for name, digest in sources.items():
        dest = stage / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((root / name).read_bytes())
        check(dest, digest, name)
    return stage / scorer


def evaluate(reference: Path, *, check_only: bool = False) -> None:
    if os.environ.get("GITHUB_SHA") != CANDIDATE:
        raise ValueError("unexpected candidate revision")
    root = reference.absolute().parent.parent
    records = archive(root)
    out = Path("results").resolve()
    # A history binary is not interchangeable with a clean binary, even
    # though both are in the same manifest. Only the engine can be patched.
    check(reference, records["clean-evidence/normalized.json"], "clean-evidence/normalized.json")
    check(out / "driver", records["clean-evidence/driver"], "clean-evidence/driver")
    check(Path("keep_protocol.spock"), records[f"{PILOT}/keep_protocol.spock"], "keep_protocol.spock")
    if "KEEP_TRIAL_SHA256" in os.environ:
        if os.getenv("KEEP_REPOSITORY_VISIBILITY") != "private" or not os.getenv("GITHUB_REPOSITORY") \
                or os.environ["GITHUB_REPOSITORY"] == "vrai-lang/vrai":
            raise ValueError("trial digest permitted only in the private evaluator")
        check(out / "clean", os.environ["KEEP_TRIAL_SHA256"], "trial engine")
    else:
        check(out / "clean", records["clean-evidence/clean"], "clean")

    with tempfile.TemporaryDirectory() as scratch:
        stage = Path(scratch)
        scorer = stage_modules(root, stage, records)
        sys.path.insert(0, str(stage / PILOT))
        frozen = runpy.run_path(str(scorer))
        for name in ("adapter", "fixtures", "four", "matrix", "schedules", "v1", "v2", "verify"):
            if Path(sys.modules[name].__file__) != stage / PILOT / f"{name}.py":
                raise ValueError(f"unexpected scoring module: {name}")
        if frozen["DRIVER"] != out / "driver" or frozen["BINARY"] != out / "clean":
            raise ValueError("unexpected scoring binary path")
        for panel, text in {**frozen["FIXTURES"], **frozen["FOUR"]}.items():
            fixture = out / f"{panel}.spock"
            name = f"clean-evidence/{fixture.name}"
            if hashlib.sha256(text.encode()).hexdigest() != records[name]:
                raise ValueError(f"generated fixture digest mismatch: {name}")
            if fixture.exists() or fixture.is_symlink():
                check(fixture, records[name], name)
        print("verified 68 frozen entries and active scoring inputs", flush=True)
        if not check_only:
            frozen["evaluate"](reference)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    evaluate(args.reference, check_only=args.check_only)
