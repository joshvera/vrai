"""Experimental inventory and independent patch preflight for walk panel #200."""

import argparse
import hashlib
import json
import subprocess
import sys
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Iterator

PIN = "3c672a881c9f5ded920aeb90b56f5dba8e2634f0"
IDS = "445b77df24c4103f906f90795693a283127efd3936ea71826fca85a81bc0d85c"
OUT = Path("out")


@dataclass(frozen=True)
class Target:
    rows: int
    viable: int
    inventory: str
    source: str


# Raw SHA-256 values in docs/research/walk-panel.md, in panel order.
TARGETS = {
    "paxos": Target(
        40,
        32,
        "8ce71774b5460b6f7124a506b13202f86a11e8b2fe46cc5ca5c49c12ee6a1fef",
        "c0a716c4345703dd951b2604a4c48ac48c3f4dabb29b38bdb748f239777bc282",
    ),
    "two_phase": Target(
        22,
        16,
        "46b95ae5d1389ff1f9ee5c3b16a01ad834762b9d8d13d8e3bcdf0d6fd2f8fc24",
        "ca12202680159725bdfb93d51492d8e372f6dd8be42de1618801923b4f5176e0",
    ),
    "kvs": Target(
        33,
        28,
        "dd1683e72771f2139e2e3b30f2cf147a3b21fbb8da68caf366f02134223c85c7",
        "b60690bca11be61400b77927a36012067e29bb3cfbec11a9b45dbd074b2b7b78",
    ),
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@contextmanager
def checkout(repo: Path) -> Iterator[Path]:
    # Register the detached worktree only in a disposable clone.
    with TemporaryDirectory() as tmp:
        clone = Path(tmp) / "repo"
        tree = Path(tmp) / "tree"
        subprocess.run(
            [
                "git",
                "clone",
                "-q",
                "--shared",
                "--no-checkout",
                "--",
                str(repo.resolve()),
                str(clone),
            ],
            check=True,
        )
        subprocess.run(
            [
                "git",
                "-C",
                str(clone),
                "worktree",
                "add",
                "-q",
                "--detach",
                str(tree),
                PIN,
            ],
            check=True,
        )
        yield tree


@dataclass(frozen=True)
class Mutation:
    identifier: str
    file: str
    before: bytes
    diff: bytes

    def record(self) -> dict[str, str]:
        return dict(
            id=self.identifier,
            file=self.file,
            before_sha256=sha(self.before),
            diff_sha256=sha(self.diff),
        )


def inventory(tree: Path, report: dict) -> list[Mutation]:
    errors = report["errors"]
    report.update(commit=PIN, targets={}, mutants=[])
    seen = set()
    panel = []
    for name, expected in TARGETS.items():
        file = f"crates/consensus/src/{name}.rs"
        selected = []
        try:
            raw = (tree / f"eval/mutants/{name}.json").read_bytes()
            before = (tree / file).read_bytes()
            hashes = dict(json_sha256=sha(raw), rust_sha256=sha(before))
            report["targets"][name] = hashes
            if sha(raw) != expected.inventory or sha(before) != expected.source:
                errors.append(f"{name}: pinned input hash mismatch")
            data = json.loads(raw)
            if data["protocol"] != name or data["file"] != file:
                errors.append(f"{name}: wrong protocol or implementation")
            rows = data["mutants"]
            if not isinstance(rows, list):
                raise ValueError("expected mutant list")
        except (OSError, ValueError, KeyError, TypeError) as exc:
            errors.append(f"{name}: {exc}")
            continue

        for index, row in enumerate(rows):
            label = f"{name}[{index}]"
            try:
                identifier = row["id"]
                if not isinstance(identifier, str) or not identifier:
                    raise ValueError("invalid ID")
                label = identifier
                if identifier in seen:
                    errors.append(f"{label}: duplicate ID")
                seen.add(identifier)
                if not isinstance(row["viable"], bool):
                    raise ValueError("expected boolean viability")
                if not row["viable"]:
                    continue
                change = row["change"]
                diff = change["diff"]
                if (
                    change["kind"] != "diff"
                    or not isinstance(diff, str)
                    or not diff.strip()
                ):
                    raise ValueError("expected nonempty diff")
                selected.append(Mutation(identifier, file, before, diff.encode()))
            except (ValueError, KeyError, TypeError) as exc:
                errors.append(f"{label}: {exc}")

        hashes.update(
            rows=len(rows), viable=len(selected), excluded=len(rows) - len(selected)
        )
        if (len(rows), len(selected)) != (expected.rows, expected.viable):
            errors.append(f"{name}: unexpected row or viable count")
        panel.extend(sorted(selected, key=lambda m: m.identifier.encode()))

    report["mutants"] = [m.record() for m in panel]
    report["ids_sha256"] = sha(b"".join(m.identifier.encode() + b"\n" for m in panel))
    if report["ids_sha256"] != IDS:
        errors.append("ID digest mismatch")
    return panel


def patches(tree: Path, panel: list[Mutation], report: dict) -> None:
    report.update(commit=PIN, results=[])
    report["tool"] = subprocess.check_output(["patch", "--version"], text=True).strip()
    outputs = {}
    for mutation in panel:
        result = mutation.record()
        report["results"].append(result)
        try:
            with TemporaryDirectory(dir=tree) as scratch:
                path = Path(scratch) / mutation.file
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(mutation.before)
                process = subprocess.run(
                    [
                        "patch",
                        "--silent",
                        "--forward",
                        "--no-backup-if-mismatch",
                        "-r",
                        "-",
                        mutation.file,
                    ],
                    input=mutation.diff,
                    cwd=scratch,
                    capture_output=True,
                )
                result.update(
                    status=process.returncode,
                    stdout=process.stdout.decode(errors="replace"),
                    stderr=process.stderr.decode(errors="replace"),
                )
                after = path.read_bytes()
                result["after_sha256"] = sha(after)
                if process.returncode:
                    raise ValueError("patch rejected")
                if after == mutation.before:
                    raise ValueError("unchanged output")
                key = (mutation.file, sha(after))
                if key in outputs:
                    raise ValueError(f"duplicate output of {outputs[key]}")
                outputs[key] = mutation.identifier
        except (OSError, ValueError) as exc:
            report["errors"].append(f"{mutation.identifier}: {exc}")


def arguments(test: bool = False) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    if not test:
        parser.add_argument("stage", choices=["inventory", "patches"])
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="enable experimental walk panel preflight",
    )
    parser.add_argument("repo", type=Path)
    parser.add_argument("commit", choices=[PIN])
    return parser.parse_args()


def main() -> int:
    args = arguments()
    OUT.mkdir(exist_ok=True)
    manifest = OUT / "inventory.json"
    output = OUT / f"{args.stage}.json"
    report = {"errors": []}
    try:
        with checkout(args.repo) as tree:
            panel = inventory(tree, report)
            if args.stage == "patches" and not report["errors"]:
                saved = manifest.read_bytes()
                if json.loads(saved) != report:
                    raise ValueError("manifest differs from pinned inventory")
                report = {"errors": [], "inventory_sha256": sha(saved)}
                patches(tree, panel, report)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        report["errors"].append(str(exc))
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(output, sha(output.read_bytes()))
    if report["errors"]:
        print(*report["errors"], sep="\n", file=sys.stderr)
        return 1
    if args.stage == "inventory":
        for name, target in report["targets"].items():
            print(name, target["viable"], "viable of", target["rows"])
        print(len(panel), "IDs", report["ids_sha256"])
    else:
        print(report["tool"], len(report["results"]), "changed, distinct within target")
    return 0


if __name__ == "__main__":
    sys.exit(main())
