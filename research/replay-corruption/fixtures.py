"""Experimental F0024 negative fixtures. The only checker is ordinary M1 batch."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

CHECKER = "52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def pin(path: Path, expected: str = CHECKER) -> None:
    with path.open("rb") as source:
        actual = hashlib.file_digest(source, "sha256").hexdigest()
    require(actual == expected, f"{path}: expected {expected}, got {actual}")


def materialize(root: Path) -> list[Path]:
    cases = sorted(Path("variants").iterdir())
    require({case.name for case in cases} == {"seed", "order", "truncated", "import", "terminal"},
            "expected all five negative fixtures")
    packages = [shutil.copytree("sealed", root / "control")]
    for case in cases:
        replacement, = [p for p in case.rglob("*") if p.is_file()]
        package = shutil.copytree("sealed", root / case.name)
        target = package / replacement.relative_to(case)
        require(target.read_bytes() != replacement.read_bytes(), f"unchanged {case}")
        target.unlink()
        shutil.copyfile(replacement, target)
        packages.append(package)
    return packages


def experiment(binary: Path, root: Path) -> None:
    pin(binary)
    reference = json.loads(Path("sealed/report.json").read_bytes())["outcome"]
    require(reference["kind"] == "diverges" and reference["line"] == 13,
            "expected the sealed line 13 failure")
    for package in materialize(root):
        trace = json.loads((package / "done.json").read_bytes())["trace"]
        batch = subprocess.run(
            [binary, "trace", "check", "model/cache.spock", "-", "--root", "model", "--model", "hook",
             "--max-states", "4567", "--json"],
            cwd=package, input=trace.encode(), stdout=subprocess.PIPE, timeout=30,
        )
        outcome = json.loads(batch.stdout)["outcome"]
        same = outcome == reference
        print(package.name, batch.returncode, outcome["kind"], outcome.get("line"), f"same={same}")
        if package.name == "truncated":
            require(batch.returncode == 0 and outcome["kind"] == "matches", "unexpected prefix")
        else:
            require(batch.returncode == 14 and same, f"failure changed in {package.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", action="store_true", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--binary", type=Path)
    mode.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir()
        for directory in materialize(args.export):
            print(directory)
    else:
        with tempfile.TemporaryDirectory() as temp:
            experiment(args.binary, Path(temp))
