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


def encoded(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()


def validated_overlays() -> dict[str, tuple[str, bytes]]:
    manifest = json.loads(Path("sealed/manifest.json").read_bytes())
    done = json.loads(Path("sealed/done.json").read_bytes())
    shared = Path("sealed/model/shared.spock").read_bytes()
    inputs = done["inputs"]
    prefix, final = done["trace"].rsplit("\n", 1)
    require(manifest["seed"] == done["seed"] == 3 and manifest["receipt"]["checker_exit"] == 14,
            "expected seed 3 and checker exit 14 in control")
    require(inputs[0] != inputs[1] and json.loads(final)["action"] == "State::flush",
            "expected distinct initial inputs and a final flush")
    require(shared == b"const B: Int = 1;\n", "unexpected imported control source")

    receipt = {**manifest["receipt"], "checker_exit": 0}
    swapped = [inputs[1], inputs[0], *inputs[2:]]
    expected = {
        "seed": ("manifest.json", encoded({**manifest, "seed": 4})),
        "terminal": ("manifest.json", encoded({**manifest, "receipt": receipt})),
        "order": ("done.json", encoded({**done, "inputs": swapped})),
        "truncated": ("done.json", encoded({**done, "trace": prefix})),
        "import": ("model/shared.spock", shared.replace(b"1", b"2")),
    }
    variants = Path("variants")
    require({case.name for case in variants.iterdir()} == set(expected),
            "expected all five negative fixtures")
    for name, (relative, content) in expected.items():
        case = variants / name
        files = [p for p in case.rglob("*") if p.is_file()]
        require(files == [case / relative], f"{name}: expected only {relative}")
        require(files[0].read_bytes() == content, f"{name}: unexpected mutation in {relative}")
    return expected


def materialize(root: Path) -> list[Path]:
    overlays = validated_overlays()
    root.mkdir()
    packages = [shutil.copytree("sealed", root / "control")]
    for name, (relative, content) in sorted(overlays.items()):
        package = shutil.copytree("sealed", root / name)
        target = package / relative
        target.unlink()
        target.write_bytes(content)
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
        for directory in materialize(args.export):
            print(directory)
    else:
        with tempfile.TemporaryDirectory() as temp:
            experiment(args.binary, Path(temp) / "packages")
