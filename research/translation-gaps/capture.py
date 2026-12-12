"""Bind an experimental lowercheck run to its inputs and completed output."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import subprocess
import sys


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def inputs(d: Path) -> dict[str, str]:
    paths = [d / "graphs", d / "exports", d / "pins",
             d / "base/formal/Pipeline/.lake/build/bin/pipeline",
             d / "base/ci/lowercheck.py", *sorted((d / "ir").glob("*.json"))]
    return {str(path.relative_to(d)): digest(path) for path in paths}


def verify(d: Path) -> None:
    expected = json.loads((d / "capture.sha256.json").read_text())
    observed = inputs(d)
    for name in ("census", "lower.json"):
        observed[name] = digest(d / name)
    for name in sorted(expected.keys() | observed.keys()):
        if name not in observed or observed[name] != expected.get(name):
            raise ValueError(f"stale capture: {name}")


def capture(d: Path) -> None:
    manifest = d / "capture.sha256.json"
    manifest.unlink(missing_ok=True)
    before = inputs(d)
    subprocess.run(["shasum", "-a", "256", "-c", "pins"], cwd=d, check=True)
    pipeline = d / "base/formal/Pipeline/.lake/build/bin/pipeline"
    with (d / "census").open("wb") as output:
        subprocess.run([pipeline, "trcensus", d / "graphs"], stdout=output, check=True)
    lower = d / "lower.json"
    lower.unlink(missing_ok=True)
    subprocess.run([sys.executable, "ci/lowercheck.py", pipeline, d / "graphs", d / "ir",
                    lower, "--expected", "ci/lowercheck_expected.txt",
                    "--proved", "ci/lowercheck_proved.txt"], cwd=d / "base", check=True)
    if before != inputs(d):
        raise ValueError("inputs changed during capture")
    before.update({"census": digest(d / "census"), "lower.json": digest(lower)})
    manifest.write_text(json.dumps(before, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Experimental translation capture")
    parser.add_argument("--experimental", type=Path, required=True)
    capture(parser.parse_args().experimental.resolve())
