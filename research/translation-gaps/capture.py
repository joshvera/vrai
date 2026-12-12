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


def sources(d: Path) -> dict[str, str]:
    root = d / "base/spock"
    files = sorted(path for folder in ("examples", "specs")
                   for path in (root / folder).rglob("*.spock") if path.is_file())
    if not files:
        raise ValueError("empty source corpus")
    return {str(path.relative_to(root)): digest(path) for path in files}


def artifacts(d: Path) -> dict[str, str]:
    paths = [d / "graphs", d / "exports", d / "pins", *sorted((d / "ir").glob("*.json"))]
    return {str(path.relative_to(d)): digest(path) for path in paths}


def export(d: Path) -> None:
    subprocess.run(["shasum", "-a", "256", "-c", "pins"], cwd=d, check=True)
    before = sources(d)
    (d / "ir").mkdir()
    (d / "paths").write_text("\n".join(before) + "\n")
    binaries = d / "target/debug/examples"
    root = d / "base/spock"
    with (d / "graphs").open("wb") as graphs:
        subprocess.run([binaries / "ast_dump", "--inventory", *before],
                       cwd=root, stdout=graphs, check=True)
    with (d / "exports").open("wb") as exports:
        subprocess.run([binaries / "ir_dump", d / "ir", *before],
                       cwd=root, stdout=exports, check=True)
    if before != sources(d):
        raise ValueError("sources changed during export")
    manifest = {**before, **artifacts(d)}
    (d / "export.sha256.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")


def compare(manifest: Path, observed: dict[str, str]) -> None:
    expected = json.loads(manifest.read_text())
    for name in sorted(expected.keys() | observed.keys()):
        if name not in observed or observed[name] != expected.get(name):
            raise ValueError(f"stale capture: {name}")


def verify_export(d: Path) -> None:
    compare(d / "export.sha256.json", {**sources(d), **artifacts(d)})


def inputs(d: Path) -> dict[str, str]:
    paths = [d / "export.sha256.json", d / "base/formal/Pipeline/.lake/build/bin/pipeline",
             d / "base/ci/lowercheck.py"]
    return {str(path.relative_to(d)): digest(path) for path in paths}


def verify(d: Path) -> None:
    observed = inputs(d)
    for name in ("census", "lower.json"):
        observed[name] = digest(d / name)
    compare(d / "capture.sha256.json", observed)


def capture(d: Path) -> None:
    verify_export(d)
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
    verify_export(d)
    if before != inputs(d):
        raise ValueError("inputs changed during capture")
    before.update({"census": digest(d / "census"), "lower.json": digest(lower)})
    manifest.write_text(json.dumps(before, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Experimental translation capture")
    parser.add_argument("--experimental", type=Path, required=True)
    parser.add_argument("--export", action="store_true")
    args = parser.parse_args()
    run = export if args.export else capture
    run(args.experimental.resolve())
