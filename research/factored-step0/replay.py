"""Read-only replay of the recorded ubuntu-24.04 baseline and sanity checks."""

import ast
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import baseline as b
from baseline import require, sha
from seeds import SEEDS, verify_failure

# Run 49047515451, extracted file manifest recorded in RESULTS.md.
PUBLISHED_HEAD = "79a044ad5587372aece2cd863c34480da06d7087"
PUBLISHED_MANIFEST = "4daeb426a8f50477fe8b13bb523a8d1fbe08c7912b5c7059ee8bbf62ac5033d9"


def replay(artifact: Path, mode: str, scratch: Path) -> None:
    folder = artifact / mode
    out = scratch / mode
    out.mkdir()
    pending = {p.stem for p in folder.glob("*.json")} - {"metadata"}
    require(len(pending) == (384 if mode == "panel" else 13), (mode, len(pending)))
    original = b.run

    def recorded(label, path, *args, **kwargs):
        require(label in pending, ("missing or repeated sample", label))
        pending.remove(label)
        row = json.loads((folder / f"{label}.json").read_text())
        cmd = row["cmd"]
        require(sha(path) == row["spec_sha256"], ("input digest", label))
        require(Path(cmd[-1]).name == path.name, ("input path", label))
        for field in ("wall", "rss_mb"):
            x = row[field]
            require(type(x) in (int, float) and math.isfinite(x) and x > 0, (label, field))
        # Resolve the hosted path in the error location against the scratch fixture.
        report = json.loads(row["out"])
        require(report["spec"] == cmd[-1], ("spec", label))
        location = report["outcome"].get("location")
        if location and location["file"] == cmd[-1]:
            location["file"] = str(path)
            row["out"] = json.dumps(report)

        def read_sample(request, env, timeout):
            require(request[:-1] == cmd[:-1], ("command", label))
            require(row["wall"] <= timeout, ("wall cap", label, row["wall"], timeout))
            return row

        with patch.object(b.perf, "run", read_sample):
            return original(label, path, *args, **kwargs)

    with patch.object(b, "OUT", out), patch.object(b, "run", recorded):
        (b.measure if mode == "panel" else b.sanity)()
    require(not pending, ("unused samples", pending))
    if mode == "panel":
        summary = out / "summary.md"
        require(summary.read_bytes() == (folder / "summary.md").read_bytes(), "summary mismatch")


def main(artifact: Path) -> None:
    machine = (artifact / "machine.txt").read_text()
    meta = json.loads((artifact / "panel/metadata.json").read_text())
    require(meta == json.loads((artifact / "sanity/metadata.json").read_text()), "metadata mismatch")
    require(
        machine.splitlines()[0] == meta["head"] == PUBLISHED_HEAD
        and artifact.name == "factored-step0-" + PUBLISHED_HEAD,
        "revision",
    )
    source = Path(b.__file__).read_text()
    # Reconstruct the published checks only for hashing. Replay always
    # executes the strict completion and typed comparisons.
    for current, published in [
        ("from completion import completed, same_json\n", ""),
        ("completed(result, code)", 'result.get("code") == code'),
        ("same_json(r[key], expected[key])", "r[key] == expected[key]"),
        ("same_json(actual, expected)", "json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True)"),
        ("same_json([n for n, _ in holders], [0, 1, 2])", "[n for n, _ in holders] == [0, 1, 2]"),
        ('("holders", holders)', "holders"),
    ]:
        source = source.replace(current, published)
    require(hashlib.sha256(source.encode()).hexdigest() == meta["harness_sha256"], "harness changed")
    require(sha(Path(b.perf.__file__)) == meta["perf_sha256"], "timer changed")
    # Each seed used a disposable copy with exactly one known source change.
    log = (artifact / "seeds.log").read_text().splitlines()
    seeds = SEEDS + [("ambient", "", "", None)]
    names = {name for name, *_ in seeds}
    require(len(seeds) == len(names) == 18, "seed count")
    folder = artifact / "seeds"
    require({p.name for p in folder.iterdir()} == {f"{name}.log" for name in names}, "seed files")
    statuses = []
    for name, old, new, rejection in seeds:
        lines = (folder / f"{name}.log").read_text().splitlines()
        require(len(lines) >= 2, ("seed metadata", name))
        if rejection:
            require(source.count(old) == 1 and old != new, ("seed anchor", name))
        changed = hashlib.sha256(source.replace(old, new).encode()).hexdigest()
        require(ast.literal_eval(lines[1]) == dict(meta, harness_sha256=changed), ("seed metadata", name))
        status = f"{name} exit 1 {rejection}" if rejection else "ambient exit 0 isolated"
        statuses.append(status)
        failures = [line for line in lines if line.startswith("Rejected:")]
        if rejection:
            require(
                len(failures) == 1 and lines[-1].endswith("with exit code 1"),
                ("seed rejection", name),
            )
            try:
                failure = ast.literal_eval(failures[0].removeprefix("Rejected:").strip())
                if not isinstance(failure, tuple) or len(failure) < 2 or failure[0] != rejection:
                    raise ValueError("unexpected rejection")
                verify_failure(name, failure)
            except (ValueError, SyntaxError, KeyError, TypeError, IndexError) as error:
                raise b.Rejected(("seed rejection", name)) from error
        else:
            require(not failures and lines[-1].startswith("mixed exit 150 "), ("seed rejection", name))
    # Decision controls share seeds.log, but only seed results have exit statuses.
    require(sorted(line for line in log if " exit " in line) == sorted(statuses), "seed result")
    digest = meta["binary_sha256"]
    (binary,) = re.findall(rf"^{re.escape(digest)}  (/.*/release/spock)$", machine, re.M)
    (workers,) = re.findall(r"^CPU\(s\):\s+(\d+)$", machine, re.M)
    (cache,) = re.findall(r"^L3 cache:\s+(\d+) MiB \(1 instance\)$", machine, re.M)
    # Reuse the pinned harness's command checks, medians, width and gates.
    # No executable is present in the archive. Its digest comes from machine.txt.
    with (
        TemporaryDirectory() as tmp,
        patch.object(b, "FULL", True),
        patch.object(b, "BIN", Path(binary)),
        patch.object(b, "sha", lambda p: digest if p == b.BIN else sha(p)),
        patch.object(b, "l3_bytes", lambda: int(cache) << 20),
        patch.object(os, "sched_getaffinity", lambda pid: range(int(workers)), create=True),
    ):
        for mode in ("sanity", "panel"):
            replay(artifact, mode, Path(tmp))
        summary = (Path(tmp) / "panel/summary.md").read_text()

    files = sorted(p for p in artifact.rglob("*") if p.is_file())
    manifest = "".join(f"{sha(p)}  {p.relative_to(artifact)}\n" for p in files)
    manifest_sha256 = hashlib.sha256(manifest.encode()).hexdigest()
    require(manifest_sha256 == PUBLISHED_MANIFEST, ("published manifest mismatch", manifest_sha256))
    print(summary)
    print(len(files), "files, manifest SHA-256", manifest_sha256)
    for name in ("machine.txt", "panel/metadata.json", "panel/summary.md", "sanity.log", "seeds.log"):
        print(name, "SHA-256", sha(artifact / name))


if __name__ == "__main__":
    main(Path(sys.argv[2]).resolve())
