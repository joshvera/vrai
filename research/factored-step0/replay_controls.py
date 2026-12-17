"""Run the real artifact replay against individually corrupted records."""

from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

import baseline
from baseline import Rejected
from seeds import SEEDS
from replay import main as replay

WARMUP = "dual-8-1-0"
MEASURED = "dual-1200-1-3"


def relabel(root: Path) -> Path:
    # Keep every self-reported revision and harness digest consistent.
    head = "13da5dbefb7cb7557319c7515ce3e13829f91461"
    source = Path(baseline.__file__).read_text()
    machine = root / "machine.txt"
    machine.write_text(head + "\n" + machine.read_text().split("\n", 1)[1])
    for mode in ("panel", "sanity"):
        path = root / mode / "metadata.json"
        meta = json.loads(path.read_text())
        meta.update(head=head, harness_sha256=hashlib.sha256(source.encode()).hexdigest())
        path.write_text(json.dumps(meta))
    for name, old, new, _ in SEEDS + [("ambient", "", "", None)]:
        path = root / "seeds" / f"{name}.log"
        lines = path.read_text().splitlines(keepends=True)
        digest = hashlib.sha256(source.replace(old, new).encode()).hexdigest()
        lines[1] = repr(dict(meta, harness_sha256=digest)) + "\n"
        path.write_text("".join(lines))
    return root.rename(root.with_name("factored-step0-" + head))


def corrupt(root: Path, fault: str) -> None:
    panel = root / "panel"
    path = panel / f"{MEASURED}.json"
    if fault == "coordinated-l3":
        machine = root / "machine.txt"
        summary = panel / "summary.md"
        machine.write_text(machine.read_text().replace("32 MiB (1 instance)", "512 MiB (1 instance)"))
        summary.write_text(
            summary.read_text()
            .replace("L3 bytes 33554432", "L3 bytes 536870912")
            .replace("continue to S experiment", "stop S")
        )
        return
    if fault == "missing":
        path.unlink()
        return
    if fault == "seed":
        (root / "seeds.log").write_text("")
        return
    if fault == "extra-seed":
        with (root / "seeds.log").open("a") as log:
            print("trace exit 0 isolated", file=log)
        return
    if fault == "extra-log":
        shutil.copy(root / "seeds/trace.log", root / "seeds/unknown.log")
        return
    if fault == "same-label":
        early = root / "seeds/early.log"
        once = root / "seeds/once.log"
        lines = early.read_text().splitlines(keepends=True)[:2]
        early.write_text("".join(lines + once.read_text().splitlines(keepends=True)[2:]))
        return
    if fault == "wrong-prefix-count":
        log = root / "seeds/early.log"
        log.write_text(log.read_text().replace("('once', [6, 6, 3,", "('once', [6, 7, 3,"))
        return
    if fault == "empty-rejection":
        log = root / "seeds/once.log"
        lines = log.read_text().splitlines(keepends=True)
        lines[-2] = "Rejected: ('once', None)\n"
        log.write_text("".join(lines))
        return
    if fault == "wrong-rejection":
        log = root / "seeds/trace.log"
        log.write_text(log.read_text().replace("Rejected: ('trace',", "Rejected: ('depth',"))
        return
    if fault == "changed-time":
        for i in range(1, 8):
            sample = panel / f"dual-1200-1-{i}.json"
            row = json.loads(sample.read_text())
            row["wall"] = 1.0
            sample.write_text(json.dumps(row))
        return

    warmup_faults = {"boolean": {"code": False}, "float": {"code": 0.0}, "timeout": {"timeout": True}}
    if fault in warmup_faults:
        path = panel / f"{WARMUP}.json"
    elif fault == "wrong-prefix":
        path = root / "sanity/once.json"
    elif fault == "untyped-trace":
        path = root / "sanity/lost.json"
    elif fault == "boolean-holder":
        path = root / "sanity/probe.json"
    row = json.loads(path.read_text())
    if fault in warmup_faults:
        row.update(warmup_faults[fault])
    elif fault == "wrong-prefix":
        report = json.loads(row["out"])
        report["trace"][2]["state"]["got"][0][1] = 1
        row["out"] = json.dumps(report)
    elif fault == "untyped-trace":
        report = json.loads(row["out"])
        report["trace"][0]["state"]["x"] = False
        row["out"] = json.dumps(report)
    elif fault == "boolean-holder":
        report = json.loads(row["out"])
        report["trace"][0]["state"]["has"][0][0] = False
        row["out"] = json.dumps(report)
    elif fault == "over-cap":
        row["wall"] = 301
    elif fault == "wrong-worker":
        row["cmd"][-2] = "4"
    elif fault == "exit":
        row["code"] = 1
    elif fault == "wrong-case":
        row["spec_sha256"] = "0" * 64
    else:
        raise ValueError(fault)
    path.write_text(json.dumps(row))


def check(artifact: Path) -> None:
    with redirect_stdout(io.StringIO()):
        replay(artifact)
    print("clean replay passed")
    cases = {
        "boolean": WARMUP,
        "float": WARMUP,
        "timeout": WARMUP,
        "missing": "panel",
        "wrong-worker": "command",
        "changed-time": "summary mismatch",
        "wrong-prefix": "once",
        "exit": MEASURED,
        "wrong-case": "input digest",
        "seed": "seed result",
        "extra-seed": "seed result",
        "extra-log": "seed files",
        "wrong-rejection": "seed rejection",
        "same-label": "seed rejection",
        "empty-rejection": "seed rejection",
        "wrong-prefix-count": "seed rejection",
        "relabeled": "revision",
        "relabeled-l3": "revision",
        "untyped-trace": "trace",
        "over-cap": "wall cap",
        "boolean-holder": "holders",
        "coordinated-l3": "published manifest mismatch",
    }
    failures = []
    for fault, expected in cases.items():
        with TemporaryDirectory() as tmp:
            copy = Path(tmp) / artifact.name
            shutil.copytree(artifact, copy)
            if fault in ("relabeled", "relabeled-l3"):
                copy = relabel(copy)
                if fault == "relabeled-l3":
                    corrupt(copy, "same-label")
                    corrupt(copy, "coordinated-l3")
            else:
                corrupt(copy, fault)
            try:
                with redirect_stdout(io.StringIO()):
                    replay(copy)
            except Rejected as error:
                detail = error.args[0]
                actual = detail[0] if isinstance(detail, tuple) else detail
            else:
                actual = "accepted"
            print(f"{fault}: {actual}")
            if actual != expected:
                failures.append((fault, expected, actual))
    if failures or not cases:
        raise ValueError(failures)


if __name__ == "__main__":
    check(Path(sys.argv[2]).resolve())
