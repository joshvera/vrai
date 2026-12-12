"""Run the same eight acceptance cases against raw and guarded batch evidence."""

import argparse
import json
import os
import subprocess
import sys
from copy import deepcopy
from pathlib import Path

import witnesses as fixture


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--experimental",
        required=True,
        action="store_true",
        help="enable experimental regression comparison",
    )
    parser.add_argument("mode", choices=["raw", "guarded"])
    parser.add_argument("checkout", type=Path)
    parser.add_argument("demo", type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    demo = args.demo.resolve()
    if args.mode == "guarded" and root != Path(fixture.__file__).resolve().parents[2]:
        parser.error("run the driver from the guarded checkout")
    os.chdir(root)
    source = root / "spock/plugins/pypi/spock-trace/src"
    sys.path.insert(0, str(source))
    from spock_trace import runner

    if Path(runner.__file__).resolve() != source / "spock_trace/runner.py":
        parser.error("expected the checkout's own report parser")

    failures = []
    count = 0

    def check(
        label: str,
        name: str,
        data: bytes,
        valid: bool,
        result: tuple[int, dict],
        *,
        diverges: bool,
    ) -> None:
        nonlocal count
        code, report = result
        # Replay report mutations through the same version-3 parser as real output.
        completed = subprocess.CompletedProcess(
            ["spock", "trace", "check"], code, json.dumps(report).encode(), b""
        )
        raw = runner._parse_report(completed, "system", data.decode())
        expected = (14, "diverges") if diverges else (0, "matches")
        if (raw.exit_code, raw.kind) != expected:
            raise RuntimeError(f"unexpected batch result for {label}: {raw.kind}")

        accepted = True
        if args.mode == "guarded":
            try:
                fixture.evidence(name, data)
                fixture.verify(name, code, report)
            except ValueError:
                accepted = False
        count += 1
        if accepted != valid:
            failures.append(label)
        print(
            "PASS" if accepted == valid else "FAIL",
            label,
            code,
            raw.kind,
            "accepted" if accepted else "rejected",
        )

    traces = fixture.fixtures()
    for name in (fixture.BACKEND, fixture.CLIENT, fixture.CLEAN):
        data = traces[name]
        fixture.pinned(name, data, fixture.DIGESTS[name])
        result = fixture.batch(demo, data)
        check(name, name, data, True, result, diverges=name != fixture.CLEAN)
        if name == fixture.BACKEND:
            for mutation in (
                "missing predecessor",
                "duplicate predecessor",
                "short differences",
            ):
                code, report = deepcopy(result)
                misses = report["outcome"]["misses"]
                if mutation == "missing predecessor":
                    misses.clear()
                elif mutation == "duplicate predecessor":
                    misses.append(misses[0])
                else:
                    misses[0]["why"]["differences"].pop()
                check(mutation, name, data, False, (code, report), diverges=True)

    client = traces[fixture.CLIENT]
    row = json.loads(client.splitlines()[-1])
    del row["state"]["ack"]
    missing = fixture.replace_last(client, row)
    prefix = traces[fixture.BACKEND].rsplit(b"\n", 1)[0]
    for label, name, trace in (
        ("missing ack", fixture.CLIENT, missing),
        ("16-row prefix", fixture.BACKEND, prefix),
    ):
        check(label, name, trace, False, fixture.batch(demo, trace), diverges=False)
    if count != 8 or failures:
        raise SystemExit(
            f"{args.mode}: {len(failures)} failures in {count} cases: {failures}"
        )
    print(f"{args.mode}: {count} passed")


if __name__ == "__main__":
    main()
