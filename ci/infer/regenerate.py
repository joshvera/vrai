#!/usr/bin/env python3
"""Regenerate the two tables and all lists from a clean, pinned release build."""
import argparse
import concurrent.futures
import subprocess
import sys
import tempfile
from pathlib import Path

import pins

HERE = Path(__file__).resolve().parent


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spock", type=Path, help="pinned checkout's spock/ directory")
    parser.add_argument("output", type=Path, nargs="?", default=HERE)
    args = parser.parse_args()
    root = args.spock.resolve()
    binary = root / "target/release/spock"
    pins.verify(str(binary))
    subprocess.run(["git", "-C", root, "diff", "--no-ext-diff", "--exit-code",
                    pins.SPOCK_COMMIT, "--", "."], check=True)
    if subprocess.check_output(["git", "-C", root, "ls-files", "--others", "specs"]):
        raise SystemExit("Untracked spec inputs")
    args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="l0-") as scratch:
        work = Path(scratch)
        command = [sys.executable, "-B", HERE / "corpus.py"]
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            table = pool.submit(subprocess.run, [*command, "table", binary, root / "specs",
                                                 work / "corpus.tsv"], check=True)
            subprocess.run([*command, "lift", binary, root / "specs", work / "lift",
                            work / "U.tsv"], check=True)
            table.result()
        subprocess.run([sys.executable, "-B", HERE / "lists.py", binary, work,
                        "--baseline", HERE / "sf_baseline"], check=True)
        for path in sorted(work.glob("*.tsv")):
            (args.output / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    main()
