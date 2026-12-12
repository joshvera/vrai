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
    parser.add_argument("output", type=Path, nargs="?")
    pins.add_option(parser)
    args = parser.parse_args()
    root = args.spock.resolve()
    binary = root / "target/release/spock"
    directories = {name: HERE if name == "pre_nv0" else HERE / name for name in pins.COMMITS}
    output = (args.output or directories[args.pins]).resolve()
    for owner, directory in directories.items():
        if args.pins != owner and output == directory:
            parser.error(f"{args.pins} output would overwrite the {owner} tables")
    pins.verify(str(binary), args.pins)
    selection = ["--pins", args.pins]
    subprocess.run(["git", "-C", root, "diff", "--no-ext-diff", "--exit-code",
                    pins.COMMITS[args.pins], "--", "."], check=True)
    if subprocess.check_output(["git", "-C", root, "ls-files", "--others", "specs"]):
        raise SystemExit("Untracked spec inputs")
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="l0-") as scratch:
        work = Path(scratch)
        command = [sys.executable, "-B", HERE / "corpus.py"]
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            table = pool.submit(subprocess.run, [*command, "table", binary, root / "specs",
                                                 work / "corpus.tsv", *selection], check=True)
            subprocess.run([*command, "lift", binary, root / "specs", work / "lift",
                            work / "U.tsv", *selection], check=True)
            table.result()
        subprocess.run([sys.executable, "-B", HERE / "lists.py", binary, work,
                        "--baseline", HERE / "sf_baseline", *selection], check=True)
        for path in sorted(work.glob("*.tsv")):
            (output / path.name).write_bytes(path.read_bytes())


if __name__ == "__main__":
    main()
