#!/usr/bin/env python3
"""Forward local P2 checks unchanged to the locked CLI, keeping its bytes and process status."""
import json
import os
import subprocess
import sys
from pathlib import Path


def main() -> int:
    args = sys.argv[1:]
    targets = [arg for arg in args if arg.partition("=")[0] in ("--local", "--cloud")]
    if args[:1] != ["check"] or targets != ["--local"] or "--" in args:
        raise SystemExit("expected a P2 check with exactly one --local and no --cloud")
    model = args[args.index("--model") + 1]
    mode = "exact" if "--exact" in args else "default"
    case = Path(os.environ["PROBE_LOG"]) / f"{model}-{mode}"
    case.mkdir()
    command = [os.environ["PROBE_CLI"], *args]
    (case / "command.json").write_text(json.dumps(command))
    # On timeout leave the exit file absent so the panel reports incomplete evidence.
    with (case / "stdout").open("wb") as out, (case / "stderr").open("wb") as err:
        run = subprocess.run(command, stdout=out, stderr=err, timeout=25)
    (case / "exit").write_text(f"{run.returncode}\n")
    sys.stdout.buffer.write((case / "stdout").read_bytes())
    sys.stderr.buffer.write((case / "stderr").read_bytes())
    return run.returncode


if __name__ == "__main__":
    sys.exit(main())
