#!/usr/bin/env python3
"""Fault injection at the CLI boundary of effects_reduce_diff, only in exact mode."""
import json
import os
import subprocess
import sys

run = subprocess.run([os.environ["REAL_SPOCK"], *sys.argv[1:]], stdout=subprocess.PIPE)
for line in run.stdout.splitlines():
    if os.environ.get("SPOCK_SROA") == "0" and json.loads(line)["model"] == "dual_20":
        continue
    sys.stdout.buffer.write(line + b"\n")
sys.exit(run.returncode)
