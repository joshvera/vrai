#!/usr/bin/env python3
"""Writes the specs that spock's symmetry fuzz generates (redteam/engine/symmetry_fuzz.py,
`gen`) for seeds FROM..TO, for ci/symdiff.py.

usage: sym_seeds.py SPOCK_DIR OUT_DIR FROM TO"""
import os, sys

spock, out, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
sys.path.insert(0, os.path.join(spock, "redteam/engine"))
from symmetry_fuzz import gen  # noqa: E402

os.makedirs(out, exist_ok=True)
for seed in range(lo, hi):
    text, _tie = gen(seed)
    open(os.path.join(out, f"s_{seed}.spock"), "w").write(text)
