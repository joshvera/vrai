#!/usr/bin/env python3
"""One row of tlc/run.sh's results table. usage: report.py WORLD.json DOC.json EMIT_SECONDS TLCCERT_LINE"""
import json, os, re, sys

wpath, dpath, emit, line = sys.argv[1:5]
w = json.load(open(wpath))
s = w["stats"]
ref = s.get("reference", {})
m = re.search(r"load (\d+) ms, check (\d+) ms", line)
size = os.path.getsize(dpath) - os.path.getsize(wpath)
print(f"| {w['name']} | {s['concrete']['states']} / {s['concrete']['edges']} | {s['abstract']['states']} "
      f"| {len(w['spec'])} / {len(w['helpers'])} "
      f"| {s['concrete']['tlc_seconds']} + {s['abstract']['tlc_seconds']} "
      f"| {ref.get('tlc_seconds', '-')} ({ref.get('verdict', '-')}) | {float(emit):.2f} "
      f"| {m.group(1)} / {m.group(2)} | {size // s['concrete']['states']} |")
