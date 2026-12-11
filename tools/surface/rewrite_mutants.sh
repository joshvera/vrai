#!/usr/bin/env bash
# Lean's rewrites against Rust's, and D0, on single-edit mutants of the pure-trait cases
# (tools/surface/cases/case*_p_*.spock): the desugar's errors and its output on trees the
# tests don't write. Fails on a tree that differs or a D0 failure.
# usage: tools/surface/rewrite_mutants.sh FIRST_SEED LAST_SEED   (from the repo root, after
# building ast_dump and formal/Surface)
set -euo pipefail
first=$1; last=$2
surface=$PWD/formal/Surface/.lake/build/bin/surface
dump=$PWD/spock/target/release/examples/ast_dump
work=$(mktemp -d)
ls tools/surface/cases/case*_p_*.spock > "$work/files.txt"
trap 'python3 tools/surface/mutants.py --clean $(cat "$work/files.txt"); rm -rf "$work"' EXIT
status=0
for seed in $(seq "$first" "$last"); do
  python3 tools/surface/mutants.py "$work/list.txt" "$seed" $(cat "$work/files.txt") > /dev/null
  "$dump" --rewritten $(cat "$work/list.txt") > "$work/$seed.jsonl"
  python3 tools/surface/mutants.py --clean $(cat "$work/files.txt")
  "$surface" rewrite "$work/$seed.jsonl" > "$work/$seed-rw.txt" || status=1
  "$surface" d0 "$work/$seed.jsonl" > "$work/$seed-d0.txt" || status=1
  echo "seed $seed: $(tail -1 "$work/$seed-rw.txt"); $(tail -1 "$work/$seed-d0.txt")"
  grep -E "^(rewrite|D0) " "$work/$seed-rw.txt" "$work/$seed-d0.txt" || true
done
exit $status
