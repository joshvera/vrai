#!/usr/bin/env bash
# D0 and D0.5 on single-edit mutants of the corpus (F0019 S2): for each seed, mutate every entry once,
# let lower.rs judge each model (ast_dump), and compare check's verdict (surface d0) and types
# (surface d05). Fails on a D0 failure, a type difference, or a seed with fewer than 150 models.
# usage: tools/surface/d0_mutants.sh FIRST_SEED LAST_SEED   (from the repo root, after building
# ast_dump and formal/Surface)
set -euo pipefail
first=$1; last=$2
surface=$PWD/formal/Surface/.lake/build/bin/surface
work=$(mktemp -d)
cd spock
find specs examples bench/effects -name '*.spock' ! -name '__mut_*' | sort > "$work/files.txt"
trap 'python3 ../tools/surface/mutants.py --clean $(cat "$work/files.txt"); rm -rf "$work"' EXIT
status=0
for seed in $(seq "$first" "$last"); do
  python3 ../tools/surface/mutants.py "$work/list.txt" "$seed" $(cat "$work/files.txt")
  ./target/release/examples/ast_dump --types $(cat "$work/list.txt") > "$work/$seed.jsonl"
  python3 ../tools/surface/mutants.py --clean $(cat "$work/files.txt")
  "$surface" d0 "$work/$seed.jsonl" 150 > "$work/$seed.txt" || status=1
  grep -E '^D0 ' "$work/$seed.txt" || true
  echo "seed $seed: $(tail -1 "$work/$seed.txt")"
  "$surface" d05 "$work/$seed.jsonl" 1000 2>/dev/null > "$work/$seed-types.txt" || status=1
  grep -E '^type ' "$work/$seed-types.txt" || true
  echo "seed $seed: $(tail -1 "$work/$seed-types.txt")"
done
exit $status
