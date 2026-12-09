#!/usr/bin/env bash
# D0 and D0.5 on single-edit mutants of the corpus (F0019 S2): for each seed, mutate every entry once,
# let lower.rs judge each model (ast_dump), and compare check's verdict (surface d0).
# usage: tools/surface/d0_mutants.sh FIRST_SEED LAST_SEED   (from the repo root, after building
# ast_dump and formal/Surface)
set -u
first=$1; last=$2
cd spock
find specs examples bench/effects -name '*.spock' ! -name '__mut_*' | sort > /tmp/d0m-files.txt
status=0
for seed in $(seq "$first" "$last"); do
  python3 ../tools/surface/mutants.py /tmp/d0m-list.txt "$seed" $(cat /tmp/d0m-files.txt)
  ./target/release/examples/ast_dump --types $(cat /tmp/d0m-list.txt) > /tmp/d0m-$seed.jsonl
  python3 ../tools/surface/mutants.py --clean $(cat /tmp/d0m-files.txt)
  ../formal/Surface/.lake/build/bin/surface d0 /tmp/d0m-$seed.jsonl > /tmp/d0m-$seed.txt || status=1
  echo "seed $seed: $(tail -1 /tmp/d0m-$seed.txt)"
  echo "seed $seed: $(../formal/Surface/.lake/build/bin/surface d05 /tmp/d0m-$seed.jsonl 2>/dev/null | tail -1)"
done
exit $status
