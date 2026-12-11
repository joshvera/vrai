#!/usr/bin/env bash
# ci/diffo/run.sh DIFFO SPOCK OUT [COUNT]: the Diffo campaign of ci/diffo/ops, spock's integer
# operators against the Lean reference evaluator (formal/SpockIR/DiffoOps.lean).
#   1. pins both sides of diffo.toml to the commit under test;
#   2. qualifies the harness (`diffo check-adapter`: codec round trip, determinism over fresh
#      processes, spock's own test examples, planted errors in SpockIR/Eval.lean; and
#      `diffo check-restrictions`);
#   3. runs every unit on both backends (machine code, and the VM with SPOCK_VM=1): the
#      boundary seeds, then COUNT random draws;
#   4. gates on the summaries (ci/diffo/gate.py, ci/diffo/known.txt).
# Needs `lake` (Lean 4.36) on PATH: check 4 rebuilds the adapter once per planted error.
set -euo pipefail
diffo=$(realpath "$1") spock=$(realpath "$2") out=$(realpath -m "$3") count=${4:-2000}
here=$(cd "$(dirname "$0")" && pwd)
target=$here/ops
commit=$(git -C "$here" rev-parse HEAD)
sed -i "s/^commit = \".*\"/commit = \"$commit\"/" "$target/diffo.toml"
export SPOCK=$spock
rm -rf "$out" "$target/findings" && mkdir -p "$out"
(cd "$here/../../formal/SpockIR" && lake build diffoops)
python3 -I "$target/fixtures.py" "$target/adapter-fixtures.json" 7
"$diffo" check-adapter --target "$target" --timeout 120
for unit in $(sed -n 's/^name = "\(.*\)"/\1/p' "$target/diffo.toml"); do
  "$diffo" check-restrictions --target "$target" --unit "$unit" > /dev/null
  for backend in machine vm; do
    vm=0; [ "$backend" = vm ] && vm=1
    SPOCK_VM=$vm "$diffo" run --target "$target" --unit "$unit" --count "$count" --seed 17 \
      --timeout 60 --output "$out/$backend"
  done
done
"$diffo" report --output "$out"
cp -r "$target/findings" "$out/findings" 2>/dev/null || true
python3 -I "$here/gate.py" "$out" "$here/known.txt"
