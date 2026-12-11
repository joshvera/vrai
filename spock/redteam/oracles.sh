#!/usr/bin/env bash
# The independent oracles, one after another: each judges spock by a checker or evaluator in
# Python that shares no code with it (symmetry_fuzz is the exception: spock with and without
# symmetry, and its checked-in corpus).
#
#   redteam/oracles.sh SPOCK [OFFSET]
#
# OFFSET 0 (the default) checks fixed seeds, so a push fails only on what it changed; a
# scheduled run passes a fresh offset to search new seeds. About 2 minutes on 4 cores.
# Failing seeds are kept under oracles-out/<oracle>/. Exits 1 if any oracle found something.
set -uo pipefail

spock=$(realpath "$1")
offset=${2:-0}
here=$(dirname "$(realpath "$0")")
out=${ORACLES_OUT:-oracles-out}
jobs=${ORACLES_JOBS:-4}
failed=()

# name, script, seeds per run, then the script's own options
run() {
  local name=$1 script=$2 seeds=$3
  shift 3
  local from=$((offset * seeds)) start=$SECONDS
  echo "::group::$name seeds $from-$((from + seeds - 1))"
  python3 "$here/$script" "$from" "$((from + seeds))" --spock "$spock" --out "$out/$name" "$@" \
    | tee "$out/$name.txt"
  local status=${PIPESTATUS[0]}
  echo "::endgroup::"
  echo "$name: seeds $from-$((from + seeds - 1)), exit $status, $((SECONDS - start)) s" \
    | tee -a "$out/summary.txt"
  [ "$status" = 0 ] || failed+=("$name")
}

mkdir -p "$out"
: > "$out/summary.txt"
run live_oracle   engine/live_oracle.py   1000 --jobs "$jobs"
run chain_fuzz    engine/chain_fuzz.py    500  --jobs "$jobs"
run expr_fuzz     engine/expr_fuzz.py     1000 --jobs "$jobs"
run trace_oracle  trace/trace_oracle.py   200  --jobs "$jobs"
run walk_oracle   walks/walk_oracle.py    100  --jobs "$jobs"
run symmetry_fuzz engine/symmetry_fuzz.py 100
start=$SECONDS
python3 "$here/engine/symmetry_fuzz.py" --corpus --spock "$spock" | tee "$out/symmetry_corpus.txt"
status=${PIPESTATUS[0]}
echo "symmetry_corpus: exit $status, $((SECONDS - start)) s" | tee -a "$out/summary.txt"
[ "$status" = 0 ] || failed+=(symmetry_corpus)

if [ ${#failed[@]} -gt 0 ]; then
  echo "found something: ${failed[*]}"
  exit 1
fi
echo "all oracles clean"
