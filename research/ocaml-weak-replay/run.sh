#!/usr/bin/env bash
# Usage: run.sh <ocaml-bin-dir> <label> <runs>
# Builds replay.ml with that OCaml and runs each mode <runs> times, one fresh
# process per run. Prints one tally line per mode: <label> <mode> VERDICT/site=N=count ...
set -euo pipefail
bin=$1; label=$2; runs=$3
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
cp "$here/replay.ml" "$out/"
(cd "$out" && "$bin/ocamlopt" -o replay replay.ml)
for mode in sweep sweep-control mark mark-control; do
  for _ in $(seq "$runs"); do
    timeout 20 "$out/replay" "$mode" | awk '{print $3"/"$4}' || true
  done | sort | uniq -c | awk -v l="$label" -v m="$mode" \
    'BEGIN{printf "%s %s:", l, m} {printf " %s=%s", $2, $1} END{print ""}'
done
