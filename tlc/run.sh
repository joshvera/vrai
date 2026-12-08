#!/usr/bin/env bash
# Dumps each refinement in tlc/examples with TLC, emits its certificate, and checks it with
# tlccert (F0016); checks that a refinement marked "no certificate" gets none and that a
# certificate checked against its world fails; runs the seeded wrong certificates; writes
# OUT/results.md. Run from the repository root after `lake build` in formal/Cert.
#   tlc/run.sh OUT EXAMPLES_CHECKOUT TLA2TOOLS_JAR   (TLA_LIBRARY: tlapm/library:CommunityModules)
set -euo pipefail
out=$(realpath -m "$1"); examples=$(realpath "$2"); jar=$(realpath "$3")
tlccert=formal/Cert/.lake/build/bin/tlccert
mkdir -p "$out"
failed=0
results=()
for ex in tlc/examples/*/*.json; do
  b=$(basename "$ex" .json)
  echo "== $b"
  python3 tlc/dump.py "$ex" "$examples" "$jar" "$out/$b.world.json" | tail -1 || { failed=1; continue; }
  if [[ $(python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('expect',''))" "$ex") == "no certificate" ]]; then
    if python3 tlc/emit.py "$out/$b.world.json" "$out/$b.json"; then
      echo "$b: a certificate was emitted for a refinement that fails"; failed=1
    fi
    continue
  fi
  t0=$(date +%s.%N)
  python3 tlc/emit.py "$out/$b.world.json" "$out/$b.json" || { failed=1; continue; }
  t1=$(date +%s.%N)
  line=$("$tlccert" --world "$out/$b.world.json" "$out/$b.json") || { echo "$line"; failed=1; continue; }
  echo "$line"
  results+=("$(python3 tlc/report.py "$out/$b.world.json" "$out/$b.json" "$(echo "$t1 - $t0" | bc)" "$line")")
done
# The liveness-failing cache: the passing cache certificate, carrying the weakened world, fails.
python3 - "$out/cache.json" "$out/cache_weak.world.json" "$out/forged.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); d["world"] = json.load(open(sys.argv[2]))
json.dump(d, open(sys.argv[3], "w"))
PY
if "$tlccert" "$out/forged.json" | grep -q ": pass"; then
  echo "cache_weak: the cache certificate passed against the weakened world"; failed=1
else
  echo "cache_weak: no certificate, and the cache certificate fails against its world"
fi
for b in cache allocator ewd840 paxos_voting twophase; do
  python3 tlc/mutants.py "$tlccert" "$out/$b.json" "$out/$b.world.json" "$out/mutants" || failed=1
done
{
  echo "| refinement | concrete states / edges | abstract states | fairness (spec / model) | TLC dump (s) | TLC's own check (s) | emit (s) | tlccert load / check (ms) | certificate (bytes/state) |"
  echo "|---|---|---|---|---|---|---|---|---|"
  printf '%s\n' "${results[@]}"
} > "$out/results.md"
cat "$out/results.md"
[[ $failed == 0 ]]
