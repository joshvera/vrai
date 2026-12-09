#!/usr/bin/env bash
# Dumps each refinement in tlc/examples with TLC (its fairness derived from its Spec formulas,
# tlc/fairness.py), emits its certificate, and checks it with tlccert (F0016); checks that a refinement marked "no certificate" gets none and that a
# certificate checked against its world fails; runs the seeded wrong certificates; writes
# OUT/results.md; runs the negative tests of the fairness derivation. Run from the repository root after `lake build` in formal/Cert.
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
  expect=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('expect',''))" "$ex")
  verdict=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['stats']['reference']['verdict'])" "$out/$b.world.json")
  if [[ -n "$expect" ]]; then
    # A refinement that fails: TLC's own check must say so, and the emitter must refuse for
    # the expected reason.
    [[ "$verdict" == violated ]] || { echo "$b: TLC's own check says $verdict, expected violated"; failed=1; }
    if why=$(python3 tlc/emit.py "$out/$b.world.json" "$out/$b.json" 2>&1); then
      echo "$b: a certificate was emitted for a refinement that fails"; failed=1
    elif ! grep -qF "$expect" <<< "$why"; then
      echo "$b: no certificate, but not because \"$expect\": $why"; failed=1
    else
      echo "$b: no certificate ($why); TLC: violated"
    fi
    # The certificate emitted anyway must fail the Lean check.
    python3 tlc/emit.py --force "$out/$b.world.json" "$out/$b.forced.json" > /dev/null
    if "$tlccert" --world "$out/$b.world.json" "$out/$b.forced.json" | grep -q ": pass"; then
      echo "$b: a forced certificate passed tlccert"; failed=1
    else
      echo "$b: the forced certificate fails tlccert"
    fi
    continue
  fi
  [[ "$verdict" == holds ]] || { echo "$b: TLC's own check says $verdict"; failed=1; continue; }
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
# Changed example JSONs, specs, wrappers and configs: the fairness derivation refuses each.
python3 tlc/fairness_negatives.py "$examples" "$jar" "$out/fairness-negatives" || failed=1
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
