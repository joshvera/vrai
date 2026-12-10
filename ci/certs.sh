#!/usr/bin/env bash
# Emits a certificate for every refinement of each model in ci/certs.txt with spock (each index
# of the model's `refines`), checks each with spockcert,
# checks that seeded wrong certificates fail, and that a refinement that doesn't hold gets no
# certificate (F0014). Run from the repository root after building both.
set -euo pipefail
source ci/cert_lib.sh
spockcert=formal/Cert/.lake/build/bin/spockcert
out=$(realpath -m "${1:-certs}")
mkdir -p "$out"
failed=0
k=${CERT_CHUNKS:-$(nproc)}
(( k >= 1 )) || { echo "CERT_CHUNKS must be at least 1"; exit 1; }
total=0
while read -r spec model; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  base="$out/$(basename "$spec" .spock)__$model"
  # The IR made from the source on its own: a pass is about this program.
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "$base.ir.json")
  n=$(refinement_count "$base.ir.json")
  (( n >= 1 )) || { echo "$spec $model: declares no refinement"; exit 1; }
  # Every refinement the model declares, by its index in `refines`.
  for ((r = 0; r < n; r++)); do
    f="$(cert_stem "$base" "$r").json"
    echo "$spec $model: refinement $r of $n"
    (cd spock && ./target/release/spock check "$spec" --model "$model" --refinement "$r" \
       --certificate "$f" | tail -1)
    # Chunks 0..k-1 of k in separate processes; all k pass exactly when the whole check
    # does (certifyChunk_all).
    pids=()
    for ((j = 0; j < k; j++)); do
      "$spockcert" --chunk "$j/$k" --ir "$base.ir.json" "$f" & pids+=($!)
    done
    for p in "${pids[@]}"; do wait "$p" || failed=1; done
    # The same certificate in the binary layout, checked on chunks too.
    b="${f%.json}.bin"
    (cd spock && ./target/release/spock check "$spec" --model "$model" --refinement "$r" \
       --certificate "$b" | tail -1)
    pids=()
    for ((j = 0; j < k; j++)); do
      "$spockcert" --chunk "$j/$k" --ir "$base.ir.json" "$b" & pids+=($!)
    done
    for p in "${pids[@]}"; do wait "$p" || failed=1; done
    total=$((total + 1))
  done
done < ci/certs.txt
echo "certified $total refinements of $(grep -cvE '^(#|$)' ci/certs.txt) models"
[[ $failed == 0 ]]
# Damaged binary certificates fail or are refused, never pass.
python3 ci/bin_mutants.py "$spockcert" "$out/peterson__two_procs.bin" "$out/bin_mutants" \
  "$out/peterson__two_procs.ir.json"
for b in ewd840__ring_of_3 pcr_product__five par_reach__mc peterson__two_procs \
    write_through_cache__live scheduling_allocator__refinement token_ring__live; do
  python3 ci/cert_mutants.py "$spockcert" "$out/$b.json" "$out/mutants" "$out/$b.ir.json"
done
# Symmetric models (F0015): quotient certificates (version 4), checked by unfolding the orbits.
while read -r spec model; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  base="$out/sym_$(basename "$spec" .spock)__$model"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "$base.ir.json")
  n=$(refinement_count "$base.ir.json")
  (( n >= 1 )) || { echo "$spec $model: declares no refinement"; exit 1; }
  for ((r = 0; r < n; r++)); do
    f="$(cert_stem "$base" "$r").json"
    (cd spock && ./target/release/spock check "$spec" --model "$model" --refinement "$r" \
       --certificate "$f" | tail -1)
    "$spockcert" --ir "$base.ir.json" "$f" || failed=1
  done
done < ci/certs_sym.txt
[[ $failed == 0 ]]
python3 ci/cert_sym_mutants.py "$spockcert" "$out/sym_voting__three_acceptors.json" \
  "$out/sym_voting__three_acceptors.ir.json" "$out/sym_mutants"
# Each refused corpus refinement gets no certificate, for the reason listed.
while IFS='|' read -r sm why; do
  [[ -z "$sm" || "$sm" == \#* ]] && continue
  read -r spec model <<< "$sm"; why="${why# }"
  rm -f "$out/refused.json"
  said=$(cd spock && ./target/release/spock check "$spec" --model "$model" \
           --certificate "$out/refused.json" 2>&1 || true)
  if [[ -e "$out/refused.json" ]] || ! grep -qF "$why" <<< "$said"; then
    echo "$spec $model: expected no certificate because \"$why\""; echo "$said" | tail -3; exit 1
  fi
  echo "$spec $model: refused ($why)"
done < ci/certs_refused.txt
# A vacuous refinement: ci/vacuous/phantom.spock's `stuck` never steps and declares fairness
# of an action outside its `next`, so no behavior of it is fair. spock passes it and writes a
# certificate; spockcert fails it (the model's fairness is not machine closed), whole and in
# chunks. `toggles`, the same fairness on a model that takes the action, passes. So does
# `avoids`: a strongly fair action outside `next` that a fair behavior stops being enabled
# for, which is machine closed (the test is exact for strong fairness, LGraph.mcB_iff).
for m in stuck toggles avoids; do
  (cd spock && ./target/release/spock check ../ci/vacuous/phantom.spock --model "$m" \
     --certificate "$out/vacuous_$m.json" | tail -1)
  (cd spock && ./target/release/spock check ../ci/vacuous/phantom.spock --model "$m" \
     --ir-json "$out/vacuous_$m.ir.json")
done
for m in toggles avoids; do
  "$spockcert" --ir "$out/vacuous_$m.ir.json" "$out/vacuous_$m.json"
  for j in 0 1; do
    "$spockcert" --chunk "$j/2" --ir "$out/vacuous_$m.ir.json" "$out/vacuous_$m.json"
  done
done
said=$("$spockcert" --ir "$out/vacuous_stuck.ir.json" "$out/vacuous_stuck.json" || true)
if ! grep -qF "fail (the model's fairness is not machine closed: " <<< "$said"; then
  echo "stuck: expected a failure for fairness that is not machine closed"; echo "$said"; exit 1
fi
# The machine-closure test runs in chunk 0: that chunk fails, and the other passes.
if "$spockcert" --chunk 0/2 --ir "$out/vacuous_stuck.ir.json" "$out/vacuous_stuck.json"; then
  echo "stuck: chunk 0 of a vacuous certificate passed"; exit 1
fi
"$spockcert" --chunk 1/2 --ir "$out/vacuous_stuck.ir.json" "$out/vacuous_stuck.json"
echo "stuck: refused, its fairness is not machine closed"
# A liveness-failing refinement: write_through_cache's `live` with its strong helper made
# weak. spock refuses it; `live`'s certificate carrying its program fails spockcert.
neg=spock/specs/zz_live_weak.spock
cat spock/specs/write_through_cache.spock ci/live_weak.spock.tail > "$neg"
trap 'rm -f "$neg"' EXIT
if (cd spock && ./target/release/spock check specs/zz_live_weak.spock --model live_weak \
      --certificate "$out/weak.json" > /dev/null 2>&1); then
  echo "live_weak: the check passed"; exit 1
fi
test ! -e "$out/weak.json"
(cd spock && ./target/release/spock check specs/zz_live_weak.spock --model live_weak \
   --ir-json "$out/weak.ir.json")
python3 - "$out/write_through_cache__live.json" "$out/weak.ir.json" "$out/forged.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1])); d["program"] = json.load(open(sys.argv[2]))
json.dump(d, open(sys.argv[3], "w"))
PY
if "$spockcert" "$out/forged.json"; then echo "live_weak: a forged certificate passed"; exit 1; fi
if "$spockcert" --ir "$out/weak.ir.json" "$out/write_through_cache__live.json"; then
  echo "live_weak: live's certificate passed against live_weak's IR"; exit 1
fi
echo "live_weak: refused, and live's certificate fails with its program"
