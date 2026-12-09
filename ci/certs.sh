#!/usr/bin/env bash
# Emits a certificate for each model in ci/certs.txt with spock, checks each with spockcert,
# checks that seeded wrong certificates fail, and that a refinement that doesn't hold gets no
# certificate (F0014). Run from the repository root after building both.
set -euo pipefail
spock=spock/target/release/spock
spockcert=formal/Cert/.lake/build/bin/spockcert
out=$(realpath -m "${1:-certs}")
mkdir -p "$out"
failed=0
k=${CERT_CHUNKS:-$(nproc)}
(( k >= 1 )) || { echo "CERT_CHUNKS must be at least 1"; exit 1; }
while read -r spec model; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  f="$out/$(basename "$spec" .spock)__$model.json"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --certificate "$f" | tail -1)
  # The IR made from the source on its own: a pass is about this program.
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "${f%.json}.ir.json")
  # Chunks 0..k-1 of k in separate processes; all k pass exactly when the whole check
  # does (certifyChunk_all).
  pids=()
  for ((j = 0; j < k; j++)); do
    "$spockcert" --chunk "$j/$k" --ir "${f%.json}.ir.json" "$f" & pids+=($!)
  done
  for p in "${pids[@]}"; do wait "$p" || failed=1; done
  # The same certificate in the binary layout, checked on chunks too.
  b="${f%.json}.bin"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --certificate "$b" | tail -1)
  pids=()
  for ((j = 0; j < k; j++)); do
    "$spockcert" --chunk "$j/$k" --ir "${f%.json}.ir.json" "$b" & pids+=($!)
  done
  for p in "${pids[@]}"; do wait "$p" || failed=1; done
done < ci/certs.txt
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
  f="$out/sym_$(basename "$spec" .spock)__$model.json"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --certificate "$f" | tail -1)
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "${f%.json}.ir.json")
  "$spockcert" --ir "${f%.json}.ir.json" "$f" || failed=1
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
