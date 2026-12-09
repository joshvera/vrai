#!/usr/bin/env bash
# The kernel-checked certificates (formal/Cert/Cert/Kernel/*.lean, formal/Cert/KernelBig/*.lean)
# are what `spockcert --lean` writes today: re-emit each from a fresh certificate and IR, and
# diff. The Lean build is what kernel-checks them: `lake build` in formal/Cert for Cert/Kernel,
# `lake build KernelBig` for KernelBig (not a default target; see KernelBig/README.md). Run
# from the repository root after building spock and spockcert.
#
# A row is `spec model index module`: refinement `index` of the model's `refines`, written to
# formal/Cert/<module>.lean. Every index a listed model declares must have a row, so no
# refinement of a kernel-checked model is left out.
#
# ci/vacuous/avoids10.spock is the one row whose file is in the `certifyPartIR` form (a fair
# action outside `next`, so the sub-action form does not apply and part 0 runs the
# machine-closure test in the kernel): the last check below keeps it so.
set -euo pipefail
source ci/cert_lib.sh
spockcert=formal/Cert/.lake/build/bin/spockcert
out=$(realpath -m "${1:-kernel-certs}")
mkdir -p "$out"
failed=0
declare -A listed declared
while read -r spec model index module; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  b="$out/$(basename "$module")"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --refinement "$index" \
     --certificate "$b.json" | tail -1)
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "$b.ir.json")
  listed["$spec $model"]+="$index "
  declared["$spec $model"]=$(refinement_count "$b.ir.json")
  "$spockcert" --ir "$b.ir.json" --lean "$b.lean" "$b.json"
  if ! diff -q "$b.lean" "formal/Cert/$module.lean" > /dev/null; then
    echo "$module: formal/Cert/$module.lean is not what spockcert --lean writes now"
    failed=1
  fi
done <<'LIST'
examples/effects/token_ring.spock live 0 Cert/Kernel/TokenRing
specs/increment_locked.spock two_threads 0 Cert/Kernel/IncrementLocked
specs/increment_locked.spock two_threads 1 Cert/Kernel/IncrementLockedRacy
specs/lock_hs.spock two_procs 0 Cert/Kernel/LockHs
specs/lock_hs.spock two_procs 1 Cert/Kernel/LockHsPeterson
specs/peterson.spock two_procs 0 Cert/Kernel/Peterson
../ci/fair/gate.spock fair 0 Cert/Kernel/Gate
../ci/vacuous/avoids10.spock avoids 0 Cert/Kernel/Avoids
specs/ewd840.spock ring_of_3 0 KernelBig/Ewd840
LIST
for sm in "${!declared[@]}"; do
  want=$(seq -s ' ' 0 $((declared[$sm] - 1)))
  have=$(tr ' ' '\n' <<< "${listed[$sm]}" | sort -n | xargs)
  if [[ "$want" != "$have" ]]; then
    echo "$sm: declares refinements $want; the list has $have"
    failed=1
  fi
done
if ! grep -q '^theorem part_0 : certifyPartIR ' formal/Cert/Cert/Kernel/Avoids.lean; then
  echo "Cert/Kernel/Avoids.lean: no longer in the certifyPartIR form (the emitter's fallback has no kernel case)"
  failed=1
fi
exit $failed
