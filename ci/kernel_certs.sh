#!/usr/bin/env bash
# The kernel-checked certificates (formal/Cert/Cert/Kernel/*.lean) are what `spockcert --lean`
# writes today from the corpus: re-emit each from a fresh certificate and IR, and diff. The
# Lean build (`lake build` in formal/Cert) is what kernel-checks them. Run from the
# repository root after building spock and spockcert.
set -euo pipefail
spockcert=formal/Cert/.lake/build/bin/spockcert
out=$(realpath -m "${1:-kernel-certs}")
mkdir -p "$out"
failed=0
while read -r spec model module; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  b="$out/$module"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --certificate "$b.json" | tail -1)
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "$b.ir.json")
  "$spockcert" --ir "$b.ir.json" --lean "$b.lean" "$b.json"
  if ! diff -q "$b.lean" "formal/Cert/Cert/Kernel/$module.lean" > /dev/null; then
    echo "$module: formal/Cert/Cert/Kernel/$module.lean is not what spockcert --lean writes now"
    failed=1
  fi
done <<'LIST'
examples/effects/token_ring.spock live TokenRing
specs/increment_locked.spock two_threads IncrementLocked
specs/lock_hs.spock two_procs LockHs
specs/peterson.spock two_procs Peterson
LIST
exit $failed
