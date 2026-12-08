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
while read -r spec model; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  f="$out/$(basename "$spec" .spock)__$model.json"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --certificate "$f" | tail -1)
  # The IR made from the source on its own: a pass is about this program.
  (cd spock && ./target/release/spock check "$spec" --model "$model" --ir-json "${f%.json}.ir.json")
  "$spockcert" --ir "${f%.json}.ir.json" "$f" || failed=1
done < ci/certs.txt
[[ $failed == 0 ]]
for b in ewd840__ring_of_3 pcr_product__five par_reach__mc peterson__two_procs \
    write_through_cache__live scheduling_allocator__refinement; do
  python3 ci/cert_mutants.py "$spockcert" "$out/$b.json" "$out/mutants" "$out/$b.ir.json"
done
# increment_racy doesn't refine its spec: the check fails and writes nothing.
if (cd spock && ./target/release/spock check specs/increment_racy.spock --model two_threads \
      --certificate "$out"/racy.json > /dev/null); then
  echo "increment_racy: the check passed"; exit 1
fi
test ! -e "$out/racy.json"
echo "increment_racy: refused, no certificate"
