#!/usr/bin/env bash
# Emits a certificate for each model in ci/certs.txt with spock, checks each with spockcert,
# checks that seeded wrong certificates fail, and that a refinement that doesn't hold gets no
# certificate (F0014). Run from the repository root after building both.
set -euo pipefail
spock=spock/target/release/spock
spockcert=formal/Cert/.lake/build/bin/spockcert
out=$(realpath -m "${1:-certs}")
mkdir -p "$out"
files=()
while read -r spec model; do
  [[ -z "$spec" || "$spec" == \#* ]] && continue
  f="$out/$(basename "$spec" .spock)__$model.json"
  (cd spock && ./target/release/spock check "$spec" --model "$model" --certificate "$f" | tail -1)
  files+=("$f")
done < ci/certs.txt
"$spockcert" "${files[@]}"
for f in "$out"/ewd840__ring_of_3.json "$out"/pcr_product__five.json "$out"/peterson__two_procs.json; do
  python3 ci/cert_mutants.py "$spockcert" "$f" "$out/mutants"
done
# increment_racy doesn't refine its spec: the check fails and writes nothing.
if (cd spock && ./target/release/spock check specs/increment_racy.spock --model two_threads \
      --certificate "$out"/racy.json > /dev/null); then
  echo "increment_racy: the check passed"; exit 1
fi
test ! -e "$out/racy.json"
echo "increment_racy: refused, no certificate"
