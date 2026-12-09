# Sourced by ci/certs.sh and ci/kernel_certs.sh.

# refinement_count IR.json: how many specs the model declares in `refines`. The scripts
# certify each index 0..n-1, so no declared refinement is left out.
refinement_count() {
  python3 -c 'import json, sys; print(len(json.load(open(sys.argv[1]))["model"]["refinements"]))' "$1"
}

# cert_stem BASE INDEX: the file stem of the certificate for refinement INDEX. Index 0 keeps
# the bare name; the others end in __rINDEX.
cert_stem() {
  if [[ "$2" == 0 ]]; then echo "$1"; else echo "$1__r$2"; fi
}
