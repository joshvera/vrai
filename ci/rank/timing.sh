# shellcheck shell=bash
gate_ms=5000

# Final attempt of an ewd998 liveness model, in milliseconds.
within_proof_budget() { # model elapsed_ms five_ms
  local model=$1 ms=$2 five_ms=$3
  (( ms <= gate_ms )) && return 0
  # Only six can use the preceding, successful five as a load reference.
  # F0017 records the observed ratios and the choice of 3/2 (#166).
  [[ $model == six ]] && (( five_ms <= gate_ms && 2 * ms <= 3 * five_ms ))
}
