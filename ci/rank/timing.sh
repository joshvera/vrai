# shellcheck shell=bash
gate_ms=5000

# Only a successful verdict with a nonempty, complete proof counts as evidence.
complete_proof() { # verdict constraint
  local line=$1
  [[ $line == "ok "* && $line =~ \(proved\ ([1-9][0-9]*)/([1-9][0-9]*)\ obligations ]] || return 1
  [[ ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]] || return 1
  [[ -z $2 || $line == *"assumed constraints: $2"* ]] || return 1
  [[ $line != *"unchecked:"* ]]
}

proved_all() { # verdict constraint, including liveness
  complete_proof "$1" "$2" && [[ $1 == *"rankings certify "* && $1 == *"agree: true"* ]]
}

valid_elapsed_ms() {
  # Positive decimal milliseconds. Bound the length so doubling cannot overflow.
  [[ ${1-} =~ ^[1-9][0-9]{0,17}$ ]]
}

# Final attempt of an ewd998 liveness model, in milliseconds.
within_proof_budget() { # model elapsed_ms five_ms
  local model=$1 ms=${2-} five_ms=${3-}
  valid_elapsed_ms "$ms" || return 1
  # Zero means no reference is available. It can never grant an extension.
  [[ $five_ms == 0 ]] || valid_elapsed_ms "$five_ms" || return 1
  (( ms <= gate_ms )) && return 0
  # Only six can use the preceding, successful five as a load reference.
  # F0017 records the observed ratios and the choice of 3/2 (#166).
  [[ $model == six ]] && (( five_ms <= gate_ms && 2 * ms <= 3 * five_ms ))
}
