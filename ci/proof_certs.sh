#!/usr/bin/env bash
# F0017 M1: `spock prove` proves ewd998's invariant and its refinement of
# AsyncTerminationDetection with no state constraint, for N = 3..6 (gate) and 7..8 (reported).
# Every obligation must be proved; the only unchecked item allowed is the refinement's
# fairness (liveness obligations come in ML-S). Two mutants must fail.
set -euo pipefail
cd "$(dirname "$0")/../spock"
spock=./target/release/spock
prove() { # spec model
  "$spock" prove "$1" --model "$2" --no-cache --workers 4 --timeout 10 --solver z3 2>&1 || true
}
proved_all() { # output -> 0 if every obligation proved and only fairness is unchecked
  local line; line=$(grep -E '^(ok|FAIL) ' <<<"$1" | tail -1)
  [[ $line =~ proved\ ([0-9]+)/([0-9]+)\ obligations ]] || return 1
  [[ ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]] || return 1
  [[ $line =~ got\ unchecked:\ refines\ [^,]*:\ fairness\ \(proved ]] || return 1
}
fail=0
for n in 3 4 5 6 7 8; do
  start=$(date +%s%N)
  out=$(prove specs/ewd998.spock "proof$n")
  ms=$(( ($(date +%s%N) - start) / 1000000 ))
  line=$(grep -E '^(ok|FAIL) ' <<<"$out" | tail -1)
  if proved_all "$out"; then
    echo "proved  N=$n ${ms} ms: $line"
    if (( n <= 6 && ms > 5000 )); then echo "  N=$n over the 5 s gate"; fail=1; fi
  elif (( n <= 6 )); then
    echo "FAILED  N=$n: $line"; fail=1
  else
    echo "not gating N=$n ${ms} ms: $line"
  fi
done
# Mutants: a weaker invariant is not inductive; a wrong refinement mapping fails.
mut=specs/ewd998__mutant.spock
trap 'rm -f "$mut"' EXIT
mutant() { # name sed-expression
  sed -E "$2" specs/ewd998.spock >"$mut"
  cmp -s "$mut" specs/ewd998.spock && { echo "mutant $1 did not apply"; fail=1; return; }
  out=$(prove "$mut" proof4)
  if proved_all "$out"; then echo "mutant $1 SURVIVED"; fail=1; else echo "mutant $1 killed"; fi
}
mutant inv_without_p3 's/\(p1 \|\| p2 \|\| p3 \|\| p4\)/(p1 || p2 || p4)/'
mutant as_td_pos0 's/termination_detected: self.termination_detected\(\),/termination_detected: self.termination_detected() || self.token.pos == 0,/'
exit $fail
