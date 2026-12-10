#!/usr/bin/env bash
# F0017 M1c: `spock prove` proves ewd998's models as constrained systems under checked 64-bit
# integers: `small` (N = 3), `four` (N = 4), `five` and `six`. For each, the constraint with
# `inductive = [type_ok, inv, qb]` is an inductive invariant, every bounds VC holds, the
# invariants hold of the successors the constraint excludes (obligation 4), and the refinement
# of AsyncTerminationDetection steps or stutters on every step, excluded or not.
# Every obligation must be proved in under 5 s a model, the constraint must be reported as
# assumed, and the only unchecked items allowed are liveness: `four`'s property and the
# refinement's fairness (ML-S). Required failures: `four` without `qb`, `four` without its
# constraint, and M1's two mutants.
set -euo pipefail
cd "$(dirname "$0")/../spock"
spock=./target/release/spock
gate_ms=5000
prove() { # spec model
  "$spock" prove "$1" --model "$2" --no-cache --workers 4 --timeout 10 --solver z3 2>&1 || true
}
verdict() { # output -> the model's `ok` or `FAIL` line
  grep -E '^(ok|FAIL) ' <<<"$1" | tail -1
}
proved_all() { # output constraint -> 0 if every obligation is proved under the constraint
  local line; line=$(verdict "$1")
  [[ $line =~ proved\ ([0-9]+)/([0-9]+)\ obligations ]] || return 1
  [[ ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]] || return 1
  [[ $line == *"assumed constraints: $2"* ]] || return 1
  # Anything unchecked is liveness.
  if [[ $line =~ got\ unchecked:\ ([^\(]*)\(proved ]]; then
    local rest=${BASH_REMATCH[1]}
    rest=${rest//State::liveness/}
    rest=${rest//refines async_termination_detection::main via State::as_td: fairness/}
    [[ $rest =~ ^[,\ ]*$ ]] || return 1
  fi
}
fail=0
for entry in small:State::state_constraint four:State::state_constraint \
  five:State::ring_constraint six:State::ring_constraint; do
  model=${entry%%:*} constraint=${entry#*:}
  # A second run if the first is over the gate: one refinement VC's time varies with the load.
  for attempt in 1 2; do
    start=$(date +%s%N)
    out=$(prove specs/ewd998.spock "$model")
    ms=$(( ($(date +%s%N) - start) / 1000000 ))
    (( ms <= gate_ms )) && break
  done
  line=$(verdict "$out")
  if proved_all "$out" "$constraint"; then
    echo "proved  $model ${ms} ms: $line"
    if (( ms > gate_ms )); then echo "  $model over the 5 s gate"; fail=1; fi
  else
    echo "FAILED  $model: $line"; fail=1
  fi
done
# Required failures, each a seeded change to the spec, proved as `four`.
mut=specs/ewd998__mutant.spock
trap 'rm -f "$mut"' EXIT
mutant() { # name expected-failure sed-expression
  sed -E "$3" specs/ewd998.spock >"$mut"
  cmp -s "$mut" specs/ewd998.spock && { echo "mutant $1 did not apply"; fail=1; return; }
  out=$(prove "$mut" four)
  if grep -qE '^four: proved ' <<<"$out"; then
    echo "mutant $1 SURVIVED"; fail=1
  elif ! grep -qF "$2" <<<"$out"; then
    echo "mutant $1 failed, but not with: $2"; fail=1
  else
    echo "mutant $1 killed"
  fi
}
four_inductive='/^model four /,/^}/s/inductive = \[State::type_ok, State::inv, State::qb\];'
# Without qb the token's sum has no lower bound: a bounds VC of `pass_token` fails.
mutant four_without_qb 'State::pass_token evaluation well-defined: integer overflow' \
  "$four_inductive/inductive = [State::type_ok, State::inv];/"
# Without the constraint a counter is unbounded: `send_msg`'s increment can overflow.
mutant four_without_constraint 'State::send_msg evaluation well-defined: integer overflow' \
  '/^model four /,/^}/{/constraints = /d}'
# A weaker invariant is not inductive; a wrong refinement mapping fails.
mutant inv_without_p3 "State::recv_msg doesn't preserve State::inv" \
  's/\(p1 \|\| p2 \|\| p3 \|\| p4\)/(p1 || p2 || p4)/'
mutant as_td_pos0 "doesn't satisfy refines async_termination_detection::main via State::as_td" \
  's/termination_detected: self.termination_detected\(\),/termination_detected: self.termination_detected() || self.token.pos == 0,/'
exit $fail
