#!/usr/bin/env bash
# F0017 M1c and ML-S: `spock prove` proves ewd998's models as constrained systems under checked
# 64-bit integers: `small_live` (N = 3: `small` with `four`'s liveness property and refinement),
# `four` (N = 4), `five` and `six`. `small` itself, the safety model, is proved too.
#
# M1c. For each, the constraint with `inductive = [type_ok, inv, qb]` is an inductive
# invariant, every bounds VC holds, the invariants hold of the successors the constraint
# excludes (obligation 4), and the refinement of AsyncTerminationDetection steps or stutters on
# every step, excluded or not.
#
# ML-S. For each, the model's `rankings` certify the refinement's fairness and the leads-to
# `State::liveness` (F0017 §7, VCs 0 to 5), and enabledness agrees with the engine's (VC 6).
# The examples of `ci/rank` cover strong fairness (`sfr`, `sfc`), the enabledness gap (`gap`),
# machine closure (`phantom`) and enabledness under constraints (`en`).
#
# Every obligation must be proved, the constraint reported as assumed and nothing left
# unchecked. The 5 s timing gate uses five as a load reference for six (ci/rank/timing.sh).
# Required failures: M1c's four mutants,
# and ML-S's: N = 5 with `q <= 9`, four mutants of ewd998's ranking, four of `sfr`, `phantom`
# `stuck`, `en` `cut`, `sfc` `weak` and `gap` `nop`.
set -euo pipefail
cd "$(dirname "$0")/../spock"
spock=./target/release/spock
# shellcheck source=ci/rank/timing.sh
source ../ci/rank/timing.sh
prove() { # spec model
  "$spock" prove "$1" --model "$2" --no-cache --workers 4 --timeout 10 --solver z3 2>&1 || true
}
verdict() { # output -> the model's `ok` or `FAIL` line
  # Preserve the obligation label and reason without changing the graded line.
  grep -E '^(warning: solver returned unknown for |unknown: nonvacuity )' <<<"$1" >&2 || true
  grep -E '^(ok|FAIL) ' <<<"$1" | tail -1
}
proved_all() { # output constraint -> 0 if every obligation is proved under the constraint
  local line; line=$(verdict "$1")
  [[ $line =~ proved\ ([0-9]+)/([0-9]+)\ obligations ]] || return 1
  [[ ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]] || return 1
  [[ -z $2 || $line == *"assumed constraints: $2"* ]] || return 1
  # Nothing is left unchecked: the rankings certify the liveness properties.
  [[ $line != *"unchecked:"* ]] || return 1
  [[ $line == *"rankings certify "* && $line == *"agree: true"* ]] || return 1
}
fail=0
five_ms=0
for entry in small_live:State::state_constraint four:State::state_constraint \
  five:State::ring_constraint six:State::ring_constraint; do
  model=${entry%%:*} constraint=${entry#*:}
  for attempt in 1 2; do
    start=$(date +%s%N)
    out=$(prove specs/ewd998.spock "$model")
    ms=$(( ($(date +%s%N) - start) / 1000000 ))
    line=$(verdict "$out")
    if ! proved_all "$line" "$constraint"; then
      echo "FAILED  $model: $line"; fail=1; break
    fi
    # Retry only a complete but slow proof. Record both times when this happens.
    if (( attempt == 1 && ms > gate_ms )); then
      echo "retry   $model ${ms} ms over the 5 s target"
      continue
    fi
    echo "proved  $model ${ms} ms: $line"
    if ! within_proof_budget "$model" "$ms" "$five_ms"; then
      echo "  $model over the 5 s gate"
      fail=1
    elif [[ $model == five ]]; then
      five_ms=$ms
    fi
    if [[ $model == six ]] && (( ms > gate_ms )); then
      echo "  six ${ms} ms vs five ${five_ms} ms (limit 1.5 times five)"
    fi
    break
  done
done
# `small`, without liveness: M1c's gate.
line=$(verdict "$(prove specs/ewd998.spock small)")
if [[ $line =~ proved\ ([0-9]+)/([0-9]+)\ obligations ]] && [[ ${BASH_REMATCH[1]} == "${BASH_REMATCH[2]}" ]] \
  && [[ $line == *"assumed constraints: State::state_constraint"* && $line != *"unchecked:"* ]]; then
  echo "proved  small: $line"
else
  echo "FAILED  small: $line"; fail=1
fi
# The liveness of ewd998: both properties are certified, for each model.
for model in small_live four five six; do
  line=$(verdict "$(prove specs/ewd998.spock "$model")")
  for property in 'refines async_termination_detection::main via State::as_td: fairness' \
    'State::liveness'; do
    [[ $line == *"rankings certify "*"$property"* ]] || {
      echo "FAILED  $model: no ranking certifies $property"; fail=1; }
  done
done
# ML-S's examples, each under the gate.
for entry in sfr:live sfc:live gap:ok phantom:toggles en:free; do
  spec=../ci/rank/${entry%%:*}.spock model=${entry#*:}
  start=$(date +%s%N)
  out=$(prove "$spec" "$model")
  ms=$(( ($(date +%s%N) - start) / 1000000 ))
  line=$(verdict "$out")
  if proved_all "$line" "" && (( ms <= gate_ms )); then
    echo "proved  ${entry} ${ms} ms: $line"
  else
    echo "FAILED  ${entry} ${ms} ms: $line"; fail=1
  fi
done
# Required failures, each a seeded change to a spec.
trap 'rm -f specs/ewd998__mutant.spock ../ci/rank/sfr__mutant.spock' EXIT
mutant() { # name spec model expected-failure sed-expression..
  local name=$1 spec=$2 model=$3 expected=$4; shift 4
  local mut=${spec%.spock}__mutant.spock args=()
  for e in "$@"; do args+=(-e "$e"); done
  sed -E "${args[@]}" "$spec" >"$mut"
  cmp -s "$mut" "$spec" && { echo "mutant $name did not apply"; fail=1; return; }
  out=$(prove "$mut" "$model")
  if grep -qE "^$model: proved " <<<"$out"; then
    echo "mutant $name SURVIVED"; fail=1
  elif ! grep -qF "$expected" <<<"$out"; then
    echo "mutant $name failed, but not with: $expected"; fail=1
  else
    echo "mutant $name killed"
  fi
}
fails() { # spec model expected-failure..: a model of a committed example that must fail
  local spec=$1 model=$2; shift 2
  out=$(prove "$spec" "$model")
  if grep -qE "^$model: proved " <<<"$out"; then echo "$spec $model PROVED"; fail=1; return; fi
  for expected in "$@"; do
    grep -qF "$expected" <<<"$out" || { echo "$spec $model failed, but not with: $expected"; fail=1; return; }
  done
  echo "failed  $spec $model, as required"
}
ewd=specs/ewd998.spock
four_inductive='/^model four /,/^}/s/inductive = \[State::type_ok, State::inv, State::qb\];'
# Without qb the token's sum has no lower bound: a bounds VC of `pass_token` fails.
mutant four_without_qb $ewd four 'State::pass_token evaluation well-defined: integer overflow' \
  "$four_inductive/inductive = [State::type_ok, State::inv];/"
# Without the constraint a counter is unbounded: `send_msg`'s increment can overflow.
mutant four_without_constraint $ewd four 'State::send_msg evaluation well-defined: integer overflow' \
  '/^model four /,/^}/{/constraints = /d}'
# A weaker invariant is not inductive; a wrong refinement mapping fails.
mutant inv_without_p3 $ewd four "State::recv_msg doesn't preserve State::inv" \
  's/\(p1 \|\| p2 \|\| p3 \|\| p4\)/(p1 || p2 || p4)/'
mutant as_td_pos0 $ewd four "doesn't satisfy refines async_termination_detection::main via State::as_td" \
  's/termination_detected: self.termination_detected\(\),/termination_detected: self.termination_detected() || self.token.pos == 0,/'

# ML-S. N = 5 with `q <= 9`: with the token at node 1, q = 9 and counter[1] = 1, `pass_token`
# leaves the constraint, so `system` is not enabled in the constrained model (VC 2), and the
# engine, which ignores the constraint, counts it enabled (`agree` is false).
node_rule='(VC 2, node rule), case 1, position 1: State::system is enabled'
edge_rule="State::initiate_probe doesn't satisfy ranking of State::liveness (VC 3, edge rule)"
mutant five_q9 $ewd five "inductive doesn't imply ranking of State::liveness $node_rule" \
  '/^model five /,/^}/s/ring_constraint/state_constraint/'
grep -qF 'agree: false' <<<"$out" || { echo "five_q9: agree is not reported false"; fail=1; }
# The rank without its rounds: `initiate_probe` raises it.
mutant rank_pos $ewd four "$edge_rule" 's/self\.round\(\) \* N \+ self\.token\.pos/self.token.pos/'
# `clean` without the token's sum: a round that is not the last counts as one.
mutant clean_without_q $ewd four "$edge_rule" \
  '/&& self\.token\.q == sum\(self\.counter, self\.token\.pos \+ 1, N - 1\)$/d'
# Without `inv` the invariant has states where `system` is not enabled.
mutant inductive_without_inv $ewd four "inductive doesn't imply ranking of State::liveness $node_rule" \
  "$four_inductive/inductive = [State::type_ok, State::qb];/"
# `detect_termination` read as enabled by its guard, not by a step that changes the state: a
# fairness property written out with that reading. Where termination is detected the guard
# holds and `system` is not enabled. The generated condition passes where this one fails.
mutant guard_reading $ewd four "inductive doesn't imply ranking of State::guardq $node_rule" \
  '/^    fn liveness\(\) -> Temporal \{/i\    fn td_guard_off(self) -> Bool { !enabled(self.as_td().detect_termination()) }\n    fn td_step(self, next: State) -> Bool { steps_to(self.as_td().detect_termination(), next.as_td()) }\n    fn guardq() -> Temporal { always(eventually(State::td_guard_off)) || always(eventually(State::td_step)) }' \
  '/^model four /,/^}/s/properties = \[State::liveness\];/properties = [State::liveness, State::guardq];/' \
  '/^model four /,/^}/s/^        ranking\(State::liveness, (.*)\),$/        ranking(State::liveness, \1),\n        ranking(State::guardq, \1),/'

# `sfr`. `halt` also where b holds: the case without a helper has a state that enables `fin`.
sfr=../ci/rank/sfr.spock
mutant sfr_halt_any $sfr live 'position 1: the property waits in no state of the case' \
  's/require !self\.b && !self\.done && !self\.off;/require !self.done \&\& !self.off;/' \
  's/fn inv\(self\) -> Bool \{ \(self\.off ==> !self\.b\) && /fn inv(self) -> Bool { /'
# `finish` weakly fair: a level before the last needs a strongly fair helper.
mutant sfr_weak_finish $sfr live 'State::finish is weakly fair' \
  's/strongly_fair\(State::finish\)/weakly_fair(State::finish)/'
# The inner rank constant: a `tick` step leaves its level as it was.
mutant sfr_no_rank $sfr live "State::tick doesn't satisfy ranking of refines sf_spec::main via State::as_spec: fairness (VC 3, edge rule)" \
  's/fn left\(self\) -> Int \{ self\.n \}/fn left(self) -> Int { 0 }/'
# The two-level lists also where b holds: `finish`, strongly fair and before the last level,
# is enabled there, which `LevelOK` forbids.
mutant sfr_outer_enabled $sfr live 'position 1: State::finish is not enabled' \
  '/^            when\(State::set, \[\(1, State::finish\)\]\),$/d'

# The committed examples that must fail.
fails ../ci/rank/phantom.spock stuck "inductive doesn't imply weakly_fair(State::toggle) is a sub-action of next"
fails ../ci/rank/en.spock cut "inductive doesn't imply ranking of State::live (VC 2, node rule)" 'agree: false'
fails ../ci/rank/sfc.spock weak "State::toggle doesn't satisfy ranking of refines fin_spec::main via State::as_spec: fairness (VC 3, edge rule)"
fails ../ci/rank/gap.spock nop 'position 1: State::nop is enabled'
exit $fail
