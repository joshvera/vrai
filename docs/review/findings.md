# Claim-level findings

Findings replace grades and scores. Record one **claim** and the **assumptions**
it needs, a **falsifying example** (command or model), the **detector** (check,
test or job by path), **residual risk** and **status** (open, fixed in PR N,
accepted risk or narrowed). Leave a gap open if nothing detects it.

These December 10 examples were checked against source at `271751f`. Workflow
definitions show what runs when selected. Live settings and CI results are unverified.

## Machine closure

**Fixed in PR 93** (`057d345`). A successful refinement assumes every reachable
state admits a fair continuation. In `ci/vacuous/phantom.spock`, `stuck` requires
a fair toggle that never steps. Only Lean checked closure and Spock said OK.
`.github/workflows/spock.yml` runs `ci/wrong_answers.sh`, requiring a fairness
error and two passing controls. `.github/workflows/pipeline.yml` checks Lean's
refusal against `ci/refines_expected.txt`. A fair continuation can still leave a
property's antecedent unreachable.

## Torn write

**Open.** Assuming atomic durability, a crash during a
write of (1,1) over (0,0) must exclude (1,0). C8 in
`docs/review/headline-claims.md` (`5c85ec5`) records how unconstrained
`crash(a,b)` let the lossy `torn.spock` refine the store.
`docs/HANDOFF.md` (`a117810`) reports that conformance-testbed PR 44 named
the pending write. That external repair and a failing torn-write control remain
unverified. `.github/workflows/eval-redb.yml` checks walks, so a permissive
abstract crash rule could still escape local detection.

## State and transition counts

**Fixed in PR 88** (`b7b9aae`). Agreement assumes fresh counts from the binary.
If Spock reported 28 states for `token_ring 3x3`, Lean could still match the
old literals of 27 states and 72 transitions. `.github/workflows/verdicts.yml`
runs `ci/counts_spock.py` and `formal/Pipeline/scripts/counts.lean` to reject
missing or different counts. Equal totals can hide different reachable states.

## Empty comparisons

**Open.** A passing differential assumes at least one comparison. PR 76
(`4d2e3b1`) added minimums, still enforced for 11 models in
`.github/workflows/spockir.yml` and 500 viable mutants in
`.github/workflows/effects-eval.yml`. For the IR comparison in
`.github/workflows/pipeline.yml`, `ci/refusals.py` (`02b8ac1`) catches
unlisted refusals, including an all-refused nonempty corpus with today's
empty ledger. Losing the entire input still passes. From the repo root,
this exits successfully without even invoking the pipeline binary.

```sh
d=$(mktemp -d)
mkdir "$d/src" "$d/ir"
python3 -B ci/elabdiff.py diff "$d/unused-pipeline" \
  "$d/src" "$d/ir" "$d/work" --refused ci/elab_refused.txt
```

## Range length

**Fixed in PR 93** (`057d345`) with Lean coverage in PR 68 (`8fd8eb3`).
Ranges constrain state fields. In `ci/range/range_len.spock` a local set
adds 5 to {0,1}. Counting only values in 0..2 hides the violation of
`n_ok`. `spock/crates/spock_engine/tests/sets.rs` pins the violation and
`.github/workflows/pipeline.yml` requires IR agreement and an unsafe verdict.
Other uses of range annotations could still diverge.

## Verdict comparison

**Fixed in PR 88** (`3402a11`), extended by `330387d`. Claiming agreement
on accepted models assumes both checkers decide the same property. In
`spock/specs/lost_update.spock`, both processes in `two_procs` can read zero
and overwrite each other. A safe verdict would miss that violation.
`.github/workflows/verdicts.yml` runs `ci/elabdiff.py verdicts` against
`ci/verdicts_allow.txt` and `ci/elab_refused.txt`. Unexpected disagreements
fail. `.github/workflows/gate.yml` selects 62 models by path via
`ci/verdicts_quick.txt`.
The list sets its own minimum and can shrink. The full run requires 195
agreements and runs outside Gate, so timeouts can still leave gaps.

## Branch protection

**Open.** Blocking a merge after failed CI
assumes a ruleset requires the check. A failing PR that remains mergeable
falsifies this. `.github/workflows/gate.yml` (`4b3fee4`) produces `required`.
`docs/HANDOFF.md` records a Vrai ruleset requiring it and no rulesets for
conformance-testbed, model-checker-hardening or spockular. All live settings
are unverified offline. No local job detects removal or bypass of that rule.
