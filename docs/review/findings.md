# Claim-level findings

Findings replace grades and scores. Record one **claim** and the **assumptions**
it needs, a **falsifying example** (command or model), the **detector** (check,
test or job by path), **residual risk** and **status** (open, fixed in PR N,
accepted risk or narrowed). Leave a gap open if nothing detects it.

These December 10 examples were checked against source at `271751f`. Workflow
definitions show what runs when selected. Live settings and CI results are unverified.
The added status and evidence below describe local `origin/main`
`b6941261834f606c7b8f46737684cdbeb38e430a`.

## Machine closure

**Fixed in PR 93** (`057d345`). A successful refinement assumes every reachable
state admits a fair continuation. In `ci/vacuous/phantom.spock`, `stuck` requires
a fair toggle that never steps. Only Lean checked closure and Spock said OK.
`.github/workflows/spock.yml` runs `ci/wrong_answers.sh`, requiring a fairness
error and two passing controls. `.github/workflows/pipeline.yml` checks Lean's
refusal against `ci/refines_expected.txt`. A fair continuation can still leave a
property's antecedent unreachable.

## Torn write

**Detected against the corrected store.** Assuming atomic durability, a crash
during a write of (1,1) over (0,0) must exclude (1,0). In the historical C8
pin, unconstrained `crash(a,b)` let the lossy `torn.spock` refine the store.
Conformance-testbed PR 44 names the pending write. The
[corrected runs](redb-reproduction.md#counterexamples) report refinement
violations for `torn.spock` and the missing-page control, and compiled Lean
certificate checks for the three configurations in C8. The corrected packet
awaits Josh's review under [#259](https://github.com/vrai-lang/vrai/issues/259).
Testbed PR 48 and a certificate for eviction-enabled Reorder are pending.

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

## Translation and released verdicts

**Open.** C4 gives a typed model on acceptance. A translator that refuses a
valid input challenges completeness ([#248](https://github.com/vrai-lang/vrai/issues/248)).
Changing `<` to `<=` in a guard can preserve typing while adding a transition,
which challenges semantic preservation ([#249](https://github.com/vrai-lang/vrai/issues/249)).
The [#271 baseline](../../research/translation-gaps/README.md)
records 264 accepts, 41 unsupported temporal translations and 76 pairs
without passing proved lowering checks. It measures these gaps on the
pinned corpus. [#273](https://github.com/vrai-lang/vrai/issues/273) also
requires evidence that the released binary accounts for every request and
ties its verdict and counterexamples to the input, settings and bounds.

## Contract providers

**Experimental.** F0026 requires an admitted input. An empty byte predicate
can satisfy every conditional promise vacuously. PR 251 checks feasibility,
and PR 262 also checks defined returns and promises on the admitted inputs
under the provider flag. At `b2fe5355` (PR 267), Lean's
`byte_provider_sound` proves that a successful exhaustive run over all 256
bytes for one resolved contract has an admitted byte, a Boolean admission
result at every byte and a defined return satisfying the promise on each
admitted byte. The [controls](../../research/contracts-byte-proof/README.md)
cover empty admission, a false promise, arithmetic failures and a
255-input prefix. Source resolution, Rust verdicts, caller obligations and
summary reuse remain outside that theorem.

## Capture and offline replay

**M1 merged, M2 reader pending.** PR 233 seals experimental sequential
took-only failures after validating host receipt and comparing the prefix
with batch. PR 243 treats omitted `saw` and `[]` as zero hook observations.
A sealed directory and delivery of its ID are separate events. In the
[lost-ID fixture](../../research/capture-id-loss/README.md) (PR 256), a
closed stdout reader left a complete seal, no received ID and exit 101.
A retry rejected the existing destination.

The [rehashed fixtures](../../research/replay-rehash/README.md) (PR 258)
changed the ID in all 24 edited packages. With replacement IDs, 23 passed
the internal payload and graph digest comparisons. Dropping just the
initial `pending` observation still reproduced the line 13 mismatch in
ordinary batch. The [M2 v1 decision](../research/agent-loop/replay-m2-matrix.md)
(PR 253, with approval recorded in PR 258) requires an independent original
package ID, the exact checker and supported schema, full typed observations
and agreement on the reported witness. A missing or mismatched ID calls for
exit 150. These are requirements for the offline reader. The
[Tally fixtures](../../research/tally-sealed/README.md) (PR 269) seal and
relocate playback observations and report reader checks against a branch
build. Live reproduction and execution provenance remain open.

## Frozen walk evidence

**Experimental.** A clean replay assumes the same ordered inputs and
complete observations, starting at reset. The
[S60 lane](../../research/walk-clean-replay/README.md) (PR 264) matched
451 inputs in six walks, and the
[D60 and W60 lanes](../../research/walk-replay-dw/README.md) (PR 270)
matched 325 inputs in twelve. Replacing the first post-step observation
with the reset observation gave exit 14 at line 2 in all 18 walks.
Separately, the [budget preflight](../../research/walk-budget/README.md)
(PR 260) reproduced all 18 generation cells at 600 actual transitions
per cell on two passes and rejected injected second-pass drift.
The budget run checks generation. The replay runs cover the frozen walks
only, with no policy ranking, full-corpus result or Lean simulation.

## Branch protection

**Open.** Blocking a merge after failed CI
assumes a ruleset requires the check. A failing PR that remains mergeable
falsifies this. `.github/workflows/gate.yml` (`4b3fee4`) produces `required`.
`docs/HANDOFF.md` records a Vrai ruleset requiring it and no rulesets for
conformance-testbed, model-checker-hardening or spockular. All live settings
are unverified offline. No local job detects removal or bypass of that rule.
