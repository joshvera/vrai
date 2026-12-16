# Proposed public guarantees · #86

**Draft for Josh Vera. No sign-off.** Local Vrai `origin/main` at `b6941261834f606c7b8f46737684cdbeb38e430a`.

C1 distinguishes safety from specific failures. C2 gives stabilization under weak fairness.
C3 maps fair runs and identifies when they exist. C4 defines the accepted source model.
C5 transfers safety from checked IR. C6 gives the conditions for transferring effect verdicts.
C7 rules out false alarms for simulated drivers. C8 records three bounded redb checks
against the corrected store.

**Reading order for Josh.** Start with C4 and C5 to fix the meaning of the inputs, then
read C1–C3 and C6–C7. For C8, compare the corrected evidence with the
historical excerpts and the pending pin update.
The bold sentences are proposed copy. The evidence below supplements the
[reading packet](headline-claims.md). Only a human can sign [REVIEW.md](../../REVIEW.md).

Lean paths start in [Pipeline](../../formal/Pipeline/Pipeline), except T/ for
[TypedTLA](../../formal/TypedTLA/TypedTLA) and E/ for [Composed](../../formal/Composed/Composed).
Other paths start at the repository root.
File-level verdicts below are in `Surface/Verify.lean`. They depend on the chosen front end
(C4), the Lean kernel and the stated evaluation semantics. Compiled source elaboration
and search via `native_decide` also trust the Lean compiler and the axiom it adds per result,
even for a kernel-oriented checker. CI comparisons below describe existing evidence,
not fresh runs or proofs about the Rust compiler, cache or search.

## C1 · Safety and failures

**For each model with a Lean safety theorem, invariants hold throughout its reachable
states under the stated constraints, while identifying a particular violation or deadlock
requires separate evidence.**

- `ElabSafe` requires acceptance and a plain model (no state or step constraints, step
  properties or terminal predicate). In `Model.lean`, `Safe` requires true assumptions,
  error-free nonempty initialization, error-free stepping and true invariants, including
  generated type checks, from init through next or stutter. `NotDead` requires a raw
  successor only with deadlock checking on. A self-loop suffices. `Rep.lean`'s `rep_sound`
  needs a covering representation whose checks pass throughout.
- `ElabSafeC` uses `Constrained.lean`'s `SafeC`. At least one initial
  state must pass the state constraints. Only admitted states expand. Constraint
  evaluation must succeed, excluded initial states and excluded targets must
  satisfy invariants, and changing steps must satisfy step properties. With deadlock
  checking on, `Quiet` permits an empty raw successor list only at a true terminal predicate.
- `ElabUnsafe` requires acceptance, plainness and `¬ Safe`. Like `Replay.lean`'s
  `refuteB_sound`, this alone gives no cause. A failed assumption or empty
  initialization also defeats safety.
  Successful replay can establish an indexed false invariant (`replay_violation`),
  evaluation failure (`replay_error`) or enabled deadlock checking and an error-free
  empty next list at a trace endpoint (`replay_deadlock`).
- `Proofs/Elab.lean` contrasts one and two processes in lost update. The Rust/Lean
  verdict differential includes the overwritten booking in `ci/verdicts_quick.txt`.
  CI selection alone gives no theorem and a Rust diagnostic needs its own witness.
  [#273](https://github.com/vrai-lang/vrai/issues/273) tracks the open end-to-end
  guarantee for arbitrary files checked by the released binary.

## C2 · Stabilization

**For a plain model with a Lean stabilization theorem, the named predicate eventually
stays true on every run weakly fair to the whole next action.**

`ElabStab` includes safety. `Surface/Tr/Full.lean`'s `trFull` selects
`eventually(always(q))` under exactly `[weakly_fair(next)]`. In `Live.lean`, `Stab`
starts at init, allows next or stutter and requires evaluation to return true at
every position from some point on. By `T/Temporal.lean`'s `WeakFair`, if a
state-changing next step is continuously enabled from some point, infinitely many
state-changing steps must occur. This promises neither scheduling of each action
nor unconditional termination.

`Proofs/ElabNative.lean`'s `tokenRingSixStab` and the six-node `stab` comparison in
`ci/props_expected.txt` illustrate the claim. `ElabNotStab` asserts failure of
stabilization for an accepted plain instance. An inconclusive search does not.
`ElabLeadsToFC` separately covers response at or after a trigger under constrained
action fairness. See C4 for aggregate properties.

## C3 · Refinement and existence

**Lean refinement maps every fair model run to a fair specification run, and machine
closure ensures such runs exist when the model admits an initial state.**

- `ElabRefines` requires a plain model and spec. In `Refine.lean`, `ClosedRefines`
  combines safety, machine closure and a mapping that evaluates at every position,
  preserving spec initialization, steps or stutters and fairness. `ImagesOk` adds
  error-free spec initialization and stepping on reachable images. Safety supplies
  the initial state for `ClosedRefines.nonvacuous`. `MachineClosure.lean` defines
  `MachineClosed` by fair extension of every finite prefix from init via next or stutter.
- `ElabRefinesC` requires a plain spec. In `Constrained.lean`, `ConstrainedRefines`
  combines `SafeC`, `MachineClosedC` and `RefinesC`. Every admitted finite prefix must
  extend fairly. `Fair.onC` restricts even enabledness to admitted steps.
  `SimOut` additionally maps all outgoing raw steps from reachable admitted states
  to spec steps or stutters, including exits. No whole-run guarantee follows outside
  the constraints. `ConstrainedRefines.nonvacuous` gets its initial
  witness from `SafeC.hasInitC`.
- `ci/refines_expected.txt` and `ci/wrong_answers.sh` distinguish the phantom fairness
  failure from two controls. `Proofs/ConstrainedRefine.lean`'s `pruned_fairC` and
  `pruned_engine_none` show why unrestricted enabledness can change the answer.

## C4 · Source meaning

**For an ordinary model accepted from an exported source graph, Lean establishes
that the translated model is well typed and supplies the meaning used for verdicts.**

In `Surface/Tr/Accept.lean`, `accept_iff` requires an entry file, successful front-end
checking and resolution, full typed translation and the applicable handle discipline.
`accept_typed` gives the model's typing derivation. In `Surface/Tr/Reading.lean`,
`tr_meaning_of_accept` identifies the result, stripped of typing evidence, with
`Frontend.tr`'s ordinary meaning. Refinement and effect readings have separate paths.
Parsing or checking alone cannot establish acceptance. Trust the Rust parser, graph
export and provenance of generated `Surface/GenG` inputs, and the translator and
Typed TLA evaluator as definitions of meaning. Typing cannot establish fidelity to Rust.

`Surface/Tr/Model.lean`'s `fairOf` can fall back to an empty list. In
`Surface/Tr/Full.lean`, `ignoredOf` flags unmodelled fairness and property gaps.
The ordinary reading also lists settings such as symmetry, expect, view and log as
ignored and handles refinement separately. `Surface/Tr/Refine.lean`'s `trRefine`
rejects ignored fairness. An individual property may pass despite a failed invariant or
unsupported sibling. `checkElabProps_sound` gives `ElabProps` with complete
property and fairness coverage, no state or step constraints, safety, machine closure
and all translated properties holding on fair runs. Safety alone allows gaps.

The mixed and unclosed fixtures in `formal/Pipeline/scripts/temporal.spock` exercise
these boundaries. `ci/elabdiff.py` compares elaboration against exported IR on bounded
reachable states and samples. Refusals and inconclusive comparisons supply no agreement.
The [#271 baseline](../../research/translation-gaps/README.md) gives 264 accepted
models and 41 untranslated temporal requests in 33 models. Translation
completeness ([#248](https://github.com/vrai-lang/vrai/issues/248)) and semantic
preservation ([#249](https://github.com/vrai-lang/vrai/issues/249)) remain open.

## C5 · Lowering

**When Lean accepts a lowering pair, safety of the exported IR in Lean's IR semantics
implies safety of the typed model under its constraints.**

`Lowering/Check.lean` lines 50–61 give `checkLowering_sound`. Both a successful
`checkLowering` (context construction, lift and model comparison) and `IRSafe c`
are required to conclude `SafeC E`, equivalent to plain safety on plain models.
In `Lowering/Verdict.lean`, `IRSafe` covers assumptions, initialization with at least one
admitted state and local checks over IR reachability. `IRLocal` includes only the
model's own step properties. Neither reverse transfer nor transfer of reported IR
violations follows.

The #271 baseline counts 188 passing proved checks and 76 unproved pairs,
including 45 matches from the experimental normalizer alone. Only a passing
proved check supplies the validation premise for transfer. Applying this to
a file relies on pairing its actual exports. `ci/walkdiff.py` samples Rust walks
against Lean. Neither those comparisons nor Rust printing `ok` establishes `IRSafe`.

## C6 · Changing handlers

**A conforming handler preserves proved workload invariants and finite refinement
prefixes, while fair refinement and temporal properties require additional progress
and observation hypotheses.**

`FxVerify.lean`'s `FxSafe.transfers` requires well-formedness, safety after handler
substitution and the reachable commit rule
(`Committed` in `FxCommit.lean` excludes stranded operations). For each behavior under the replacement,
every workload invariant evaluates to true throughout. `FxModel.lean`'s `Conforms`
relates initial handler states and requires `E/Effects.lean`'s `HSim`. Every successful
replacement operation from related states must have a model match with the same
result and related successors. Failures and progress need no such match.
`FxRefines.transfers` uses closed refinement of the substituted model with the same
well-formedness and commit conditions. Each finite prefix maps into a fair spec run
that may depend on the prefix.

In `FxLive.lean`, `FxRefines.transfers_fair` gives one fair match up to stuttering.
It adds `FxFair` (well-formed fairness actions and reachable sub-action inclusion),
`Sees` (views agree for equal workloads related to the same model handler state)
and `Served` (visible service for continuously enabled weak or repeatedly enabled
strong actions, measured via related model worlds). `FxProps.transfers` requires
conformance, those view and service conditions and `FxProps`, including guarded properties
proved on the substituted model.

The effect differential in `ci/elabdiff.py` uses `ci/effects_expected.txt`
for bag, FIFO, lossy and mutant cases.
`Proofs/ElabFx.lean`'s `tokenRingLive_needs_served` exhibits starvation.
Separate successes establish neither cross-handler simulation nor real driver progress.

## C7 · Trace replay

**When Lean replay answers on a log produced under the driver simulation hypotheses,
its possible endpoints include a model state related to the driver's final state.**

`E/EffectAttemptDriver.lean`'s `verdict_skips` requires related starts, handler
simulation, action simulation (`PSim` in `E/Effects.lean`) for every label, equal
views on related states and a driver execution explaining the lines. Each continued
failed attempt must preserve the relation to the unchanged model state
(`GapSim` in `E/EffectHidden.lean` with `Skip` in `E/EffectAttempt.lean` and equality).
With a shared injective event encoding, `E/EffectReplay.lean`'s `verdict_exact`
characterizes returned endpoints exactly by model steps matching labels, wire
operations and supplied observations. Fuel exhaustion gives no answer.
`E/EffectAnswer.lean`'s `verdict_answers` covers listed, loop-free actions and handlers.

[F0022](../F0022-in-process-driving.md) reports matching cache traces across four
bindings for 100 seeds on each of two models. The frozen clean-walk runs add
six S60 and twelve D60/W60 cases with complete observations and rejecting
corruption controls. Experimental failure capture and the pending offline
reader supply a separate line of evidence. See the [replay findings](findings.md#capture-and-offline-replay)
for the scope and remaining gaps. These runs supply no Lean simulation for a
concrete Rust adapter or driver. Stream completion is a separate obligation.
Without an explicit end marker ([#159](https://github.com/vrai-lang/vrai/issues/159)),
a truncated stream can look complete.

## C8 · Bounded redb model crash safety

**Proposed for Josh.** At testbed `890601b`, the three bounded redb models
below refine `store::main` through `State::as_store`. After a crash,
recovery serves either the previous durable pair or the interrupted write
retained in the down state.

| Model | Disk | VMAX / NV | IR-bound Lean chunks |
|---|---|---|---|
| `cert_noevict` | Reorder without early eviction | 3 / 3 | 16/16 passed |
| `cert5` | Reorder without early eviction | 5 / 2 | 16/16 passed |
| `cert_strict` | Strict, which ignores evictions | 3 / 3 | 16/16 passed |

The [corrected runs](redb-reproduction.md#corrected-runs) used the compiled
Lean checker on the exported IR. VMAX bounds version IDs. NV counts values
per key, including absence. The passes rely on the compiled checker,
source-to-IR translation and the binding to the intended IR. They supply
bounded certificate evidence about these models. A per-file kernel theorem
about the source would require a separate result
([F0014](../F0014-effects-and-certificates.md)).

In the [historical excerpts](headline-claims.md#c8-redb-model-crash-safety-under-reordering-without-early-eviction-or-on-a-strict-disk)
at testbed `4fe6f53`, the crash action could choose arbitrary recovery
values. Testbed [#44](https://github.com/joshvera/conformance-testbed/pull/44)
retains the interrupted write in the down state and tightens the page-write
rule. Spock rejects the torn-pair and missing-page controls under the
corrected spec.

**Pending.** [#259](https://github.com/vrai-lang/vrai/issues/259) tracks
re-pinning the excerpts and reconciling the property ledger. Testbed
[PR 48](https://github.com/joshvera/conformance-testbed/pull/48) proposes
bounding the eviction-enabled Reorder case. The branch reports a Spock
search and no certificate for that case. Any extension to the three
configurations above needs its own evidence and Josh's review.
