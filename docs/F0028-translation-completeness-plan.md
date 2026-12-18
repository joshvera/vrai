# F0028: From checked bodies to translation completeness and preservation

Draft for [#248](https://github.com/vrai-lang/vrai/issues/248) and
[#249](https://github.com/vrai-lang/vrai/issues/249). Proposal at `3cfcc717`,
Dec 18, 2026 UTC. [Draft issues](research/translation-plan-issues.md).

## Problem

A translator that refuses every input satisfies
[`accept_iff`](../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L24-L54).
Acceptance includes translation. `accept_typed` proves successful results well typed.
Neither delivers [F0019's commitments](F0019-surface-semantics.md#translation-proof-commitments)
or the original S4e part B (F0019:1259–1262, 1398–1406).

The [pinned inventory](../research/translation-gaps/README.md) observed acceptance
on all 264 models, yet 41 of 151 temporal requests failed translation across
33 models. Even fairness without a temporal request matters (23 models).
Conversely, the [record proof](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L11-L40)
needs layout, init, next and every predicate. Only **2/264** had those
witnesses in the [#440 baseline](https://github.com/vrai-lang/vrai/issues/440).
The [separate paired proofs](research/whole-refinement.md#statement-and-count)
also need `trRefine` because the concrete translation ignores refinement.

## Decision

Use [#440's revised criterion](https://github.com/vrai-lang/vrai/issues/440#issuecomment-7782350144)
as the body rule. Prove #248 first for the existing plain record frames,
then extend one source inventory and one assembly. Start #249 on the first
scope with constants, bounds and closed assumptions. Specify its observations
now. Otherwise an apparently adequate step relation could erase an error or
treat a failed global assumption as an empty initial set.

**Handoff condition.** At [f7fce1bb](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-bodies.md#statement-for-review)
`familySound` is conditional. Require `checkedCases` (coverage or a witnessed
body limit after selection), disjointness, scanner agreement and
`checkedSound`. Reuse any resulting `checkedComplete` at its actual scope.
Check these family boundaries before relying on them.

* [Expressions](https://github.com/vrai-lang/vrai/blob/e9d512b0/docs/research/induct-expr.md#what-remains-for-value-paths)
  must recover effective reads after later writes. [Records](https://github.com/vrai-lang/vrai/blob/6fe96ca0/docs/research/induct-records.md#checkpoint-18)
  must translate arms in the checked binding order.
* [Quantifiers](https://github.com/vrai-lang/vrai/blob/c1e2528a/docs/research/induct-quant.md#budgets-and-open-laws)
  must charge repeated picks. [Statement ICRs 9–11](https://github.com/vrai-lang/vrai/blob/88649cd7/docs/research/induct-stmt.md#L12-L189)
  explain why. After separating receiver and local lookup (9) and exposing
  contextual observations (10), the scan still predicted fallback for an
  exclusive upper endpoint of 2⁶³. Folding exposed 1,000 keys with only
  998 fuel. Keep the [ICR 11 fix and controls](https://github.com/vrai-lang/vrai/blob/f7fce1bb/formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L60-L152).

## The #248 statement

Proposed signatures. Each stage fixes the grammar and limits. The caller
supplies no body witnesses.

```lean
structure Scope where
  frames : List FrameForm
  bodies : List BodyRule
  requests : List RequestForm
  limits : Limits

def SourceValid (g : Graph) (m : String) (st : Check.St) : Prop :=
  Check.checkModel g m true = .ok st ∧ IdentityAndRoles g m st ∧ HandlesOK g m st

theorem classify (s : Stage) (hc : Check.checkModel g m true = .ok st) :
    (SourceValid g m st ∧ InScope (scope s) g m st) ∨ ∃ r, Refusal (scope s) g m st r

theorem complete (s : Stage) (hv : SourceValid g m st)
    (h : InScope (scope s) g m st) :
    ∃ t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ RetainsAll (scope s) g m st t ∧
      t.ignored = [] ∧ t.propErrs = []
```

`Stage` ranges only over proved instances, initially `base`. Source validity
uses the ordinary [recording checker](../formal/Pipeline/Pipeline/Surface/Front.lean#L87-L89)
for resolution and static typing, plus source identity, role signatures and
applicable handle rules. Initially [Plain](../formal/Pipeline/Pipeline/Surface/Tr/FragmentNamedTr.lean#L10-L14)
excludes effects, opaque types and both coercion tables, so derive handle
discipline trivially. An effects extension needs independent source rules.
Keep checker errors separate. Define `InScope` positively on source and
recordings. Exclude target terms, translation, scan success, `Covered` and
verdicts even inside helper definitions.

* **Frames and requests.** Unique listed, unbased entry model with matching
  path, span and entries. One [named spec](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Layout.lean#L58-L65)
  supplying just the actions, or [inline](research/whole-inline-frame.md#statement)
  with optional interleaved [atom bindings](research/whole-atoms-frame.md#source-evidence).
  Require owned record state, ordered fields, closed init, state-only next,
  then optional constraint and invariant lists and Boolean deadlock (default
  true), in that order. Use qualified action and predicate paths. Require
  `State → Bool` at every predicate occurrence. Reject every extra entry,
  even empty fairness.
* **Bodies.** Take the [checker rule list](https://github.com/vrai-lang/vrai/blob/4e7e9f1b/docs/research/whole-body-rules.md)
  for layouts and generated checks, literals and operators, paths, records
  and variants, collections and binders, matches, helpers, lets, guards,
  choices and action calls. Apply the [closed limits](https://github.com/vrai-lang/vrai/blob/4e7e9f1b/docs/research/whole-bodies.md#closed-limits)
  including recursive layouts, cycles, unsupported patterns and open
  enumeration. Pin layout and body budgets 1,000, generated checks 400,
  nested Nat comparison 64 and finite products 4,096. Charge actual probes,
  retries and continuations. Keep [runtime recursion](../formal/Pipeline/Pipeline/Surface/Limits.lean#L12-L29)
  separate. No dependency on generalizing limits in #512.
* **Classification.** Prove exclusivity and a deterministic first refusal
  using the [frame catalog](research/whole-frames-compose.md#source-selection-and-refusal-catalog)
  specialized per stage. Distinguish invalid roles from valid inputs outside
  the grammar. Include preselection `OccurrenceDepth` and
  `SiteConflict` for aliased sites, declarations or incoherent caches.
  Give the unit, key, span and offending form or budget. Prove the selector
  agrees. A missing mandatory write or unexplained failure blocks the proof.
* **Retention.** Align the entire result to the original indexed entries,
  including layout, generated checks, actions, atom indices, names, flags,
  order and duplicates. Extend that relation for each new request. Prove
  prior inputs remain covered with the same output at every widening.

## Ordered work

All projections use the [#440 census](https://github.com/vrai-lang/vrai/blob/4e7e9f1b/docs/research/whole-bodies.md#projected-census)
unless linked otherwise. These are upper estimates before frame and body
checks. The totals exclude named and plain inline models.

### 1. Prove the base scope

After #440, derive `RequestFrame` and root selection or the earlier refusal.
Use [fresh resolution and committed visits](https://github.com/vrai-lang/vrai/blob/4e7e9f1b/docs/research/whole-cache-coherence.md#shared-reachability-judgment)
on that same run. Construct `Records.Valid` and coverage internally, then
apply the existing frame theorems. The total selection bridge is new.
Fix the [indexed split](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointSplit.lean#L40-L55)
for inline entries here so added keys never require a filtered checker run.

Project **8 atom candidates**, including both lost-update variants. Recheck
the [47 named and 6 inline](research/whole-inline-frame.md#regression-gate)
at record checks without assuming a yield. Require a fresh record shape
without proof edits. Reject a stale site, a middle Int predicate and a
dropped duplicate. An always-refusing translator must fail a valid case.

### 2. Add constants and range bounds

Extend step 1 inline with the [reviewed values](research/whole-constants-frame.md#what-a-read-proves)
(Boolean, integer, atom, atom set and references). The [existing frame](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Constants.lean#L45-L69)
excludes constant-dependent type bounds. Check every binding, even unused
ones. Derive the full read trace through bodies, helpers, initialized
constants and both endpoints from source, before deriving target terms.
Restore the recorded owner and unit, clear locals and receiver, preserve
the exclusive flag and prove generated checks and binder domains agree.
An expression range alone misses this route.

Of **119** candidates, project **up to 6 of 44** without assumptions.
Of the other 75, 23 clear request shape and
[19 then stop at bounds](research/whole-assumptions-frame.md#recount).
Require different sibling bindings to change the initial field and range,
exercise both Hanoi bounds and shadowing, and reject stale owners, cycles
and omitted transitive reads.

### 3. Retain closed assumptions

After step 2, lift [assumptionsComplete](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionModel.lean#L131-L145)
past its [empty bound table](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionFrame.lean#L73-L95).
Derive nullary Boolean functions from the shared induction. Preserve absent,
single and list forms after the actions, each declaration, read and term
by index. Project **up to 11** with constants and **1** with atoms alone,
making **26** including steps 1–2. Translate true,
false and faulting assumptions. Reject a swapped or missing occurrence.

### 4. Start #249 on the same scope

After step 3, extend the [assumption results](F0019-surface-semantics.md#experimental-whole-model-composition-248)
(F0019:250–259) and [action relation](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelExtension.lean#L103-L121).
Earlier assembly fixes assumptions to empty, so starting there would
require reopening the global safety proof.
The general correspondence is new. Evaluate original declarations independently
of translator and caches. Relate source values to typed layouts, first
non-true assumption, checked arithmetic, initial candidates and successors
in both directions with the error bit, constraints, invariants and deadlocks.
Keep [unary entry](https://github.com/vrai-lang/vrai/issues/249#issuecomment-7736589062)
(`receiver_has_no_extra`) and bind helper arguments at calls. No additional admissions.

Require [C4 controls](F0019-surface-semantics.md#c4-review-cases). Change
`<` to `<=` at equality. Distinguish disabled, enabled and faulting guards
alongside a successful branch. A disabled first match cannot fall through.
Reverse false and faulting assumptions and check the first failing index.

### 5. Transfer verdicts through IR

After step 4, compose [F0020](F0020-lowering-validation.md#proved-check)
on validated pairs. Prove `IRSafe → SafeC → SourceSafe` under the stated
validation and representation hypotheses. Separately prove that each
reported trace replays from an admitted source initial state to the same
failed obligation or error. Match global and init failures directly,
before any trace. Unmatched IR errors stay inconclusive.
Require preservation evidence for reductions or restrict to unreduced runs.

No additional admissions. The [historical inventory](../research/translation-gaps/README.md#recurring-gaps)
had 188 passing checks and 76 unproved, including 28 next and 20 init lift
refusals. Track refused pairs separately. Prove coverage for the claimed
scope before closing #249. Reject an altered trace and a wrong guard even
when state counts agree. The reverse witness theorem is new.

### 6. Widen constant values

After step 3, alongside steps 4–5, extend the same destination and read
induction to tuples, variants, nested sets, maps and comprehensions.
The [joint design](research/whole-frames-compose.md#one-induction-for-open-and-closed-bodies)
leaves general values open. Project **10 + 23 + 1** beyond the atom eight,
**42 instead of 26** in the same cohorts. Require a map comprehension
under shadowing, reject a changed capture and extend step 4 before
claiming preservation for the wider scope.

### 7. Compose temporal and fairness requests

After step 6, use the [joint design](research/whole-frames-compose.md#landing-order).
[150 of 264 models](research/whole-frames-compose.md#census-and-likely-yield)
combine at least two of constants, assumptions and temporal requests.
Prove open environments and continuations if #440 supplies only closed
roots. Derive `ExtendedCases` for assumptions, helpers, temporal leaves,
closures and fair actions. Select once, reconstruct all indexed entries,
and assemble once. Intersecting the separate frames excludes mixed inputs.
Keep [translator replay probes](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointBudget.lean#L176-L188)
out of source validity.

Add terminal and step constraints, then step properties, then
[finite formula syntax and weak or strong fairness](research/whole-temporal-frame.md#exact-assembly).
Prove each extension with the preceding groups absent and present.
Check repeated goals, captures, empty expansions versus failed clauses,
stability and leads-to filters and `changes:` refusal even without properties (#255).
The [six temporal candidates](research/whole-temporal-frame.md#recount-on-the-264-model-identities)
and [nine mixed survivors](research/whole-frames-compose.md#what-survived-the-next-screens)
are separate screens. The latter uses narrower values and bounds and allows
reordered keys. Recount the union. Extend #249 to fair runs and
property outcomes separately from closure and trigger evidence (#163).

## Acceptance across steps

Run hosted `whole-model-refusals` on the [pinned identities](../research/translation-gaps/inventory.jsonl).
Count each once, with first refusal or full admission. Exercise both sides
of every limit, audit statements and axioms under `lean-full` and require
[rule mutations](research/whole-frames-compose.md#translation-rule-mutations)
for executable changes. Keep new checks experimental until a breaking
model and a clean full-corpus CI run are linked. Track deliberate PR cuts
as `shortcut` issues in the affected design. Only humans renew changed
[reviewed claims](../REVIEW.md#how-to-sign-off).

## What this does not claim

The first theorem covers its written scope. Inheritance, stateless models,
effects, symmetry and refinement still need explicit extensions. A refusal
can describe a proof boundary even when translation succeeds. No step
verifies parsing, graph export or the released binary
([F0018 trust](F0018-verified-pipeline-plan.md#trust), #273).
