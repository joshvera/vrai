# F0028: From checked bodies to translation completeness and preservation

Draft for [#248](https://github.com/vrai-lang/vrai/issues/248) and
[#249](https://github.com/vrai-lang/vrai/issues/249). Proposal at `3cfcc717`,
Dec 18, 2026 UTC. [Draft issues](research/translation-plan-issues.md).

## Problem

A translator that refuses every input satisfies
[`accept_iff`](../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L24-L54).
Acceptance includes translation. `accept_typed` guarantees typing only on success, leaving
[F0019's commitments](F0019-surface-semantics.md#translation-proof-commitments)
open (S4e part B, F0019:1259–1262, 1398–1406).

The [inventory](../research/translation-gaps/README.md) observed 264 accepted
models, 41 untranslated temporal requests and 23 models with fairness but
no temporal request. Only [2/264](https://github.com/vrai-lang/vrai/issues/440)
had [record witnesses](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L11-L40)
for layout, init, next and every predicate. [Refinement witnesses](research/whole-refinement.md#statement-and-count)
count separately because concrete translation ignores refinement.

## Decision

Use [#440's revised criterion](https://github.com/vrai-lang/vrai/issues/440#issuecomment-7782350144)
as the body rule. Prove #248 for plain records, then extend one inventory
and assembly. Write the source observations in step 4a now. Start the
general #249 proof after constants, bounds and assumptions, so global
safety accounts for failure before initialization from the outset.

**Decided by Josh on 2026-12-18.** #248 stays open as the umbrella until
the agreed language and limits are covered. Step 1 establishes the base
scope, which still excludes temporal and fairness requests.

**Handoff condition.** At [f7fce1bb](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-bodies.md#statement-for-review)
`familySound` is conditional. Require `checkedCases` (coverage or a witnessed
body limit after selection), disjointness, scanner agreement and
`checkedSound`. Reuse any resulting `checkedComplete` at its actual scope.
[Expressions](https://github.com/vrai-lang/vrai/blob/e9d512b0/docs/research/induct-expr.md#what-remains-for-value-paths)
need stable reads, [records](https://github.com/vrai-lang/vrai/blob/6fe96ca0/docs/research/induct-records.md#checkpoint-18)
ordered bindings and [quantifiers](https://github.com/vrai-lang/vrai/blob/c1e2528a/docs/research/induct-quant.md#budgets-and-open-laws)
a bound on repeated picks. [ICRs 9–11](https://github.com/vrai-lang/vrai/blob/88649cd7/docs/research/induct-stmt.md?plain=1#L12-L189)
separated receiver lookup, exposed contextual observations and corrected
the [folded range count](https://github.com/vrai-lang/vrai/blob/f7fce1bb/formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L60-L152).
The scan had predicted fallback where 1,000 keys exhausted 998 fuel.

## The #248 statement

**Domain.** Classify every graph passing the ordinary non-recording check,
a superset of checked exports.
The positive 2⁶³ literal in ICR 11 is graph-only
([lexer](../spock/crates/spock_syntax/src/lexer.rs#L170-L177),
[parser](../spock/crates/spock_syntax/src/parser.rs#L1599-L1605)).
Keep that stress case and source controls for `-(-9223372036854775808)`
and a block returning that negation. [#524](https://github.com/vrai-lang/vrai/issues/524)
reports Rust overflow and Lean safety on main despite correct key counting
on the #440 branch.

**Recording can change acceptance.** [checkModelInfo](../formal/Surface/Surface/Check/Model.lean#L1381-L1418)
passes `record` into `run` before its early return. With `record := true`,
[ordinary expressions](../formal/Surface/Surface/Check/Expr.lean#L759-L775)
at one unit and span with different types raise an error. With it off,
that check is skipped. [Resolution conflicts](../formal/Surface/Surface/Check/Base.lean#L365-L390)
instead set flags. Treat `SiteConflict` as an implementation limit. A
recording error alone never justifies refusal. Whether the parser can
produce such aliases remains open.

Proposed signatures, with `p` the plain state and `st` the derived recording.

```lean
structure Scope where
  frames : List FrameForm
  bodies : List BodyRule
  requests : List RequestForm
  limits : Limits

def SourceValid (g : Graph) (m : String) (p : Check.St) : Prop :=
  Check.checkModel g m false = .ok p ∧ IdentityAndRoles g m p ∧ HandlesOK g m

def InScope (q : Scope) (g : Graph) (m : String) (p : Check.St) : Prop :=
  SourceValid g m p ∧ Matches q g m p ∧ Within q.limits g m p

theorem classify (s : Stage) (hc : Check.checkModel g m false = .ok p) :
    (InScope (scope s) g m p ↔ ¬ ∃ r, Refusal (scope s) g m p r) ∧
    (InScope (scope s) g m p ∨ ∃! r, Refusal (scope s) g m p r)

theorem complete (s : Stage) (h : InScope (scope s) g m p) :
    ∃ st t, Check.checkModel g m true = .ok st ∧ Front.run g m = .ok st ∧
      trFull st = .ok t ∧ accept g m = .ok t ∧ t.model.M.Typed t.model.S ∧
      RetainsAll (scope s) g m st t ∧ t.ignored = [] ∧ t.propErrs = []
```

`Stage` is closed, initially `base`. `IdentityAndRoles` matches the listed
entry, path, span and declarations to resolved names and checks each role's
signature below. `HandlesOK` requires no source handler bindings here.
Derive [discipline](../formal/Pipeline/Pipeline/Surface/Tr/Fx.lean#L267-L270)
and [Plain](../formal/Pipeline/Pipeline/Surface/Tr/FragmentNamedTr.lean#L10-L14)
from this and the frame exclusions on effects, opaque types and conversions.
`Matches` checks membership of every entry and reached construct in the
following lists, with distinct occurrence and declaration keys and
declaration-scoped resolution. Use plain checker visits to reconstruct
required observations. No target, translator, scan or verdict in any premise.

* **Frames and requests.** Unique listed, unbased entry model with matching
  path, span and entries. A leading [named spec](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Layout.lean#L58-L65)
  supplying just the actions, or [inline](research/whole-inline-frame.md#statement)
  with optional interleaved [atom bindings](research/whole-atoms-frame.md#source-evidence).
  Require owned record state, ordered fields, closed init, state-only next,
  then optional constraint and invariant lists and Boolean deadlock (default
  true), in that order. Use qualified action and predicate paths. Require
  `State → Bool` at every predicate occurrence. Reject every extra entry,
  even empty fairness.
* **Bodies.** Take the [checker rule list](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-body-rules.md)
  for layouts and generated checks, literals and operators, paths, records
  and variants, collections and binders, matches, helpers, lets, guards,
  choices and action calls. Apply the [closed limits](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-bodies.md#closed-limits)
  including recursive layouts, cycles, unsupported patterns and open
  enumeration.
* **Within.** Freeze a cost table per checked source rule before proving
  translation. Bound occurrence depth by [checkDepth](../formal/Surface/Surface/Syntax.lean#L370),
  layout paths by 1,000, generated-check paths by 400, nested Nat comparisons
  by 64 and finite product cardinality by 4,096. Body cost is the maximum
  weighted path from each root (budget 1,000). Add fixed wrapper and
  sequential descent costs, take the maximum over siblings and reserve
  one pick per source key plus the empty tail. For exclusive ranges with
  known mathematical endpoints reserve `max 0 (hi - lo)` picks even on
  checked overflow (#524). Otherwise use the
  [enumeration split](https://github.com/vrai-lang/vrai/blob/f7fce1bb/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean#L339-L348).
  Charge closed counts by size, known failures by symbolic fallback
  where available. Require `OpenEnumeration` for unknown cardinality
  or missing mandatory enumeration. Test a closed range, a division by
  zero with and without fallback, and an unknown local.
  Bound retries by pattern alternatives,
  calls by source expansion including the saved suffix. Stop at a recursive
  reference with an active pure signature. Prove probes, folding and
  fallback fit the unchanged source bounds.
* **Refusal.** Give `Refusal` one constructor per source predicate in the
  [frame catalog](research/whole-frames-compose.md#source-selection-and-refusal-catalog)
  and [body tags](https://github.com/vrai-lang/vrai/blob/f7fce1bb/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L13-L26),
  specialized to each stage. Accept `spec` in the named frame. After
  `Form`, add `Order` for ordered frames.
  Compare present keys with their required order after projecting out
  bindings. Report the first displaced entry's original index, span,
  expected and actual key. Check the model and named spec separately.
  Count `SiteConflict` once at selection.
  Let `r` identify the first failure by tag and location. Require its
  evidence and success of earlier tests in catalog then source order.
  `SiteConflict` needs an alias, incompatible observations or disagreement
  with fresh resolution. `BodyFuel` needs an over-budget source path.
  Prove selector agreement on tag, unit, key and span. Missing mandatory writes block
  the proof. No catch-all.
* **Retention.** Align the entire result to the original indexed entries,
  including layout, generated checks, actions, atom indices, names, flags,
  order and duplicates. Extend that relation for each new request. Prove
  prior inputs remain covered with the same output at every widening.

## Ordered work

All projections use the [#440 census](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-bodies.md#projected-census)
unless linked otherwise. These are upper estimates before frame and body
checks. The totals exclude named and plain inline models.

### 1. Prove the base scope

After #440, derive recording from the plain run, then `RequestFrame`
and selection using [committed visits](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-cache-coherence.md#shared-reachability-judgment).
Construct `Records.Valid` and coverage internally. Use the
[indexed split](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointSplit.lean#L107-L129)
only inline. For named models adapt `FromSpec`. Preserve the original
`.spec` index, path and span, resolve both actions in the defining unit
and retain the model's requests in unit zero. Prove expansion and
reconstruction without replacing the recorded entries.

Project **8 atom candidates**. The [47 named and 6 inline](research/whole-inline-frame.md#regression-gate)
only reached record checks. Require Lean witnesses of `InScope (scope .base)`
and instantiate `complete` for the [named lock](../spock/specs/lock.spock#L47-L55),
[plain inline clock](../spock/specs/hour_clock.spock#L44-L47) and
[both lost-update declarations](../spock/specs/lost_update.spock#L49-L64).
Swap `init` and `next` in the latter. The [checker](../formal/Surface/Surface/Check/Model.lean#L990-L996)
still accepts. Require `Order` at `next` here and admission in step 7.
Add a fresh layout without proof edits. Test a shared Int/Bool span under
both recording modes, an Int predicate and a dropped duplicate. Freeze
a valid boundary witness. An always-refusing translator and one spending
an extra fuel unit on its tight path must each fail that instance while
the source witness still holds.

### 2. Add constants and range bounds

Extend step 1 inline with the [reviewed model bindings](research/whole-constants-frame.md#what-a-read-proves)
(Boolean, integer, atom, atom set and references). The [existing frame](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Constants.lean#L45-L69)
excludes constant-dependent type bounds. Derive exhaustive, disjoint
[helper cases](research/whole-frames-compose.md#source-selection-and-refusal-catalog)
and bound-read cases with selector agreement. Include unused bindings,
initialized declarations, helper bodies and both endpoints as roots.
Use body rules for declaration initializers, including unused integer
division in step 4a. The narrower value list governs model bindings.
Restore owner and unit, clear locals and receiver, preserve exclusivity
and prove generated checks and binder domains agree.

Of 119 candidates, project **up to 6 of 44** without assumptions.
Of the other 75, 23 clear request shape and
[19 stop at bounds](research/whole-assumptions-frame.md#recount).
Vary sibling bindings and check initial fields and both Hanoi bounds.
Test shadowing, stale owners, cycles and omitted reads.

### 3. Retain closed assumptions

After step 2, lift [assumptionsComplete](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionModel.lean#L131-L145)
past its [empty bound table](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionFrame.lean#L73-L95).
Classify every assumption root with disjointness and selector agreement.
Derive `ClosedSound` and `ValueCoverageA` for nullary Boolean blocks using
step 2's read rules. Preserve absent, single and list forms between the
actions and predicates. Align declarations, reads and terms by index.
Project **up to 11** with constants and **1** with atoms alone,
making **26** including steps 1–2. Translate true, false and faulting
assumptions. Reject a swapped or missing occurrence.

### 4a. Specify source observations now

Independent of #440. Extend the [assumption design](research/whole-assumptions-frame.md#preservation-and-verdicts)
with an executable source relation free of checker tables and target terms.
Apply givens and overrides. Evaluate [all constants](F0019-surface-semantics.md#constants)
once in dependency order, stopping at the first error. Only then check
assumptions to the first non-true result, then init. Specify checked
arithmetic, ordered candidates and errors for init and next, constraints,
invariants and deadlock. No admissions.

An [unused constant dividing by zero](research/factored-transition.md?plain=1#L245)
must fail before a false assumption. Repair it and reverse false and
faulting assumptions. Require the first failure and overflow on both
#524 forms. Run only [C4 guards and arm order](F0019-surface-semantics.md#c4-review-cases)
here. False disables, faults survive another success and a disabled first
match blocks the wildcard. Another constructor reaches it. Step 9 owns
fairness and vacuity.

### 4b. Prove source correspondence

After 3 and 4a, extend [assumption results](F0019-surface-semantics.md#experimental-whole-model-composition-248)
(F0019:250–259) and the [action relation](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelExtension.lean#L103-L121)
to step 3. Add a typed load phase before [Global](../formal/Pipeline/Pipeline/Model.lean#L103-L106).
Relate each constant value or first error, including unused initializers.
For any deferred initializer require a separate #249 `ConstInit` refusal
at its declaration naming the unsupported source rule. A fault itself
is an observation. Keep [unary entry](https://github.com/vrai-lang/vrai/issues/249#issuecomment-7736589062)
and bind helper arguments at calls. Require `<` changed to `<=` to add a
successor at equality. Resolve #524 before claiming coverage. No admissions.

Prove bidirectional agreement on 4a observations at
[sufficient runtime fuel](F0019-surface-semantics.md#semantic-decisions-made-explicit).
For each bounded run, including loading, prove depth adequacy or report
inconclusive. Distinguish [exhaustion](../formal/TypedTLA/TypedTLA/Mode.lean#L86-L89)
from source faults before interpreting `.err`. A terminating countdown
requiring [100,000 unfoldings](../formal/Pipeline/Pipeline/Surface/Limits.lean#L12-L18)
must return its value. One more must be inconclusive at that bound and
agree at sufficient fuel. Translation cost stays fixed.

### 5. Transfer verdicts through IR

After 4b, freeze a first fragment within step 3. Use inline Boolean
records with literal init. Each next field and invariant is a literal,
field read or negated field read. Allow literal assumptions and integer
constants initialized by i64 literals or division of two such literals.
Exclude other settings and reductions. Match exported IR to source by
field slots, operators, action arities, dependency indices and request
order before calling the
[validator](../formal/Pipeline/Pipeline/Lowering/Check.lean#L49-L61).
Prove every such source has a structural lowering and every corresponding
pair agrees on [load](../formal/SpockIR/SpockIR/Eval.lean#L727-L734),
including the unused error in 4a. Prove validation succeeds for every
successfully loaded pair in this relation.

Apply [F0020](F0020-lowering-validation.md#proved-check) for `IRSafe → SafeC`.
Prove `SafeC → SourceSafe` under load agreement and runtime adequacy.
Replay every finite IR violation from init through legal edges to the
same source failure. Match pre-state failures directly. Unmatched IR
errors stay inconclusive. Instantiate safety with a true bit kept true
and replay with that bit flipped against its invariant. Reject an altered
edge at equal state count.

No admissions. The [inventory](../research/translation-gaps/README.md#recurring-gaps)
had 188 passing checks and 76 unproved, including 28 next and 20 init
lift refusals. Constraints separately blocked 19 CLI requests across 17
models. Step 9 widens this fragment before #249 closes.

### 6. Widen constant values

Alongside 4b after step 3, extend the [destination and read induction](research/whole-frames-compose.md#one-induction-for-open-and-closed-bodies)
to tuples, variants, nested sets, maps and comprehensions. These cases
remain open. Project **8 + 10 + 23 + 1 = 42** in the same cohorts.
Test shadowing inside a map comprehension and reject a changed capture.

### 7. Compose temporal and fairness requests

After step 3, use the [joint design](research/whole-frames-compose.md#landing-order).
[150 of 264 models](research/whole-frames-compose.md#census-and-likely-yield)
have at least two effective groups. Count constant bindings, assumptions
and the group containing properties, fairness or step properties.
Even an empty list counts as presence.
Reuse steps 2–3 and complete `ExtendedCases` with open rules for temporal
leaves, closures and fair actions. Drop `Order` between inline keys.
Admit step 1's swap and reconstruct original indices and list order.
Keep [translator replay probes](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointBudget.lean#L176-L188)
out of source validity.

Add terminal and step constraints, then step properties, then
[finite formula syntax and weak or strong fairness](research/whole-temporal-frame.md#exact-assembly).
Prove each extension with the preceding groups absent and present.
Check repeated goals, captures, empty expansions versus failed clauses,
stability and leads-to filters and `changes:` refusal even without properties (#255).
The [six temporal candidates](research/whole-temporal-frame.md#recount-on-the-264-model-identities)
and [nine mixed survivors](research/whole-frames-compose.md#what-survived-the-next-screens)
come from different screens. Recount the union after step 6.

### 8. Track remaining gaps

Start with step 1. Extend [F0023](F0023-property-ledger.md) with a
source refusal ledger. No new admissions. Reconcile all
[41 failed requests across 33 models](../research/translation-gaps/README.md#recurring-gaps),
covering `once`, `almost_surely`, `possibly`, `positively_all`,
`prev_distinct`, `historically`, `inevitably`, `since`, `always_branch`,
`positively_exists`, `possibly_fair`, `potentially_always` and
[other formula shapes](../research/translation-gaps/inventory.jsonl).
Record separate refusals for `inductive` and `symmetry`. Require a reason,
owner and exit test for each excluded family below. A missing occurrence
fails CI.

### 9. Extend preservation to fair runs and property outcomes

After 5, 6 and 7, extend 4a, 4b and the IR validation coverage and replay
proofs to the remaining agreed scope, including compound constants and
mixed requests. No admissions. The
[safety comparison](../formal/Pipeline/Pipeline/Lowering/Transfer.lean#L64-L70)
omits fairness and the IR stores [properties as JSON](../formal/SpockIR/SpockIR/Syntax.lean#L203-L219).
Specify decoding and prove source, typed and IR agreement on enabled and
counting steps, fair runs and each property outcome. Reject a weak-to-strong
IR change with identical safety fields. Run C4 fairness and vacuity,
including no fair extension, a genuine violation and mixed unsupported
goals. Withhold dependent verdicts for unsupported views (#255) or missing
closure and trigger evidence (#163). Require coverage of the agreed #249
scope with every exclusion independently named in step 8.

## Acceptance across steps

Run hosted `whole-model-refusals` on the [pinned identities](../research/translation-gaps/inventory.jsonl).
Count each once, with first refusal or full admission. For promotion
also run the unfiltered current corpus, reporting the [29 Spock 0.18
additions and history baseline](../formal/Pipeline/justfile#L146-L174)
separately from the pinned denominator. Exercise both sides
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
