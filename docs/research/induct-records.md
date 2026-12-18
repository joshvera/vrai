# F0019 records and matches, #440 review

## Parked at checkpoint 373 for #538

The last proof commit is `2fa906187`. Checkpoints 370–373 follow
`b50399194` and include the whole-bodies merge `9f42bc959`. The local
records gate verified 721 axiom reports. The differential for
`b50399194` found no unknown disagreement in 800 programs.

**Next step for cp374.** In [BodyRecordRoles.lean](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordRoles.lean),
derive the selected tuple child's entry frame from its parent. Use
`PatternPath.tupleReplay` at `ps.zip cs = pre ++ (p,t) :: rest` to
recover the checked prefix and the child's actual input. Apply
`tuplePrefixBudget` to the parent scan and `BodyStmt.Guard.tupleLayout`
to the parent layout. Feed the prefix run, ordered lookups, layouts
and budget to `tuplePrefixFrame`. Keep the returned `r.cx` and
`letEnv r.lets Γ` together with the child check, replay and remaining
fuel. Exercise it on a nested component after a binding.

**Open obligations.** Derive prefix lookups and sibling role intervals
by induction. Earlier bindings may change the current locals. Carry
the selected role from the recording start to the pattern and from
its result to the final read, including repeated visits and scoped
alternatives. Discharge the scrutinee, sibling and body premises of
`Visit.shortRole`. Establish payload agreement for constructor hits
without assuming stable constructor tables. Integrate the resulting
lookups and frames into value and action arm translation and the
general records and matches soundness proof.

## Interface change request for #511 and #440

ICR #7 is READY at `2e376810` (scalar35). Merge `432fb319` brought in
the #440 reconciliation at `471ff780`, including #511. Merge `4d9a1d56`
added the reviewed [rule inventory](whole-body-rules.md).
`stepMatch` derives ordinary mode from the selected site. `predicatePlan`
carries that mode through the checked right-hand side to `valueReads`.
The arm and guard proofs use `matchPat .testing`. Destructuring lets
use `matchBinding`. The scan excludes guarded value matches through
[`Scanned.notGuarded`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L950).

The following request describes the pre-merge conflict.

At `ba16083b` this lane includes `codex/whole-bodies` through `2663a6ba`,
including the move of the open expression cases out of the gate.
Merging main at `ec9711a2` conflicts in the translator's `Expr.lean`,
`Pattern.lean` and `Fuel.lean`, and in the checker's `Base.lean`.
The conflict affects the frozen statement transition even after
resolving the overlapping lines.

### Counterexample

Take an ordinary value let with pattern `.mk .wild sp`, right-hand
side `true`, no earlier binding for `_` and positive pattern fuel.
[The checker on main](https://github.com/vrai-lang/vrai/blob/ec9711a2/formal/Surface/Surface/Check/Expr.lean#L2248)
writes `_ : Bool`. At the [let call on main](https://github.com/vrai-lang/vrai/blob/ec9711a2/formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L701),
[`matchPat .binding`](https://github.com/vrai-lang/vrai/blob/ec9711a2/formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean#L113)
returns `lets := []` and the input context. In #440,
[`matchBinding`](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean#L200)
defines the source name `_`, so the two results already differ before
the next statement. An empty tuple similarly requires the internal
`(tuple)` slot. A non-path action binding also needs `(step)`.

The [records let proof](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordLets.lean#L16)
uses `PatternChild.matched` and `BodyBindings.valueReads`.
[Move.pattern and Move.bound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean#L407)
require the exact `matchBinding` result. Substituting the result of
`matchPat .binding` loses the required write. This source comparison covers the two transitions.
It leaves whole-model behavior untested.

There is a separate type mismatch in [Move.matching](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean#L421)
and [GuardCases.pattern](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyFamilySound.lean#L197).
They pass a natural number as the first explicit argument of `matchPat`.
[Main](https://github.com/vrai-lang/vrai/blob/ec9711a2/formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean#L107)
expects `PatternUse` there and also threads it through `subPats`.

### Proposed change and impact

Please reconcile #511 in the shared #440 lane. Keep the ordered writes
of `matchBinding` for ordinary and action destructuring, including the
#509 rule that a constructor spelling can bind a local. Specify
`.testing` for guards, arm tests and their recursive projections in
the shared judgments and lemmas. Verify the transitions with a wildcard,
a tuple containing a constructor-named local, and a tuple action result.
The suffix must use the lets and context returned by the chosen operation.

Recheck the shared checker inversions as part of that integration.
Main now [checks guarded value matches](https://github.com/vrai-lang/vrai/blob/ec9711a2/formal/Surface/Surface/Check/Expr.lean#L986).
The [expression proof](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCases.lean#L354)
currently derives a contradiction from checker success alone.
The existing [scan refusal](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L505)
still excludes that case. No wider selection or new limit is requested.
After review the records lane can adopt the shared testing signature
and resume checking the flat and ordered arm proofs.

## Regression for a missing arm binding

At `14db5ca1`, consider a single-field state with an identity successor,
no predicates and this initializer, shown as source for the graph fixture.

```spock
State { x: match (false, 7) { (true, y) | (false, _) => y } }
```

The control changes just the wildcard to `y`. The
[paired graph test](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L50)
in `experimental-whole-batch` checks rejection of the wildcard.
For the control it checks selection of
`State::init` and `State::next`, the local resolution of `y` at 159–160,
the limit scan and state layout. It tests the exact initializer call in
[`First`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L27).
The [hosted run at `75ee0472`](https://github.com/vrai-lang/vrai/actions/runs/49978020821/job/154052093808)
reproduced both outcomes. The control translated. The wildcard case
returned `translator: no local y`. This is executable evidence. The
proposed `RequestFrame` has no Lean definition at this revision.

The same run later failed in `whole-model-refusals` with
`missing bound explicit_end`, also seen on the
[base](https://github.com/vrai-lang/vrai/actions/runs/49977494178).
The subsequent merge includes the upstream bound lookup repair `97ee08b1`.

Before the fix, the two checkers and translator behaved as follows.

1. [`patternAt`](../../formal/Surface/Surface/Check/Expr.lean#L2535)
   binds the first alternative's names in the arm scope. Later alternatives
   check each name they encounter against that list. A wildcard checks
   nothing. The [loop](../../formal/Surface/Surface/Check/Expr.lean#L2595)
   never checks that every first binding was encountered. The arm covers
   both Boolean heads. Its body is checked once with `y : Int` in scope.
   The [Rust lowering loop](../../spock/crates/spock_types/src/lower.rs#L6499)
   also looks up encountered names without checking for omissions.
2. [`sequential`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L185)
   expands the top-level alternative. Neither tuple contains an alternative.
   Each body visit reads the same recorded local. There is no nested
   alternative, refutable let, conflicting site or exhausted budget here.
3. [`trArmsSeq`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L806)
   translates both branches from the original context. The first Boolean
   test is conditional. The second [pattern result](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean#L101)
   has no let for `y`. Its body therefore lacks the lookup required by
   [`trPath`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L491).
   Choosing the first pattern's context for that body would hide the error.

The [rule inventory](whole-body-rules.md#patterns-domains-and-steps)
requires equal bindings. The checker repair in `d82fcd4d` checks later
alternatives in fresh scopes and requires each name exactly once with
its original type. The follow-up `6a6f523f` rejects duplicate named fields
before a later subpattern can overwrite an earlier result.
The induction no longer assumes binding agreement.
Recovering it from the checker equation for the expanded bodies remains
part of the match cases.

## Checkpoint 1

[`BodyRecords`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecords.lean)
is built by `experimental-whole-batch`, which
[audits the original 29 theorems](../../formal/Pipeline/scripts/WholeBodyRecordsTest.lean).
The two strong inductions use the
successful checker equation at decreasing depth. Round 9 uses the
[statement interface](induct-stmt.md) directly. `ValuePath` and
`PatternPath` start at `StmtReached` suffixes, including their actual
`Move` transitions. The step case consumes `ActionReached`. The let
case uses `matchBinding` and `BodyBindings.valueReads` for the ordered
source and internal writes. Extending the paths to every recursive
child and deriving all the target frames remain open.

`committedVisit` connects an entry and its final signature
to [`checkedReached`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean)
in the selected run. It uses the positional visit
for coverage. [`BodySound.dispatch`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDispatch.lean)
supplies the committed visit for the item, unit, signature and block
entry. The [checker lemmas](checker-lemmas.md) establish coverage,
declaration preservation and stability of the input for replay.

The named lemmas cover the empty product and row, nullary injection,
component and field translation, bound lookup and range membership,
pattern leaves, empty suffixes, alternative expansion and composition.
Composition uses the actual pattern result, including its ordered lets and
context.

## Checkpoint 2

This checkpoint proves how to compose the checked children. The parent
induction must still provide the occurrence reads, budgets and children
listed below. The results do not yet imply `checkedSound`. No case
adds a premise to #440 or changes the scan.

The five [checkpoint 1 drafts](https://github.com/vrai-lang/vrai/blob/b38b1c40cf578e541a6d41cfe3c3b57626ba8352/formal/Pipeline/scripts/WholeBodyRecordsOpen.lean)
had 29 holes. The table accounts for them by case. A conditional lemma
leaves its hypotheses to prove at the selected visit. Retiring the
drafts closes none of those hypotheses.

| Draft cases | Composition proved | Remaining work at the selected checker run |
| --- | --- | --- |
| Patterns (8) | [Guards](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordGuards.lean) uses the shared checker induction for Boolean and integer tests, paths, positional and named fields, and nested tuples. `LiteralTree.lookups` needs no constructor table. `guardPlan` returns the scope and lets of the same result as its test. | Supply the expression laws. Checkpoint 3 derives `GuardTypeAt` from selected storage. Outside guards, derive constructor lookup agreement for each arm. `BitPattern` and `NestedAlternative` remain scanner refusals. |
| Conversion, empty and nonempty tuples, component, stored and derived fields (6) | [BodyExpr.Cases.translate](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCases.lean) uses the smaller checker runs for tuple elements, selection by index and stored projections. The scan excludes guarded matches via `Scanned.notGuarded`. | Prove the observation and fuel laws, `meet` at conversions, and the selected call on a derived receiver. |
| Construction and update (4) | [Rows](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordRows.lean) builds declaration-order slots for explicit children, ordinary visible locals, nullary constructors and inherited fields. `rowTerm` in the shared expression induction and the record family distinguish an absent, variable or computed base. `namedVariant` injects a named row. | Recover declaration arity and field reads. Supply explicit children under the base binder when required. Handle receiver and Nat shorthands separately and prove the applicable shorthand and option limits. |
| Constructor paths and calls (4) | [Constructors](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordConstructors.lean) derives the slot from the payload table and injects at any index. `Arguments` pairs each destination with one positional argument. `genericNullary`, `positional` and `inferredSome` keep recorded resolution separate from inference. | Recover the correct instance owner, final resolution, layouts and argument children. Show that a declared callee takes precedence over the spelling `Some`. |
| Value matches (2) | The [ordered](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Match.lean) and [flat](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Flat.lean) value rules compose the selected body terms. `expandAt` preserves source order. | Restore the original positions after first-arm inference and sibling joins. Build the coverage and ordered derivations, including completed flat refusal before retry. |
| Predicate lets (2) | [predicatePlan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordLets.lean) uses the actual annotation, right-hand side and pattern runs. `RhsChildren.translate` supplies the name or recursive destructuring plan. `valueReads` identifies the ordered writes including the internal tuple name. | Instantiate `LetLookups` and the right-hand side induction at the reached suffix. |
| Step matches (2) | [Actions](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordActions.lean) recovers every enter, pattern, step branch, leave and final exhaustiveness check from `ActionReached`. Each expansion retains that arm's origin. `sequentialStep` covers direct ordered dispatch. [flatStep](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordFlat.lean) composes indexed tests and payload bindings. | Derive `OrderedSteps` and `FlatChild` from the scan and branch induction. Relate later alternatives' temporary scopes to the exported bindings using the checker run. Prove retry after a refused constructor probe, excluding exhaustion. |
| Range field (1) | [Bounds](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordBounds.lean) inverts both bound writes. `scannedRange` uses the retained expression at fuel 998, in its own unit and owner. Only the upper adjustment can be pending. | Recover the type visits and cache preservation through the final state, follow the field through the generated invariant scan and supply each bound expression child. |

`experimental-whole-batch` builds the seven modules and runs
[WholeBodyRecordsTest](../../formal/Pipeline/scripts/WholeBodyRecordsTest.lean).
It checks a nested literal pattern and audits 51 named results for
dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
The three whole models remain regression checks.

## Checkpoint 3

This step connects constructor probes to checked step arms. The
[alternative trace](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordAlternatives.lean)
starts with the first pattern's actual scope change. For each later
alternative it records entry, the check against those exported names,
the count in the new scope and exit. A name in the outer scope cannot
satisfy this count. The trace says each requested name occurs once.
For a bare path that misses the constructor lookup without changing
the state, `checkedBoundName` recovers the type comparison and the
actual write. `AlternativeRuns.boundName` uses the fresh scope and
`exportLookup` to prove agreement for all local type reads.

`AlternativeRuns.product` replays the checked alternative without the
export constraint, retaining the exact pattern result and final state.
The induction carries typed local writes through nested tuples with
wildcards, Boolean and integer tests, and binding paths. `ProductSites`
requires a checker and translator constructor miss for each such path,
at the prefix produced by the preceding children. With the layout and
scan, `AlternativeRuns.productArm` applies the ordinary arm proof.
For a suffix of these alternatives, `AlternativeRuns.restore` shows
that every scope exit restores the scopes after the first alternative.
The checker retains the pattern roles recorded in later alternatives.
`AlternativeRuns.bodyReads` relates the head of that suffix to the
body state by visible type lookup, including names inherited from
outer scopes. The gate tests permuted bindings over arbitrary outer
locals. Constructor tests and their payload fields still need the corresponding
replay and lookup facts.

`ArmRuns.selected` follows a successful `ctorArm` through nested
alternatives to a single pattern with the same bindings and body.
`Origin` retains the source arm and the state at which the body ran.
`CheckedHead` recovers a pattern visit at a smaller or equal checker
depth. The temporary scope of a later alternative is never used as
the checker's starting state for that body.

[Flat dispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordFlat.lean)
recovers every payload layout by index, including wildcard arms with
no constructor path. `FirstRefusal` records successful earlier children
and the first failed probe. `flatFailure` propagates exhaustion.
`retryStep` uses the original arms after a completed refusal. The
[probe induction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordProbes.lean)
lets `flatDispatch` derive this split from the constructor order and
the body induction at successful visits. It requires no child for a
constructor past the first refusal. The gate checks a wildcard at
one and two units of probe fuel, a refusal before a later wildcard,
and two names exported in different orders.

The remaining step-match obligations are to relate each visited probe
to the scan and its fuel, establish typed binding agreement at each
pattern result, and apply the branch induction under those lets.
The value-match join and the other checkpoint 2 obligations remain open.

## Checkpoint 4

[Step-arm sites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordArmSites.lean)
recover the selected action's result bound at dispatch. They follow the
committed statement prefix, scrutinee and scoped branches up to a given
source position. A second cut runs from the pattern result through the
branch, remaining arms, exhaustiveness and enclosing block to the final
tables. This accounts for allocations on both sides of the pattern.
`stepArmLookups` gives constructor agreement at that occurrence and
retains the actual checker state passed to the body. `stepArmPlan` turns
the pattern scan, fuel bound and scrutinee layout into a successful test
with ready lets. This covers ordinary source patterns. The expanded
alternatives still need their own visits.

[Value arms](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordValueArms.lean)
start at a recorded `Visit`. `valueMatch` recovers the scrutinee, any
context probes, the scoped checks in inference order, the sibling join
and the exhaustiveness check. Both the trace and `armStart` use
`Check.needsContext` at full checker depth. The pattern and body
use the remaining depth. `InferenceOrder.perm` and `ValueRuns.indices`
show that each source index occurs once. `ValueRuns.source` recovers
the checked pattern and body at a given position in the restored list.
The `plain` field comes from the first source position. The
regression promotes the third arm ahead of two earlier arms, with
equal values at two positions.

The next obligations include extracting the arm scans and budgets,
proving the branch frame after the pattern lets, and using the value
join to type each translated branch. The shared layout proof now covers
literal range endpoints. Computed endpoints and the other open cases in
checkpoint 2 remain.

`experimental-whole-batch` builds twelve records modules and audits 80
public results.

## Checkpoint 5

[Value-arm layouts](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordValueArms.lean)
follow the checker's sibling join through nested products and the
outer expected-value conversion. `BeforeRow` records every scoped
check before a source index in inference order. It fixes both the
state and the expected type at the next arm, even when identical
expressions occur at different indices. `InferenceOrder.state`
proves that probing for the first independent arm leaves the
scrutinee’s checker state unchanged.

[Ordered translation](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordOrdered.lean)
follows the queue from the original arms. Each expansion spends a
step and keeps the source pattern's post-state for the body. A
conditional test can reach the suffix. An unconditional test ends
the proof there. `orderedValues` builds `Families.Matching.Ordered`
from the fuel, pattern and child proofs for visited arms. The child
gets the lets and context returned by that test. A gate example
expands two nested alternatives and retains the original suffix.

[Value-arm sites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordValueSites.lean)
use the checker's allocation and recording bounds at the enclosing
expression, then follow the scrutinee, context probes and earlier
arms to the pattern. The body, later arms and exhaustiveness check
supply the other side of the table comparison. `ValuePath.room`
accounts for the recording wrappers along the expression path.
`valueArmPlan` transfers the frame with the scrutinee temporary
through scope entry and the actual pattern lets.

Both value and [step sites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordArmSites.lean)
use `Guard.orderedFacts` for the original source pattern. On success,
`ArmScan.lookups` gives constructor agreement at the scanned fuel.
On failure, `ArmScan.failure` gives a named limit and the site of
the failing subpattern. A missing constructor recording is excluded.

[Value dispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordValueDispatch.lean)
zips the constructor and payload tables after proving their lengths
agree. Each successful probe gives the checked source arm through
`selectedLeaf` and `valueSelected`. The next constructor inherits
only the temporary for the remaining sum. `valueChainResult` stops
at the first refusal, so the child induction covers only visited
branches. `flatValueDispatch` distinguishes a whole-value binder,
an empty constructor list and a failed probe. Retry requires the
probe to have finished. `sequentialValue` handles a nonvariant
scrutinee directly.

[Payload projections](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordPayloads.lean)
use indices from the positional zip or the named field search.
`payloadReady` proves that earlier field lets preserve the generated
payload variable. `actionPayload` covers the action case, which
omits that variable when there are no bindings. The gate checks
a shorthand followed by a renamed field in reverse declaration
order and a second constructor that runs out of fuel after the
first succeeds.

[Pattern replay](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordReplay.lean)
takes a successful check against the first alternative's exports
and derives the ordinary check at exactly the same input, result
and output state. The gate applies it to a later tuple alternative
and retains the evidence that every export occurs in its fresh scope.

The enclosing value visit still needs the index and table bounds,
the recorded scrutinee type and the frame before each arm. Both
dispatch strategies need scan and fuel evidence for the visited
prefix, including expanded alternatives, and the child induction
under the resulting bindings. The other open checkpoint 2 cases
remain.

`experimental-whole-batch` includes seventeen records modules and
checks the axiom reports for 104 public results.

## Checkpoint 6

[Pattern replay](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordReplay.lean)
now follows the ordered queue for both kinds of match. At each expansion
the checker depth and translator fuel both decrease. Skipping a
conditional head spends translator fuel alone. `QueueAt.sites` retains
the check of each remaining alternative, including its export constraint,
fresh scope and table bounds. The first alternative inherits its parent's
constraint. Each later one starts at its own scope entry.

[Step matches](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordArmSites.lean)
recover the source occurrence from the selected action and its checked
scrutinee. [Value matches](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordValueSites.lean)
use the source index and the checker's inference order. Both proofs
derive constructor reads from the alternative's own check. Step tests
read `c.matchVar`. Value tests read `c.temp "ms"` in `c.deeper`.

[Ordered queues](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordQueues.lean)
supply the `OrderedSteps` and `OrderedInput` arguments or exhibit a
reachable limit. A zero queue budget points to the scrutinee. A failed
pattern scan retains the actual problem, limit tag and subpattern span.
The branch induction uses the original checked body and the exact lets
and context returned by the selected test. It never needs a branch
after an unconditional test.

These are local results. They still need a connection to the enclosing
match scan, including the first flat refusal. The body induction must
transport the original bindings to the selected alternative. The
scrutinee recording and layout, and the enclosing value visit's index
and table bounds, also remain to be proved.

[WholeBodyRecordsTest](../../formal/Pipeline/scripts/WholeBodyRecordsTest.lean)
checks the second alternative after a conditional first test and a
fuel failure at the second pattern's span. At checkpoint 6 the gate
included eighteen records modules and audited 115 public results.

## Step scrutinee storage and dispatch

[Step storage](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordStorage.lean)
counts the scrutinee at the end of the selected statement prefix.
The declaration walk has room for one occurrence of this expression
key. The prefix leaves the slot free and all source arms preserve
the write, including arms that translation skips. The result supplies
`Slots.committed` with its local proof. `stepScrutineeRead` recovers
the declaration key through the same statement path. Since the
checker supplies no expected type, the final read agrees exactly
with the type passed to the arm loop.

[Step dispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordQueues.lean)
uses that read for both strategies. `orderedStepMatch` supplies a
translation or a queue limit for a nonvariant or whole-value binder.
`flatStepMatch` derives payload readiness at each visited constructor
and only invokes the ordered induction on a completed refusal.
The failure result retains the first rejected probe and locates
fuel exhaustion in a checked alternative. Both proofs require the
scrutinee term and layout and the smaller body translations.

[Flat probe fuel](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordProbeFuel.lean)
relates the translator to the shared `ArmPlan.probe`. A constructor
miss skips the same pattern in both searches. `spentArm` identifies
the first arm and nested alternative reached with zero fuel. Each
earlier arm and alternative must have missed. `scannedExhaustion`
recovers the enclosing body and the exhausted pattern's own span.
`probeExhausted` proves that either search exhausts its fuel exactly
when the other does. The step and value proofs recover the recorded
branch through `ArmLeaf.origin` and `ArmLeaf.valueBranch`.

At checkpoint 7 the gate checks a nested alternative after two misses,
with a later wildcard available. At two units the scanner reports the
inner span and the translator exhausts its fuel. At three the same
branch succeeds. The gate audits 128 public results in twenty modules.

## Flat constructor selection and retry

[Probe selection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordProbeSelection.lean)
relates the scanner's field tests to the translator's positional and
named projections. The named case uses the same first field even if
names repeat. A payload binder succeeds precisely when its path does
not resolve to a constructor at the field's checked type. `probeSelected`
recovers the same body. `probeRetry` distinguishes a missing arm or
nonflat payload from exhausted fuel.

The step plan retains the earlier selected bodies in constructor order.
`ProbeAt.stepReaches` places the selected action at the original budget.
`StepSpent.issue` maps exhaustion to `.bodyFuel` at the checked pattern.
`FirstRefusal.ordered` recovers the original ordered plan after that
prefix on a completed refusal.

[Value constructor chains](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordValuePlan.lean)
recover the constructor index from the successful prefix in the zipped
payload table. Each right branch extends the environment with the
remaining sum. With `k+1` units for the scrutinee, `ValueChain.reaches`
places the selected body at `k` and `ValueChain.issue` locates a spent
alternative at its own span. A successful run excludes that issue.
`ValueRetry.scan` keeps earlier flat bodies and recovers the ordered
queue from the first source arm at `k+1`.

[Enclosing scans](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordMatchScan.lean)
recover the scrutinee and plan at the recorded type. `stepMatchScan`
uses the selected statement tail. `valueMatchScan` takes a local value
scan and a site without a recorded conversion. Clearing target names
preserves constructor resolution even in nested alternatives.
At `6daf8dac`, `scannedValueDispatch` requires the recorded scrutinee
type, its layout and a successful `ctorInfo` lookup. It passes smaller
scans to the scrutinee and payload inductions and recovers the ordered
scan on ordinary refusal. A Boolean scrutinee fails that lookup even
when the first arm is a wildcard.

At checkpoint 8 the gate audits 148 public results in 23 modules. It
checks a second constructor after a success, exhaustion inside an
alternative, an ordered retry for `Some(None)`, and the two different
child budgets of an enclosing value match.

## Checkpoint 9

[Ordered scans](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordQueueScan.lean)
follow the actual `QueueAt` derivation. Expansion spends one unit before
testing any alternative. Only a successful conditional `matchPat` can
advance to the next arm. A wildcard or a name binding the whole value
cannot produce that result. `QueueAt.reaches` recovers the body at its
remaining budget. `QueueLimit.issue` preserves the failing pattern's
location and limit through each earlier test, including a nested failure
when the scanner has cleared the target locals.

`scannedValueQueue` supplies the ordered input from the successful run
and the child induction at the exact returned context and let bindings.
`scannedStepMatch` uses the selected statement tail for both strategies.
`FirstRefusal.scan` keeps the earlier action terms in their original
environment. Only the constructor tests are needed to recover the
ordered suffix. A spent probe or failed queue contradicts the selected
scan. The remaining step hypotheses are the checked scrutinee, its
layout, and the smaller translations.

The gate audits 156 public results in 24 records modules. It checks
conditional fallthrough from `None` to a whole-value binder, the inner
span of a spent alternative, and ordered step retry after translating
the first constructor.

## Shared value match induction at 1c4ba8ea

`valueMatchStart` derives both budgets from the enclosing scan. Even an
empty arm list requires one unit for the match and one for its scrutinee.
The gate rules out a successful scan at one unit.

[`scannedValueMatch` at 1c4ba8ea](https://github.com/vrai-lang/vrai/blob/1c4ba8ea78407af16498d28bccd1862da426b9d6/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordQueueScan.lean#L281)
uses the actual scrutinee call in `valueMatch` and extends the checked
path with `ValuePath.scrutinee`. The smaller
induction supplies the recorded type, layout and term before arm
inference reorders the queue. Nonvariants use the ordered proof directly.
Variants also use that proof when constructor dispatch retries. The
remaining inputs include the enclosing scan, the type and table facts
at the visit, and the translations at the smaller budgets.

The [records gate](../../formal/Pipeline/scripts/WholeBodyRecordsTest.lean)
applies the shared induction to a checked visit for `match true { _ => false }`.
The Boolean rules out the payload case and the ordered plan reaches the
body once. With the same wildcard, `Option Bool` visits both payloads.
The gate also runs the checker, scan and translator on the Boolean
expression. Four units suffice. At three the scan reports `BodyFuel`
at `false` and translation exhausts its fuel.

## Checkpoint 10

[Local scans](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordLocalScan.lean)
follow all nine constructors of `ValuePath`. The four statement entries
use the selected block scan. The five child edges follow a scrutinee,
stored field, tuple projection, explicit first record field or tuple
element. The tuple index comes from the length of the checked prefix,
including when the same expression occurs twice.

`ValuePath.scanned` applies when the expected-type visitor does not
handle the literal immediately and the action probe has no bound key.
Both conditions hold by construction for a match. A let annotation
mentioning `Nat` spends two units on the destination and expected type.
`ValuePath.matchScan` keeps this difference between the checked path
and scan, including at the scrutinee.

The gate audits 160 results in 25 modules. The Boolean wildcard proof
now obtains its enclosing scan from the selected path. In a tuple with
the match second, the scanner needs seven units without a destination
and nine with a `Nat` first component. One unit less in each case fails
at the wildcard body. The destination translator also succeeds at nine
and exhausts its fuel at eight.

## Value translation after a destination charge

`scannedValueMatch` now accepts the value budget recovered by
`ValuePath.matchScan` even when a destination has spent two units.
The checked visit still fixes the source branch and the pattern run.
The inequality between the two budgets gives `QueueAt.lookups` enough
checker depth for each alternative. The smaller translation and scan
budgets agree in both the constructor and ordered proofs.

The gate applies this induction to the Boolean wildcard at arbitrary
path fuel. It derives the body budget from `expectedValueStart` and
checks that translation succeeds at the recovered scan budget. The
audit at that point covered 161 results.

## Checkpoint 11

`valueScrutineeRead` derives the final type lookup from the selected
`Visit` and the actual scrutinee check. The same proof covers both
dispatch strategies. `scannedValueMatch` now asks the scrutinee
induction for its layout and translation at the scanner's budget.
It obtains the type lookup before choosing a strategy.

`ValueSlot` follows the recorded write through all five expression
edges of `ValuePath`. For a tuple it checks the prefix run before
saving the slot and protects the write through the remaining elements.
For the first explicit struct field it resolves the owner through
`Self` or the scoped name and checks the field against its declared
type. The occurrence count excludes a second write in a sibling or
parent. The four statement cases then use the selected entry, its
ordered statements and its scope exit. A let uses `letPatternAt`.
An action return uses the recorded negative action probe.

The gate exercises a match in a second tuple element. The Boolean
wildcard control no longer supplies its scrutinee lookup. The audit
covers 168 results in 27 modules. The enclosing target type, table
facts, and general child translations at the smaller budget remain open.

## Checkpoint 12

`Visit.target` derives the target layout at any of the five enclosing
forms from the committed type slot and compatibility with the checked
result. The scrutinee has no expected type, so its recorded type is
exact. `scannedSiteLayout` obtains its layout and site check from the
scan and restores the translator's locals. `Visit.scrutinee` then
packages its body run, recording wrappers and path in a child visit.

The child of `scannedValueMatch` receives that visit at path fuel
minus one and its scan at translation fuel minus one. It only owes
translation at the latter budget. The gate's Boolean wildcard proof
uses the child visit and supplies neither type lookup nor layout.
The audit covers 171 results. General child translations and the
index and table premises remain open.

## Step layout and value input bounds

`scannedStepMatch` uses the recorded scrutinee and the selected scan to
derive its source site and layout once, before the constructor lookup.
The gate checks a Boolean action match with arbitrary arms. The only
branch translations in that control are the ordered children.

`ValuePath.index` follows each statement head from the selected
declaration and tracks bounds as the checker allocates types. A return
inherits the result bound at dispatch. Component expectations come
from the actual zipped tuple checks. An earlier component can increase
the allocation bound. A struct field uses its row at the checker input.
The shared value induction now derives both input bounds. The gate
covers 173 results in 28 modules. The next table obligation is to
preserve the tables after the match body through the final state.

## Checkpoint 13

`suffixTables` follows the selected definition through the checked
statement suffix, scope exit, restoration of the unit and any
substitution, and later visits. `Visit.tables` follows each of the
four statement roots and five expression edges to the state just
after the selected body. The tuple and struct cases share the same
checker runs as the slot proof.

`scannedValueMatch` and its Boolean wildcard control now derive table
preservation from the selected visit. The audit covers 177 results
in 29 modules. The translation still needs the appropriate expected
type path and translations of the children at their smaller budgets.

After merging `whole-bodies` at `75f4daa6`, the proofs use
`signatureAt`, `callableTables`, `afterHead`, `ordinarySuffixRun` and
`fromOrdinarySuffix` for the shared parts of the declaration and
statement history.

## Checkpoint 14

`Visit.operandRead` and `Visit.operand` support both the scrutinee and
a tuple projection base. `scannedComponent` obtains the tuple type
from the checker, rules out an immediate bit-vector translation,
and gives the child a checked visit and its scan. Both path fuel
and translation fuel decrease by two. The proof derives the index
and element layout, then uses the child's expected-type translation.

The gate checks the projection of the second element of a pair
containing a Boolean wildcard match. Scan and translation succeed at
nine units and exhaust at eight. The audit covers 181 results.

## Checkpoint 15

`scannedTuple` traverses the checked elements in order. Each recursive
call gets its actual visit after the checked prefix, the expectation
from the zipped input, and a scan at the smaller translation budget.
`tupleBudget` also proves there is fuel for the final empty list.
`scannedBool` discharges Boolean leaves at this budget.

`PreservesTuplePrefix` remains a checker obligation for elements with a
successor. It asks that the body and owner survive that element's
actual check. The unit and recording flag follow from the checker
effects. The gate composes the projection, tuple and Boolean proofs
on a singleton, which needs no such preservation fact. It also uses
the Boolean leaf for the wildcard match scrutinee. The audit covers
186 results in 30 modules.

## Checkpoint 16

`ScanCases.translate` applies `bodyInduction` to the selected visit.
The motive quantifies separately over path fuel and scan fuel.
The Boolean leaf, tuple, projection and match rules now share this
recursion. A guarded match contradicts the successful scan. The
ordinary match case calls the induction hypothesis on the scrutinee,
including when another match or a projection occurs there.
`ScanCases.atMatch` starts from the selected visit and recovers
the budget. It produces both a value and an expected-type translation
at their respective budgets.

This is a conditional result. `ScanCases` lists the open obligations
for recorded conversions, the other expression forms, scope
preservation between tuple elements and translations of arm bodies.
The latter still see the source branch, the scan at its budget, and
the actual payload or pattern context. The new gate control uses those
shared obligations for a match on a projected tuple containing another
match. It supplies no separate scrutinee translations. The local audit
covers 189 results in 31 modules.

## Checkpoint 17

`fieldRun` separates the stored and derived cases of the actual
checker run. On a stored hit, `scannedField` transports the owner's
row to the final table, derives the first matching index and its
layout, and uses the scan to rule out an inherited resolution at
the field span. The induction supplies the base at two fewer units
of fuel. No field lookup or translation of the base is an input to
`ScanCases.translate`. The derived case remains open with its actual
lookup miss, function key and resolution write.

The gate checks a Boolean field following a Nat field on a local
record. Both the scan and translation succeed at four units and
exhaust at three. Inserting an unrelated resolution at the field
span gives `siteConflict`. The local audit covers 192 results in
32 modules.

## Checkpoint 18

`ValueBranch.sourceRun` traces an expanded alternative to a single
source row. The row includes the inference order, the actual pattern
result, the body checked from that result and the layout of its value.
`ValueBranch.atExpected` uses the successful expected-type scan to
recover the budget for an unconverted Boolean arm. Both strategies
in `ScanCases.translate` now ask for the remaining bodies through
`PendingArm` in the exact payload or ordered pattern context.

`booleanArms` discharges both sets of arm obligations when every
source body is an unconverted Boolean literal. The Boolean wildcard
control uses it without a separate proof of the selected body.
A second control checks and translates `None | Some(_) => true`
and checks both branches and the right payload binding. The local
audit covers 197 results in 33 modules.

## Checkpoint 19

`scannedSelf` obtains the receiver variable and its layout from the
checked scope. `DerivedRun.notStoredSelf` excludes a derived call for
a declared field of that receiver. The shared induction now covers
the receiver leaf. The Boolean and receiver proofs both use the
positive budget from `valueRoom`.

The gate composes these results for a match on a stored receiver
field with unconverted Boolean arms. The declaration and the absence
of conversions are explicit. The proof derives the local scan, the
field index, the receiver binding and all child translations. The
local audit covers 200 results in 33 modules.

## Checkpoint 20

`ScopeValue.preserves` follows successful receiver, Boolean, field,
component and tuple runs, including the recording and expected-type
writes. Both stored projection and the resolution write for a derived
field preserve scope. This result concerns the checker state only.
It does not discharge derived function translation.

`closePrefix` removes the scope obligation for these forms from the
shared induction. Other earlier tuple elements still require scope
preservation from their checked visit. The gate proves translation
for arbitrary tuples of unconverted Boolean literals at the scan
budget without a separate scope assumption. The audit covers 202
results in 34 modules after merging `whole-bodies` at `f7fce1bb`.

## Checkpoint 21

The selected visit now supplies the interval from the end of the
expression body through recording, coercion, the remaining statements
and later visits. `Visit.during` keeps the resolution history as well
as the declaration tables. `Visit.survives` supplies the instance
owner after the expression.

`DerivedRun.committed` follows the checker's function write at the
field name span. `DerivedRun.read` uses the scan's clash check there.
A specialized write reads back the checked key. An ordinary write
either reads back that key or has an instance entry taking precedence.
The induction supplies this disjunction to the derived call case.
Call translation and agreement in the shadowing case remain open.

The gate uses `DerivedRead.present` to translate a field with an empty
resolution slot from the smaller induction alone, without a supplied
field table. The audit covers 208 results in 34 modules.

## Checkpoint 22

After merging `whole-bodies` at `371e61f9`, `Visit.noShadow` rules
out the shadowing alternative left at checkpoint 21. The committed
ordinary key has no instance resolutions at any span, including the
field name. `DerivedRun.read` now returns the checker's exact key.

For an unconverted derived field, `fieldCallScan` obtains the receiver
scan and the inline call scan at the same budget of `n - 1`. A stored
projection spends one further unit on `trAt`. The gate checks a
derived Boolean method on a local record. Scan and translation succeed
at five units and exhaust at four. At two the scan stops at the
receiver before entering the method.

`scannedDerived` discharges the field lookup, handler check, field
layouts and absence of a stored index. `ScanCases.derived` now asks
for `DerivedCall` at the smaller budget. It still needs agreement
between the translator's `derivedKey` and the checked method, the
receiver term and the inline result. The induction supplies the
actual receiver check, final row and layout, resolution and both
scans. The audit covers 212 results in 34 modules.

## Checkpoint 23

`scannedLocal` follows a single-segment path through the actual
checker scope, name write, later visits and the scanner's resolution
check. It proves both translations at the local budget, including
the receiver fallback for a path spelled `self`. A gate example uses
a local scrutinee with arbitrary Boolean-literal arms and independent
expression and path spans. It supplies no target variable or resolution.

For derived fields, `DerivedSite.receiver` also handles an unconverted
local or `self` at the call budget. The local name write survives
the later method name write. `PendingCall` asks for a receiver term
only in the remaining cases. The method key and inline result are
still open. The audit covers 216 results in 35 modules.

## Checkpoint 24

For both ordinary and generic paths, `Visit.pathRead` derives the
resolution at the name span from the selected checker run and the
local scan. It exposes the actual `noteRes` write between the prefix
and suffix of that check. `Visit.following` then carries the write
from the end of the visit to the final tables. A constant resolution
still has a declaration there. The gate checks that a generic path
requires at least two units and cannot read a function. The audit
covers 218 results in 35 modules.

Identifying the nullary constructor and its slot from the successful
checker branch remains separate from reading that resolution.

## Checkpoint 25

The unconverted generic value case now closes in `ScanCases.translate`.
`scannedGeneric` inverts qualification, instantiation, the constructor
search and the empty field check. The selected index is in bounds
because the name search succeeded. Subsequent specializations preserve
the row used by that search. `Visit.finalPathWrite` reads the actual
constructor resolution and `flatLayouts` gives the Boolean payload at
that index, even when siblings take fields.

The gate translates a match on a generic path with Boolean literal arms
at the local budget. The caller supplies no member existence, resolution,
layout or index premise. The audit covers 220 results in 36 modules.
Ordinary constructor paths still need the successful `resolveCtorAt`
branch and its index bound.

## Checkpoint 26

A singleton global registry hit identifies a real constructor in the
input state of a selected visit. `Visit.registry` uses the input
allocation bound from `ValuePath.index` and the preserved row in the
final registry. `Visit.resolvedIndex` follows `resolveCtorAt` for a
supplied successful lookup, including an expected type, no expected
type, a generic owner, an ordinary declaration and an alias. The
row is read in the state returned by the resolver.

The gate checks that even with no expected type the partial read
`cs[i]!` agrees with an actual slot. The audit covers 222 results
in 37 modules. The next step is to identify the resolver call in
the ordinary value path after the local, constant and atom cases.

## Checkpoint 27

For an unconverted ordinary path, `scannedPath` closes both locals
and nullary constructors. It follows the checker's actual branch order,
uses `Visit.resolvedIndex` in the constructor branch and checks the
fields at that index before applying the same injection proof as for
generic paths. The remaining `OtherValue` obligation for paths requires
a recorded constant or atom. `Visit.constantWrite` accounts for the
definition check that can occur after a constant's name is recorded.

The gate proves both translations for any checked path with a recorded
constructor. It supplies no resolver run or payload information.
The audit covers 224 results in 37 modules. Recorded conversions still
use the separate `meet` obligation.

## Checkpoint 28

`pathScope` proves that every successful ordinary path check leaves
the enclosing body and callable owner unchanged. This covers all
resolutions, including a lazy constant type check in its declaration
and an alias lookup during constructor resolution. The proof allows
writes to the type caches and resolution tables.

`ScopeValue.path` now discharges the lexical obligation for earlier
paths in tuples and beneath field or component access. The gate
translates arbitrary length tuples of unconverted locals and nullary
constructors without a supplied scope transition. The scope result
also applies to constants and atoms, whose translation remains
separate. The audit covers 226 results in 38 modules.

## Checkpoint 29

`exprMode` proves that every successful expression check preserves the
unit, callable owner, specialization flag and synthetic flag. It uses
the slot theorem at a specialized address above the current unit and
all recorded clashes. Ordinary declaration checks cannot target that
address. Only the mode equality is used, with no freshness or source
span assumption on the visit.

`closePrefix` now obtains the owner from each effective checker run.
For expressions outside `ScopeValue`, the remaining `PendingScope`
obligation is just equality of the two bodies. The audit covers 227
results in 39 modules.

## Checkpoint 30

`boundScope` follows an arbitrary endpoint through its temporary
constant body, expression check, display name and bound registration.
The body is restored by `withBody` and the owner by `exprMode`.
Both successful reuse and insertion preserve scope. The gate checks a
full range type at either inclusivity, passing the lower endpoint's
actual output state to the upper check. The audit covers 228 results.

## Checkpoint 31

`genericScope` covers successful generic constructor paths by induction
on type checking and instantiation depth. Written arguments may
include ranges. New instance allocation and alias expansion can change
the type tables while preserving the enclosing scope.

The tuple control now allows arbitrary mixtures of ordinary locals,
ordinary nullary constructors and generic nullary constructors. It
uses the component scans at their own budgets and requires neither
instance cache hits nor intermediate body equalities. The audit covers
229 results.

## Checkpoint 32

`patternBindings` follows a successful `patternAt` call at its actual
result and output state. With an open scope it can prepend locals to
the head only. This covers the constructor probe and binding fallback,
named and positional payloads, nested tuples, and or-patterns with the
checker's own export checks.

`AlternativeRuns.scope` restores the first alternative's body and
owner after every later alternative. The gate checks lookup equality
for any key without assuming that the rest of the checker state is
unchanged. `ValueRuns.scope` uses the same exit argument in inference
order, given scope preservation for the arm bodies. Applying it to a
whole match still requires the scrutinee, bodies and coverage check.
The audit covers 236 results in 40 modules.

## Checkpoint 33

`ScopeValue.match_` now closes a match in an earlier tuple position
when the scrutinee and arm bodies preserve scope by syntax. The proof
uses `valueMatchTrace` at the checker's actual expression body, the
chosen inference order, `ValueRuns.scope` and the coverage query.
The patterns can be arbitrary. The gate translates tuples of matches
on ordinary locals and nullary constructors with Boolean result arms,
without a supplied lexical transition or constructor table. The audit
covers 237 results.

## Checkpoint 34

`structChecks` inverts successful `structExprAt` runs into the struct
and named variant cases. It keeps the generic instantiation run when
one occurred, the declaration or constructor read, the source-ordered
field checks and the final spread or constructor recording. Field
names are distinct. Without a spread every declared name is present.

`RowChecks.atField` keeps both sides of an arbitrary written entry.
`RowChecks.scope` propagates scope over explicit fields and shorthand
lookups. The gate derives the base expression's input state and
expected struct type from an update with arbitrary fields. The audit
covers 240 results in 41 modules.

## Checkpoint 35

`Construction.scope` composes the actual owner, field and base
checks for a struct, or the constructor lookup, field checks and
resolution write for a named variant. The checker can update caches
and recordings. Only explicit values and the optional spread need
recursive scope proofs. `ScopeValue.struct` supplies them in the
tuple-prefix induction.

The gate checks a two-element tuple whose first element uses shorthand,
an explicit path and a computed spread. Its second element is arbitrary.
This establishes lexical preservation, with row translation still a
separate obligation. The audit covers 243 results.

## Checkpoint 36

`Visit.readDef` recovers the definition ID at the selected recording,
including under an expectation. `Visit.structLayout` transports the
struct row through actual field and spread checks and the suffix of the
recorded run. It gives the translator's layout and an indexed layout
for each declaration, including an empty tuple.

The update control needs no type read, declaration or layout from the
caller. It derives the same definition ID for the base expectation and
the final table. The audit covers 249 results in 42 modules.

## Checkpoint 37

For an unconverted struct, `structBudget` derives `n = k+2` from
the selected scan and layout. `RecordScan` retains every written
field's check at `k+1`, the scanner's actual declaration context for
reopening a child, and the spread's expected-type scan at `k+1`.
The proof rules out row failures using the shared record issue and
edge lemmas, including for shorthand fields.

The update control now recovers the base check and scan together,
for arbitrary overrides. The audit covers 251 results.

## Checkpoint 38

`RecordScan.written` connects a declaration-order search to its
source-order prefix, actual field check, suffix and matching scan.
Explicit fields recover a destination scan and shorthand fields
recover the identifier scan. The field returned by the checker's
name lookup stays explicit. Identifying it with every declaration
of that name would require a separate uniqueness argument.

`RecordScan.inherited` recovers a checked, scanned spread for any
missing declaration. The controls extract the explicit child after
an arbitrary prefix and exclude omitted fields without a spread.
The audit covers 253 results in 42 modules. Building the row term
and integrating construction into the value induction remain open.

## Checkpoint 39

`scannedUnwritten` proves both value and expected-layout translation
for an unconverted struct with no written entries. The empty record
uses completeness to exclude all field obligations. An update
requires just the spread term at the recovered budget and under
the actual checked expectation. Both variable and computed spreads
get all inherited projections from the layout.

The controls exercise an empty declaration after owner resolution
and invert an arbitrary override-free update. The latter still needs
the smaller spread translation. The audit covers 254 results.

## Checkpoint 40

`RecordScan.explicit` turns an ordinary field's destination scan
into a value scan two units smaller. The check, prefix, suffix
and the declaration found by the checker stay attached to that
occurrence. `fieldDestination` lifts a smaller `Ready` proof to
`trDest` when the conversion is recorded or the destination has
no nested Nat. This includes the top-level Nat conversion.

The range control takes arbitrary lower and upper identities from
a single declaration and supplies them unchanged to the child
check and the destination. The second control covers a Nat with
an arbitrary child term. This leaves immediate expressions and
unrecorded nested Nat conversions open. The audit covers 257 results.

## Checkpoint 41

`RecordScan.explicitFields` feeds the declaration-order row builder
with checked explicit occurrences. `ExplicitSite` contains the actual
source prefix, expression check, suffix, and destination scan. It keeps
the declaration requested by the translator and the one found by the
checker separate. Only a written entry needs a destination term.
A missing entry forces an actual spread.

The control uses the shared builder to derive both the `trFields`
result and exact component layout for arbitrary complete explicit
rows. The audit covers 259 results in 43 modules.

## Checkpoint 42

`closeExplicit` reduces ordinary destinations to smaller checked
values. An unconverted Boolean is discharged directly when the
two field types agree. `ExplicitSite.boolean` derives the Boolean
expectation and layout from the expression check. A separate lemma
identifies the two declarations under unique names. Uniqueness is
needed by the Boolean control, not added to the selection premise.

The gate assembles two Boolean fields written in reverse order,
with arbitrary values and spans and no supplied child translations.
Immediate bitvectors and nested Nat without a recording still need
destination proofs. The audit covers 264 results.

## Checkpoint 43

`scannedExplicit` derives `Ready` from a selected struct visit,
the source-order checker branches, and the remaining children.
`ExplicitRow` asks for a base translation only at the actual
spread check and expected-type scan. The translated base determines
whether the written entries use the original environment or the
one extended with the base temporary. Inherited slots require no
child terms in either branch.

The update control inverts the checker and leaves just the base
translation for arbitrary unconverted Boolean overrides when the
declaration names are unique. The audit covers 266 results.

## Checkpoint 44

`Visit.firstEntry` obtains the first explicit field's visit from
the actual owner resolution, field lookup and checker run. The path
fuel and the local budget each drop by four units. `closeFirstEntry`
uses the smaller value induction for such entries when they need
ordinary translation, including ranges. It applies only to a
construction without a spread or explicit type arguments.

The control translates a `Self` row with an arbitrary ordinary
expression in its sole range field. Both endpoints are retained.
The only child proof supplied is the smaller induction hypothesis.
The audit covers 268 results.

## Checkpoint 45

`ScanCases.translate` now excludes struct syntax from `OtherValue`
and uses `scannedStruct`. At the recorded visit, `structChecks`
selects the record or named constructor branch and recovers source
name uniqueness. The explicit record case uses the checked row
proofs and the first-field induction. A control rules out the
constructor branch on an update and uses only the base child for
an empty override list. The audit covers 269 results in 43 modules.

This remains a conditional induction. The lane-local `StructInputs`
still requires translation for rows containing shorthand and for
named variants. The explicit branch requires later and generic
children, spread translations and overrides, immediate bitvectors,
and nested Nat conversions without a recording, except where the
Boolean proof applies. None of these obligations is a new selection
premise or a change to the shared judgments.

## Checkpoint 46

`ExplicitSite.bits` handles both literal forms directly at a
bitvector destination. The destination scan supplies the two units
needed by `trDest` and `trAt`. `DirectBits.ofImmediate` recovers
the literal case for a declared bitvector at any successfully
laid-out width. The remaining immediate obligation concerns
destinations not yet identified as bitvectors.

The controls cover a negated signed eight-bit literal at exactly
two units and the general immediate case. Neither uses a smaller
value translation. The audit covers 272 results.

## Checkpoint 47

`localPathRun` now serves an enclosing path and a field identifier
directly. `RowChecks.localShort` uses the actual check after the
written prefix. It gets compatibility from the shorthand transition
and reuses `RowChecks.scope` for earlier entries. The target name
comes from the checker spelling, including when the source type
differs from the declared field type.

The control uses a range field with arbitrary endpoint identities
and a visible ordinary local. It requires only the existence of a
binding and derives compatibility. The audit covers 275 results.

## Checkpoint 48

A variable read can use the last unit of `trFields`. The constructor
case needs another unit for `trPath`. `RecordScan.shortRoom` recovers
that requirement from the scan at the field identifier. `Short.slot`
and `suppliedRow` now take the actual field budget, including zero.

The controls translate a local Boolean shorthand at one unit of
`trFields` and exclude a constructor shorthand at the same budget.
The audit covers 276 results.

## Checkpoint 49

`expressionScope` projects body and owner restoration from
`BodyExpr.exprPreserves`. The dependency commit imports
`BodyExprLexical` and `BodyExprRestores` unchanged from the
statements lane at `4859701b`, which has the same `BodyExprReach`.
The record adapter adds no lexical induction.

`ScanCases.translate` no longer assumes `ScanCases.earlier`.
`fieldScopes`, `Construction.checkedScope` and
`RowChecks.checkedLocalShort` discharge the old field, spread and
shorthand scope obligations using the existing proofs. The controls
allow arbitrary tuple elements, explicit fields and spread expressions,
including an unrestricted prefix before a shorthand. The audit covers
281 results in 43 records modules. Indexed field visits and recording
survival are separate from lexical restoration.

## Checkpoint 50

The prefix and suffix in `ExplicitSite.checked` now give a
`WrittenField` at the checker's actual input to the selected field.
`ExplicitSite.indexed` transports the parent frame across generic
instantiation and the checked prefix. The suffix and optional spread
end at the enclosing body result. A control takes a range override
after a shorthand and before a spread. The 284-result audit includes
the prefix effects. This step supplies the evidence for the path
edge, with slot protection and the local scan still to connect.

## Checkpoint 51

`ValueSlot.written` splits the occurrence walk at the selected
field. It protects the input across type arguments and earlier
fields and protects the saved slot through later fields, the spread
and the enclosing recording wrappers. The control carries a match
scrutinee through an update with fields on both sides. The audit
covers 285 results.

## Checkpoint 52

`ValuePath.written` descends to any checked explicit struct field.
`ExplicitSite.visit` uses the expectation from the checker's selected
declaration and the state after the written prefix. Both the path
budget and the local scan spend four units independent of position.
The path inductions now carry the input type bounds, the remaining
checker interval and the recorded slot across this edge. A nested
match after a shorthand has a visit and a surviving recording even
with later fields and a spread. The gate audits 286 results.

## Checkpoint 53

`scannedStruct` uses `closeWritten` for explicit construction
and for overrides when the spread translates to a variable. There
is no first-field or owner-resolution premise for ordinary fields
with matching layouts. The earlier first-entry result and its control
remain available independently. The new control translates all
ordinary explicit fields using only smaller visits, with no limit on
the length or source order of the row.

`OtherFields` leaves different layouts, immediate destinations and
unrecorded nested Nat conversions to their respective rules. Computed
spreads still require the field proof under the fresh base temporary.
Mixed shorthand rows and named payloads remain separate obligations.
The audit covers 287 results in 43 modules.

## Checkpoint 54

`RecordScan.checkedRow` combines indexed explicit visits and
checked local shorthands in declaration order. `scannedLocalRow`
uses that row for construction when the declared names are distinct
and all abbreviations are ordinary locals. The control reverses the
write order of a local Boolean and an explicit range expression.
Neither the shorthand slot nor the range term is assumed. The
audit covers 289 results. This supplies the local construction
case for the remaining shorthand branch of `StructInputs`.

## Checkpoint 55

`StructInputs.record` now routes both all-explicit rows and
construction with ordinary local shorthands and distinct declared
names to the indexed children. The latter case uses
`scannedLocalRow`. A control with only local shorthands closes
the record branch without any expression child. Updates with
shorthands and construction with nonlocal abbreviations are still
open. The existing 289-result audit includes `scannedStruct`.

## Checkpoint 56

`scannedLocalUpdate` combines local overrides and explicit
values at arbitrary written positions when the checked spread
translates to a variable. The base obligation is tied to the
post-row state and the expected-type scan. Inherited slots use
that same base. With only local overrides, the control needs
the base translation alone. Computed spreads still need a proof
in the extended environment. The gate audits 290 results.

## Checkpoint 57

`RecordScan.computedUpdate` builds the row under the translator's
single base binding. Inherited projections read that binding. Both
ordinary shorthand reads and indexed explicit children use the
extended environment. The control interleaves local overrides
with plain Booleans and supplies no field translations. This row
lemma takes the extended scope as input. The integration still
needs to derive it from the reached path. The gate audits 291 results.

## Checkpoint 58

`scannedLocalSpread` now dispatches on the actual term supplied
by `IndexedRow` for the post-row checker run and its scan. A variable
uses the parent induction for ordinary fields. A computed base
uses `RecordScan.computedUpdate` under the temporary. The control
with only shorthand overrides requires neither field translations
nor a prediction of which branch the base takes. Deriving the
extended scope remains separate. The gate audits 292 results.

## Checkpoint 59

The dependency commit takes `BodyStmtNames` unchanged from
`codex/induct-stmt` at `9f173fd1`. A local specialization
`StmtPath.recordBaseFresh` applies its private `unusedRole`
proof to the generated base. `ValuePath.baseSpace` carries this
fact from each statement root. `Visit.baseFrame` uses it to
preserve every visible binding, including checker aliases.
`scannedLocalSpread` and its control now derive the extended scope.
The gate audits 294 results, including the specialization through
`ValuePath.baseSpace`.

## Checkpoint 60

`DirectRow` now depends only on the declarations, written entries
and original checker locals. `StructInputs.record` and `scannedStruct`
use indexed children for both construction and update with ordinary
local abbreviations and distinct declared names. The update control
passes through `scannedStruct` with only the checked spread as a child.
It supplies no whole-update translation, variable witness or extended
scope. Mixed rows still require the appropriate explicit children.
Nonlocal shorthands and named variant payloads remain open. The
existing 294-result audit includes this induction step.

## Checkpoint 61

`CheckedSpread` fixes the base input after the entire row,
including possible generic instantiation. `ValueSlot.spread`
protects a nested recording through the earlier fields and the
remaining wrappers of the enclosing expression. The control
places a match in the spread after a shorthand and an explicit
override. The gate audits 295 results. The new slot still needs
a corresponding edge in `ValuePath`.

## Checkpoint 62

`ValuePath.spread` reaches the checked expression after the row,
with the enclosing record as its expectation. The path spends four
checker levels and two translation units. `rowIndex` now bounds the
selected record ID and declaration fields for both the prefix and
the full row. The scan, slot, tables, names and depth proofs follow
the new edge. A control derives the local scan of a match scrutinee
inside the spread at both possible path budgets. The gate audits
295 results. The remaining step is to use this path to derive
the spread translation from smaller values.

## Checkpoint 63

`ValuePath.spreadSurvives` follows the post-row recording through
the enclosing literal even when the base is a leaf. Compatibility
with the selected nominal type forces that same type in its slot.
`Visit.spreadScan` rules out the immediate bit-vector shortcut.
`Visit.spread` derives the smaller visit with the original layout,
its actual final state and the scan at the lower budget. The
no-override control now uses only the smaller induction for the
base. The gate audits 298 results.

## Checkpoint 64

`spreadTerm` uses the checked spread visit and smaller induction.
For updates, `IndexedRow` now receives the resulting translation
as evidence when choosing the override environment. Neither the
explicit nor the local branch of `StructInputs.record` asks the
caller to produce the base. The general controls use an empty row
and ordinary local shorthands interleaved with Boolean overrides.
Both close without supplying any child translations. The audit
covers 299 results. Ordinary non-leaf overrides under a computed
base still need the value induction in that extended environment.

## Checkpoint 65

`ValuePath` now indexes the translation environment and context.
`ValuePath.computed` uses the same checked field position as
`written` and a `ComputedBase` with the post-row visit, nominal
layout, fuel bound and actual non-variable translation. Only the
override goes under the new binding. The records specialization
of `StmtPath.unusedRole` covers deeper base slots, so nested
updates retain access to checker aliases. A control follows the
scrutinee of a match override after a shorthand in the extended
environment. The 299-result audit includes the path inductions.

## Checkpoint 66

`ExplicitSite.visit` retains the written occurrence alongside the
smaller visit. `ExplicitSite.computedVisit` uses that occurrence
to extend the path and frame at the exact same checker input. The
base slot has the record layout, which can differ from the field's
own layout. The control follows the recording of a match after a
shorthand under the computed base. The gate audits 300 results.

## Checkpoint 67

`closeWritten` and `closeComputed` share the same destination
test. The computed branch constructs `ComputedBase` from the
post-row spread check, layout and translation. The control uses
arbitrary ordinary override expressions, with no individual field
translations supplied. It consumes the smaller induction in the
extended environment. The gate audits 301 results.

## Checkpoint 68

The motive of `ScanCases.translate` now quantifies over the target
environment and context inside the checker-depth induction. The
lane-local `ScanCases` callbacks are still indexed by a checked
`Visit`. In both branches of `scannedStruct`, the computed case
uses the smaller induction under the base binder. `IndexedRow`
asks for the same exceptional destinations in either environment.
The general update control allows arbitrary ordinary expressions
interleaved with local shorthands, without requiring a translation
for any field or spread. The gate audits 301 results. The frozen
#440 interface is unchanged.

## Checkpoint 69

A written field inherits slot protection from its enclosing checked
struct, including literals with no recursive value scan.
`ExplicitSite.immediateType` follows that recording through the actual
coercion and compatibility checks. It determines the signedness and
width of the first declaration found by the checker. The control uses
a negative literal at destination budget two without assuming unique
declarations or a field type.

## Checkpoint 70

For distinct declarations with no nested Nat destinations,
`Visit.flatRow` supplies the field obligations for construction and
both spread environments. The mixed update control now accepts both
forms of immediate literal alongside arbitrary ordinary overrides.
It uses the smaller induction with no assumption that all written
expressions reach the value scan.

## Checkpoint 71

Merged whole-bodies at `dce6cb2b` (ICR 12). The retired open
obligation script stays deleted. The fixed-width pattern proof uses
the upstream bounds check. For immediate fields, `DirectBits` now
includes `FitsLiteral`. The scan's `immediateCheck` supplies both
the operand and signed result checks at the recorded layout.
`Visit.flatRow` derives that layout correspondence without adding
a literal premise. Controls accept signed 8-bit −128 and rule out
−129, and still exercise the minimum destination budget.

## Checkpoint 72

For a destination with nested Nat and no recorded coercion,
`ExplicitSite.nestedScan` recovers the original recorded type, the
successful depth-64 conversion scan and the smaller value scan at the
exact remaining fuel. The tuple control supplies neither the source
type nor a separate value visit. Building the conversion term remains
open.

## Checkpoint 73

`BodyRecordConversion` separates building the recursive Nat test
(`PartsAt`) from applying it under the generated map binder.
`PartsAt.meet` preserves the destination layout for either test
result. `nestedDestination` consumes the smaller ready value and
that test construction. Identical types close by `PartsAt.same`,
exercised on an option of Nat. Different types still need the
induction from the conversion scan.

## Checkpoint 74

The recursive Nat test now lifts through options, sets and map
values. `PartsAt.map` proves that the generated key name cannot hide
the map used to read a value. `PartsAt.narrow` handles Int and range
sources at a Nat leaf. A translator control composes these results
on a map of sets of optional range values. The control tests term
construction independently of checker reachability.

## Checkpoint 75

`PartsAt.tuple` follows the translator's indexed loop over the zipped
source and destination types. Each projection uses its declaration
layout and the recursive test for that exact pair. The control checks
a Boolean followed by an Int meeting a Nat, so it exercises a later
component after an unchanged field.

## Checkpoint 76

`PartsAt.ofScan` proves the recursive test construction by induction
on the conversion scan depth. The scan and translator descend through
the same type pairs. The destination layout supplies the element,
payload, value and tuple projection layouts. The control produces
`trDest` from an arbitrary scanned pair and a ready child, with no
input term for the conversion.

## Checkpoint 77

`Visit.otherFields` closes the remaining explicit destinations for
unique declarations. Equality of scan contexts keeps the recorded
type, coercion lookup and conversion scan available in the computed
base environment. The computed override control now accepts arbitrary
written fields, including nested Nat and immediate literals, using
the smaller induction and the actual spread check.

## Checkpoint 78

`Visit.indexedFields` derives `IndexedRow` for unique declarations
from the original scan and smaller induction. A computed base gets
its own checked path and extended frame. The mixed update control
through `scannedStruct` now needs only declaration uniqueness and
local shorthand evidence in addition to the shared visit, scan and
induction inputs. It has no restriction on explicit destinations.

## Checkpoint 79

The declaration loop preserves name order and excludes duplicate
names for any type-checking depth. `fieldNames` applies this directly
to `Check.fields`. The control rules out a repeated name separated by
any number of declarations, even if the two type expressions differ.
Generic instantiation and transport to the selected type table remain
separate steps.

## Checkpoint 80

`declarationRun` opens the successful substitution scope and
identifies the input and output tables of the enclosed check.
`genericFieldNames` uses the shared type-checking effect for each
field to recover uniqueness, source order and preservation of every
earlier row. The control follows the empty reservation used for a
recursive generic struct across that run.

## Checkpoint 81

`freshStructNames` opens an actual `Check.instTysAt` cache miss
with a generic struct lookup. Rendering the type arguments leaves
the state unchanged. The newly published row at the old table size
has unique names in the source order. The control transports that
row through later checker tables and proves agreement between the
requested and first matching declarations at an explicit site.

## Checkpoint 82

`FieldOrigin` records the specific checker run that installed a row,
either a successful ordinary declaration and `setKind`, or a fresh
generic instantiation. `FieldOrigin.names` reads uniqueness from that
run at the selected index, using the shared table extension to retain
the row. The ordinary control proves agreement after later allocations.
Recovering this origin for every selected row from whole-model history
remains open.

## Checkpoint 83

`instGenericOrigin` follows the type-argument traversal and checks
the instance cache in its output state. A miss discharges the origin
from the current instantiation. A hit requires the origin of exactly
the saved index at that state. The cache control uses an earlier
successful instantiation, allowing its source span and depth to
differ. A general account of cache origins is still needed.

## Checkpoint 84

`Visit.updateInputs` obtains declaration uniqueness for a checked
update from the publication of the final row selected by its raw
type. The control now uses that publication and local shorthand
evidence at the final declaration. It needs neither a uniqueness
premise nor information about the intermediate declaration table.

## Checkpoint 85

In `BodyRecordOrdinary`, `reservedNames` starts at the empty type
table and follows `Check.declareTypes` across all units. Every struct
reservation has an empty field list. Variant and atom reservations
preserve the claim about structs.

## Checkpoint 86

`definedNames` follows `Check.defineTypes` on the reserved prefix.
A struct write consumes the actual result of `Check.fields`. A variant
write cannot create a struct. Type resolution can allocate rows beyond
the prefix. The proof also retains the ordinary name table.

## Checkpoint 87

`ordinaryNames` uses the recorded history and a final ordinary name
lookup to put the index inside that prefix. It transports uniqueness
through the remaining declarations and visits. The control excludes
two fields with the same name and arbitrary types in that final row.
A cached generic specialization need not have an ordinary name lookup.

## Checkpoint 88

`updateOwner` follows the exact `structExprAt` run for a spread. Its
result index comes from the impl owner for `Self`, an ordinary name,
a successful explicit specialization, or the expected type with a
matching generic origin. A constructor fallback rejects the spread.

## Checkpoint 89

`updateSource` and `Visit.updateNames` discharge ordinary and fresh
generic rows. Earlier publication evidence remains for `ReusedRow`,
which identifies an impl owner, an inferred instance or a cache hit
after lowering the actual type arguments. The control with no owner
or generic declarations needs no such evidence.

## Checkpoint 90

`Visit.ordinaryUpdateInputs` removes that premise for the particular
scoped head. It excludes the spelling `Self` and a generic lookup at
the resolved key. Other generic declarations and an enclosing impl
are allowed. The mixed shorthand and explicit update control now uses
this result with the smaller value induction and local shorthands.

## Checkpoint 91

`Visit.registeredNames` uses the name table at the actual visit and
the final declaration row. An update referring to its owner as
`Self` now needs no publication premise when that owner is registered
under an ordinary name. The remaining reused rows have no such name.

## Checkpoint 92

`Visit.expectedOrigin` uses the checked expected type to bound the
index before the expression runs. The inferred generic key survives
to the final table with its actual lowered type arguments.

## Checkpoint 93

`cachedGenericState` proves that an explicit cache hit returns the
state reached by lowering the arguments. `ReusedRow.cached` now
retains the extension from that state to the end of the check.
Publication at the cache read therefore suffices for the final row.

## Checkpoint 94

`Visit.genericUpdateInputs` supplies the mixed update translation
from the same smaller value induction and local shorthands as the
ordinary case. Earlier publication remains open for an inferred key
in the final table or an explicit hit at the actual lowered arguments.
The control now concludes readiness of the complete update.

## Checkpoint 95

`FieldPublication` records the successful field loop and the write
at its index, or the empty list of a reservation. `PublishedRows`
checks every struct row, independently of its lookup key. The
nested allocation control shows that writing back to an outer row
preserves the inner row's evidence. Lifting this property through
the complete recorded run remains open.

## Checkpoint 96

The publication proof reuses `Across` and its sequence, loop and
state rules from the ordinary pass. The induction takes the mutual
blocks from Lean, covering all 45 checker functions in the expression
block and all three temporal functions. The only writes of nonempty
structs consume the actual field check before the write. Cache reads
and variant writes introduce no field lists.

## Checkpoint 97

`checkedPublications` applies this invariant to `History.run` from
the empty recording state. Installing effects preserves the table.
Every final struct slot now supplies `FieldPublication` even when
the first use in a particular visit hits a previously allocated
specialization. The control derives the head field's absence from
the tail without a name registration or an allocation premise.

## Checkpoint 98

`Visit.publications` supplies field names at every final struct
layout. `Visit.indexedFields` now discharges the explicit children of
both construction and update without a uniqueness premise.
`StructInputs.record` only asks for rows outside `DirectRow`.
The single `Visit.updateInputs` covers ordinary, generic and `Self`
heads, replacing the two specialized helpers and `Visit.updateNames`.
The shorthand condition is still `LocalShort`, excluding `self`,
nonlocal paths and destinations needing Nat conversion.

## Checkpoint 99

A spread with all overrides written now goes straight from the recorded visit
and smaller value induction to `Visit.explicitUpdate`. Membership of a
successful shorthand lookup would contradict `AllExplicit`. The shared
`ScanCases.translate` only calls `rows` for construction or updates containing
a shorthand. The gate checks arbitrary written rows and arbitrary bases.
The records audit checks 352 results.

## Checkpoint 100

The named branch now recovers the payload selected at constructor
resolution after any explicit generic arguments. `Visit.namedPayload`
uses the shared checker index and follows the field checks and resolution
write to the final table. It identifies the payload for the given tag.
Reading that tag back at the path span is a separate obligation.

`Visit.recordInputs` uses this result to exclude the named branch for a
final struct row. The construction control now consumes that row and the
supplied local shorthands. It no longer assumes a failed constructor lookup.

## Checkpoint 101

`ScanCases.translate` now handles direct struct rows for any base.
The remaining `rows` obligation rules out a final struct declaration
whose supplied fields are all written or use the supported local reads.
The written update rule still works without a declaration premise.
The control checks an arbitrary optional base and mixed entries.

## Checkpoint 102

`Visit.writtenAt` follows a resolution write under the recorded owner.
Ordinary paths and named literals now share this proof. For a nominal
variant the successful scan excludes a path clash by the named
`siteConflict` limit. `Visit.namedRead` recovers the selected index and
the exact payload fields after the write, including generic resolution.
The control does not assume a recorded tag or a successful translator lookup.

## Checkpoint 103–104

`Visit.namedOwner` uses the type saved by the checked expression to
exclude option literals under `optionStruct`. Every other successful
payload lookup identifies a nominal owner. The named branch of
`scannedStruct` now supplies the owner, path read and selected fields
to the remaining variant proof. The gate starts from an arbitrary
constructor type and does not assume nominality. It audits 357 results.

Still open for named literals are the payload layout, the induction
on field values and the final injection. The row proof also needs the
remaining shorthand cases, including receivers and Nat conversions.

## Checkpoint 105

`Visit.namedLayout` reads the actual variant declaration and index
from the payload lookup. It uses the checked raw layout to recover
the field map and sum layout. Given the translated declaration-order
row, `namedVariant` then builds the injection at that same index.
The control uses an empty payload at exactly two units of fuel.
General field translation for the named branch remains open.

## Checkpoint 106

Both declaration paths now use one budget proof. A successful scan
rules out lookup failure, then the direct declaration or recorded
constructor identifies the fields. `namedBudget` gives the same
`RecordScan` as ordinary construction. The control derives the scan
from the constructor run and enclosing visit for arbitrary supplied rows.

## Checkpoint 107

The lane-local `WrittenField` evidence now carries a `FieldRoute`.
Its record case retains instantiation and the optional spread. Its
named case fixes the post-resolution state, payload list and tag, and
requires the matching resolution write after the complete row.

The same indexed visit now protects the field's type and recording
through either route. The input bounds come from the expected type,
successful constructor resolution and checked payload list. The new
control visits a match after a shorthand in a named literal and
checks survival across the suffix and final path write. The shared
statement judgments and checker lemmas are unchanged.

## Checkpoint 108

`Visit.namedReady` consumes the complete checked payload, including
the resolution write after its last field. The shared indexed induction
now closes ordinary values, immediate bitvectors and nested conversions
in the caller's scope. The row proof also accepts direct local shorthands.

`scannedStruct` uses this result whenever the payload declaration has
unique field names and the supplied row is direct. The gate exercises
arbitrary written payloads without any field translation premise. The
remaining tasks include deriving payload field uniqueness from the
checker history and handling the remaining shorthand branches.

## Checkpoint 109

A successful `payloadFields` check gives unique names for every
payload shape. Named declarations reuse `declaredNames`. Positional
keys come from the zipped index list and decimal digit decoding
proves injectivity of those spellings. The gate checks the ordinary
positional map at checker depth for arbitrary argument lists.
Publication in the final variant table is a separate step.

## Checkpoint 110

The constructor loop preserves field uniqueness separately for each
payload. The ordinary step includes the registry write. The generic
step uses the specialization depth. The controls exercise the ordinary
zip and a selected index after `inDeclaration`. These results concern
the two loop bodies. Connecting both to the writes in the complete
checker history remains open.

## Checkpoint 111

The same `PublishedRows` invariant now covers both struct and variant
declarations. The recording pass pairs each variant write with its
successful builder, including the generic substitution scope. The
builder proofs split the payload match where the checker branches
into its continuation. Reservations, atoms and the built-in Result
allocation are handled separately. A cache hit reuses the invariant
on the existing row. A control excludes a repeated label in any
constructor selected by index from the final table. Labels may still
repeat across different constructors.

## Checkpoint 112

The recorded constructor lookup identifies a specific row and index.
`Visit.namedLayout` obtains distinct field names there from the
recording pass. `Visit.namedReady` and the written-payload control
no longer take a distinctness assumption. The variant branch of
`StructInputs` now only needs cases outside `DirectRow`.

## Checkpoint 113

The shared scan induction now closes every plain, fully written
literal before asking for `ScanCases.rows`. The control quantifies
over the optional spread and uses no constructor or table premises.
For a record, an update or a named payload, `Visit.explicitLiteral`
discharges both fallback branches with the written-field fact.
The remaining row obligations require at least one shorthand.

## Checkpoint 114

A successful `literalCtor` at the recorded path rules out a struct
row at the same raw type and identifies the exact payload used by
the checker. `Visit.payloadInputs` uses that fact to discharge the
two fallback branches for mixed written fields and ordinary local
shorthands. The shared induction now handles those payloads before
calling `ScanCases.rows`. The control uses only the final lookup and
local shorthand evidence alongside the visit, scan and induction.

## Checkpoint 115

The shorthand scan excludes constants and atoms by their named
limits and rejects resolution conflicts. `RecordScan.shortResolution`
returns the remaining local or constructor read at the identifier
span. The control forces a local read at zero path fuel. This result
classifies the final recording. Agreement with the checker path at
the field position is still required.

## Checkpoint 116

For a shorthand at any source index, `Visit.shortWrite` follows
the resolution across the suffix, the final spread or variant tag,
and the enclosing visit's recording wrappers. `Visit.shortLocal`
recovers the precise spelling from the local path check at that
position, including `self`. The control reads `self` before later
overrides and an arbitrary checked spread. This establishes the
resolution used by the receiver branch, leaving its term to prove.

## Checkpoint 117

The ordinary path proof now consumes the successful `pathExprAt`
run and the constructor registry. This lets a shorthand use exactly
the same alternatives without an enclosing path expression.
`registryLater` transfers each registered index across the checked
prefix. The control starts after an arbitrary prefix and excludes
the local alternative with the lookup at that position.

## Checkpoint 118

When a shorthand is absent from the checker scope, the path
alternatives and the admitted scan force a nullary constructor.
`Visit.shortConstructor` recovers the tag and fuel and transports the
payload slot through the remaining row and final history. Its layout
comes from compatibility with the declared destination. The control
builds the field slot when the translator also has no local binding.
That last lookup remains an explicit premise of the control.

## Checkpoint 119

The declaration-order proof now consumes `RowShorts` at the field
and layout chosen by the checker. This separates selection of a
local or constructor from the recursion over the row. The existing
local cases use `RowChecks.localShorts`. The computed spread uses
`RowShorts.deeper`, with a control recovering a constructor tag under
the new base binding. Dispatch still needs to provide constructor
evidence from the visit.

After the whole-bodies slot generalization, the records lane uses
`Tables.inactive` for the mode proof and designates expression slots
explicitly at shorthand and constructor writes. A scrutinee checked
with `exprAt` uses the full-expression branch of `Write`.

## Checkpoint 120

The shared row dispatch accepts a mixture of written expressions,
ordinary local shorthands and names absent from both scopes.
`Visit.rowShorts` uses the checker path to derive the constructor
evidence at each free name. The same proof feeds named payloads,
construction, variable updates and computed updates. The controls
include a spread whose shorthand overrides have no tag or layout
premise. The earlier shorthand lemmas move before their first use.
Local receiver and Nat conversions and agreement on absent names
remain separate obligations.

## Checkpoint 121

A missing checker name must also be missing from translator locals
before a free shorthand can select a constructor. `ReflectsLocals.root`
uses the committed parameter installation for all three request kinds.
Only a named state argument adds a local. `sameRead` carries absence
across the shared ordered-write result, including shadowing.

## Checkpoint 122

Every predicate suffix now reflects missing names. The induction
starts at the committed entry and splits actual binding runs into
annotation, value and pattern. The pattern case uses the successful
`matchBinding` result and `BodyBindings.valueReads`, including internal
tuple slots. The single-name case reads the checker write directly.

## Checkpoint 123

The `ValuePath.localSource` induction recovers the two original
scopes across all eleven edges. In particular, a computed update can
change both the type environment and the temporary depth. Earlier
tuple items and earlier fields keep their actual checker runs.
`localAgreement` closes predicate sources and isolates the action
statement obligation at those same scopes.

## Checkpoint 124

For each successful action let, a name absent afterwards was absent
beforehand. `actionLetLocal` compares the actual checker writes with
the actual translator plan. Even if the two action classifications
are still unknown, a lookup can change only for `(step)`, and only
with a positive target call and a negative checker probe after the
same annotation. The control exercises `(tuple)` across all let moves.

## Checkpoint 125

For either kind of declaration, `Visit.rowObstruction` extracts a
supplied shorthand from failure of `DirectRow`. A visible name still
needs the receiver and Nat checks. A free name requires a first
disagreement on a checked action path. `ValuePath.localConflict`
eliminates all ordinary guards and all lets except the negative
probe case for `(step)`. The other remaining source is `require let`.
The witness includes the recorded statement prefix, checker head and
target move. Existence of either disagreement is not established.

## Checkpoint 126

An earlier matching guard retains a `StmtPath` without a frame.
`guardPrefixRead` recovers the exact uncoerced scrutinee type from
its committed expression slot. `guardPrefixLookups` uses the original
caller, the ordered checker prefix and the guard scan to recover the
constructor lookups at that type. Binding agreement still needs to
follow the pattern itself.

## Checkpoint 127

The guard induction compares absence after a successful testing plan
with the input lookup. A bare path with a failed constructor lookup
installs the exact checker spelling. A successful nullary constructor
uses an empty payload plan and adds no name. `GuardLocals.trans`
composes these results without identifying two intermediate contexts.

## Checkpoint 128

The shared `Fields` proof supplies projection indices and layouts.
`guardFieldLocals` obtains each intermediate checker state from
`checkList` and each target context from the matching `subPats` run.
A tuple uses that induction directly, including nested bindings.

## Checkpoint 129

A successful payload plan exposes the exact subpattern result.
`guardPayloadLocals` reuses the field induction under the generated
temporary, then keeps its final locals through the outer wrapping.
Positional patterns use the shared zip order and the committed
constructor layout.

## Checkpoint 130

Named patterns check fields in source order while storing the result
in declaration slots. `namedGuardChecks` recovers the child runs in
source order, including shorthand expansion. `guardNamedLocals`
pairs those runs with the shared projection order and actual payload
plan. It uses the variant branch required by the shared guard lookups.

## Checkpoint 131

The checker-depth induction `guardLocalsAt` now covers every
successful testing pattern. `matchingGuardLocals` combines it with
the committed prefix reads and the post-pattern coverage calculation.
The only remaining free-name obstruction is a translator action
versus a negative checker probe at an action let spelling `(step)`.
`LocalConflict.step` retains the original prefix and both runs.

## Checkpoint 132

At a checked visit, `freeShort` proves the translator lookup from
checker absence for every spelling except `(step)`. `directRow`
uses it across both declaration kinds. It leaves the local branch
and the specific free action alias case open.

## Checkpoint 133

`actionPrefix` reconstructs the committed callable and statement prefix
ending at the state in the action path. `actionSaved` transports a protected
child through this precise prefix and the remaining checker run. It needs
no agreement on whether the target calls an action. The control projects
ordinary resolution protection for a child of an action let.

## Checkpoint 134

`actionFrame` uses the existing records lemma `rootEnd` (now exported)
and the actual checker prefix to locate the head and its surviving tables.
`negativeInput` recovers `ProbedValue` after a negative probe outside the
choice syntax. The scan need not have classified the operand as a value.
A method control applies #440’s `ProbedValue.receiver` and `Repeated.root`
to the second receiver check, retaining both the saved type and clash
branches. Excluding a clash still requires the scan.

## Checkpoint 135

`actionReceiverScan` extracts the receiver visit and intrinsic veto
from the positive action scan. `negativeReceiverType` recovers this scan
from the selected block, a member resolution and an action signature.
The visit excludes the clash branch of #440’s replay. The control obtains
the final type of the second receiver visit in a final let
before the action tail. Ruling out a positive action resolution
after a negative checker probe still requires dispatch agreement.

## Checkpoint 136

`LocalConflict.bound` rules out a choice move by applying
`choiceLocal` to the checker’s actual binder and the prior lookup.
The selected scan excludes a draw for the remaining bound move.
The witness includes the two units of fuel, the negative probe, the
successful target call and its action signature. The control checks
that a choice cannot invent a missing step alias.

## Checkpoint 137

`boundRead` inverts the target’s action and signature lookups for
method, direct and generic calls. `LocalConflict.dispatch` locates
the value replay and successful action scan at one selected context.
The member or path lookup is clear at the exact resolution span.
The remaining contradiction concerns the value checker’s writes and
intrinsic cases for those three call forms.

## Checkpoint 138

`ValueDispatch.generic` follows the successful generic call through
type instantiation and argument checking. A constructor records a
different resolution. For a function, the actual signature read survives
to the final table by `CallFrame.read` and the selected declaration log’s
uniqueness. The control exercises the write at the path span with a
separate callee span and an explicitly empty argument list.

## Checkpoint 139

`ValueDispatch.exclude` lifts a value write through the saved recording
of the probed operand. It uses the actual resolution owner and rules out
a shadowing specialized entry for ordinary writes. `genericAgreement`
then excludes the selected action at the generic path span, including
calls whose type arguments were visited twice.

## Checkpoint 140

`LocalConflict.remaining` eliminates the generic case using
`genericAgreement`, then extracts the intrinsic veto for both remaining
forms from the action scan. The control keeps the resolution span in
each branch. Ordinary path calls and methods still need value-dispatch
agreement, including branches without a resolution write.

## Checkpoint 141

`ValueDispatch.direct` accounts for ordinary constructor and function
writes, including the post-write read of plain returns. `directAgreement`
uses the action scanner’s intrinsic veto to exclude maps, enabled and
steps_to. It leaves Some, Option::Some and both Rational constructors
open because the value checker can return without a resolution write
at those spellings. The method case is separate.

## Checkpoint 142

`ValueDispatch.selfCall` follows the fallback method’s own callable
read through argument checking and the reference edge to the exact
member note. The selected action cannot have that key. The continuation
lemma keeps this write when the method checker returns the fallback
value and rejects a missing fallback.

## Checkpoint 143

`ValueDispatch.primary` follows the receiver check and definition-key
lookup in `methodExprAt`. On a definition hit it follows instantiation,
primary lookup and fallback self calls. The actual function signature
survives by the shared `CallFrame.read` argument, so the member note
differs from a selected action. A missing definition key leaves the
exact receiver and lookup equations for builtin dispatch.

## Checkpoint 144

`methodMiss` uses the argument trace to retain the exact depth and
state of the second receiver visit. The shared replay and the successful
receiver site scan recover its recorded type. For a supposed action
resolution the primary write is impossible, leaving a definition-key
miss on that same type. The earlier probe's result need not be assumed
equal to this value.

## Checkpoint 145

`actionReceiverVisit` exposes the receiver child of the original
action scan without rebuilding its annotation context. `primaryAgreement`
uses the selected declaration and that child’s accepted site to rule
out disagreement for both nominal and option receivers. No separate
assumption about the outcome of the definition lookup is required.
Non-nominal methods and the four special direct names remain open.

## Checkpoint 146

`LocalConflict.special` combines direct and primary agreement with
the first conflict on the action path. The direct branch now names the
four exceptional spellings. The method branch retains a recorded type
and eliminates definitions and options. Both still retain the original
action scan, the value replay and the declaration read.

## Checkpoint 147

`methodReceiverLayout` applies the shared expression lemma
`BodyExpr.siteLayout` at the receiver visited by the action scan.
This excludes rational, float, character and string receivers even
when the enclosing call is never scanned as a value. The control
checks the string case.

## Checkpoint 148

`ordinaryInput` derives the static-only flag from the committed visit,
the exact statement prefix, the annotation and the negative probe.
`LocalConflict.ordinaryDispatch` retains it on the same value visit
whose recording and action scan were recovered earlier. The ordinary
probe projects to the shared `ProbedValue` unchanged.

## Checkpoint 149

`builtinArity` recovers the actual argument count from the successful
checker call. `Recognized` states the scanner’s inherited-resolution
test for that count, the receiver’s recorded type and the member text.
The first cases cover bitvector modifiers, conversion to Int and numeric
casts, without exporting or changing the scanner’s private test.

## Checkpoint 150

`Builtin.Checks` follows ordinary-mode continuations using the receiver
layout, actual argument check and final checker tables. It distinguishes
a recognized builtin from a final non-action write. The fallback reuses
the earlier self-call proof. The control adds a bitvector method after
the static-only test without proving a separate prefix or suffix result.

## Checkpoint 151

`builtinMethod` inverts the ordinary checker after a definition-key
miss. It handles numeric casts and modifiers first. The static-only
branch cannot run. The layout excludes unsupported scalar receivers.
Set, sequence and map methods use the actual argument count, including
the element test for min and max. The fallback retains its member write.

## Checkpoint 152

The recorded second receiver visit now carries the method run and
its final write through the same value check. At a selected action
scan, the receiver layout and ordinary mode force either a veto or a
different resolution. `methodAgreement` therefore excludes the action
read for every method, without an extra receiver type premise.

## Checkpoint 153

Applying `methodAgreement` to the ordinary probe eliminates the
method case of a first shorthand conflict. `LocalConflict.directOnly`
keeps the actual probe, scan and resolution for the four remaining
direct names. The scanner rules out maps, enabled and steps_to.

## Checkpoint 154

The ordinary-mode scalar query returns none even at a rational
constructor name. After excluding the three scanner intrinsics, a
successful direct value call either writes a resolution distinct from
the action or checks exactly one unnamed argument with no expectation
for inferred `Some` or `Option::Some`. The latter alternative also rules
out every contextual option expectation.

## Checkpoint 155

The first mismatch now gives a successful negative action probe and
an inferred option call. `inferredAt` preserves the exact state between
that probe and the payload, then the common exit of the payload and
call body. `LocalConflict.inferredOnly` eliminates both rational names
and contextual options. It remains to exclude an inherited resolution
at the path when the payload is the only child checked.

## Checkpoint 156

For any ordinary or specialized name slot, a negative direct probe
preserves its initial absence. The inferred option branch then runs
only its payload before recording types. `inferredPreserves` carries
the name slot across that exact interval given disjointness of the
payload. Deriving the initial absence and disjointness from the
recorded occurrence budget remains open.

## Checkpoint 157

The direct callee consumes one occurrence of the resolution role
at its path span. A budget of one therefore makes every argument
disjoint at that role. This includes the inferred payload even when
both expression spans coincide with the path span.

## Checkpoint 158

The selected body's resolution occurrence pays for the path even
when the value check never writes it. `resolutionSetup` uses the file
budget and the actual assignment units to show that the ordinary
resolution slot is empty after headers and constant assignments.
This conclusion is about the declaration pass, before body visits.

## Checkpoint 159

For every indexed block, `specializedStart` proves that its own
specialized table starts empty at the chosen unit and span. A final
hit originates in this visit by key uniqueness. A final miss is
preserved backwards by the checker resolution frame. Given preservation
through the recorded block, `specializedAbsent` leaves the translator
with only the ordinary fallback.

## Checkpoint 160

At a recorded visit, `resolutionEntry` carries the ordinary name slot
through callable lookup, owner resolution and parameter installation.
It handles direct and queued jobs, using the mode installed by that
job. The remaining obligation is to carry the declaration-pass result
across preceding visits and the intervening model pass.

## Checkpoint 161

A completed visit preserves the ordinary name slot when the recorded
block does. `resolutionVisit` covers both signature outcomes and
restores the caller's unit and substitutions. `resolutionInactive`
discharges the block obligation for another unit or a queued
specialization, even if the latter revisits the same source body.

## Checkpoint 162

The queue induction retains the protected ordinary resolution
at every input after popping a job and at the final state. This
covers new instances scheduled by earlier jobs in the same drain.
A late-drain control uses the exact recorded block entry.

## Checkpoint 163

The direct schedule threads the exact states through the recorded
header lists and compilation units. `resolutionPrefix` asks for
preservation only for earlier visits. `resolutionDirect` applies the
same induction to the entire list before the first queue drain. The
control discharges the prefix for visits from different units.

## Checkpoint 164

The file's occurrence budget isolates the selected resolution
from every distinct function body. `otherBody` handles distinct
items, sibling methods and derived fields. `resolutionOther`
therefore protects the slot through every visit except an ordinary
check of the very same source function at its home unit.

## Checkpoint 165

The selected body pays once for its tail expression. The shared
visit bound leaves zero for any other ordinary check of the same
function in the same unit. `directInitial` uses this fact for visit
identity and the separate resolution occurrence for sibling bodies.
The control observes the empty slot at the recorded start with no
restriction on preceding visits or equality of the two spans.

## Checkpoint 166

Given preservation for just the recorded block, `directExit`
discharges all the other direct visits and the first queue drain.
The control reads the slot at model entry without a separate premise
for any other body, including specializations of the selected source.

## Checkpoint 167

The late drain and effect installation preserve an empty ordinary
slot at model exit. `lookupAbsent` joins that result with the recorded
block's specialized absence at the actual key. The control shows that
a successful scanner resolution must then return none. Preservation
across model lowering itself remains open.

## Checkpoint 168

Use induct-expr's `Registry.schedule` for both drains and
`Registry.firstDrain` at model entry. The checked classification of
a queued impl rules out a direct header for its method. Therefore
each formula registration, even at the same unit as a late job,
has a body disjoint from the queued method's resolution occurrence.
The control projects this to the formula tail used by lowering.

## Checkpoint 169

The direct job list comes from exactly the recorded header pass.
A queued method has no entry there, so no direct job competes with
its name. `queuedBeforeModel` supplies an empty ordinary slot after
the first drain for either queue and at every early job input. The
control checks both observations for an early job.

## Checkpoint 170

A `FormulaLog` keeps the consumed registration prefix and a signature
for each generated key. A new key always has a callable signature,
which excludes the formula variant. Outside the order the table read
does not change. `formulaLogAtModel` carries this through the ordinary
checks and each pop, tracing all formula reads to declaration setup.

## Checkpoint 171

Combine the queue argument with a direct check using the body's
tail occurrence at declaration setup. A formula registration for the
same body would have to supply a disjoint walk at some depth or a
default body. The tail charges every successful walk, and a default
body satisfies the name support rule directly. `modelInputs` returns
the ordinary slot, the registration log and all registered formula
bodies at model entry. Only a direct visit requires its own block's
preservation proof.

Induct-expr's `Ordinary.modelLowering` at `efb4bb4e` uses `Passive`
from `BodyRecordingVisit`. That premise admits any modification
preserving `tyAt`, `wantAt` and `monoWant`, including insertion into
`resAt`. Thus it cannot by itself protect a name. The registry proofs
are reused unchanged. The remaining step is to follow the model
continuations with the resolution role and registered formula inputs.

## Checkpoint 172

Follow the callable, behavior, action-list, expectation and
stateless checks of induct-expr's model proof with the name role.
The successful generic path can register methods before recording its
resolution. `ModelInputs.step` combines slot safety with the actual
checker progress to retain formula support even across that change.
The control enters the next model continuation after both action
settings, using the result state's table.

## Checkpoint 173

The name observer follows both closure routes at the formula unit.
`formulaFunction` checks parameter types and the value in the fresh
body. `formulaAction` uses the step branch, including its probes.
The control extracts both inputs from one supported closure occurrence
and reads the slot after the actual action run.

## Checkpoint 174

Index model inputs by the current unit, keeping the protected site
fixed. `ModelInputs.formula` follows the actual formula registration,
runs the recursive proof on its tail in the declared unit and restores
the caller's unit. The control reads the ordinary name after a fairness
reference at smaller fuel.

## Checkpoint 175

The fairness path case now begins with the successful checker
run. Qualification preserves the input, then the checker writes a
resolution at the path's own span. `ModelInputs.note` retains the
formula registry through this write. The path case recurses on the
registered tail with one less fuel and increased formula depth.
The control observes the ordinary slot after returning to the caller.

## Checkpoint 176

The fairness list induction follows the successful calls in order.
For each intermediate state, the remaining calls extend the checker
registration log. Its final uniqueness therefore suffices at each
earlier item. The control covers a two-item sequence with no premise
about the intermediate table or the scopes at the second check.

## Checkpoint 177

The quantified fairness case follows the checker's successful binder pass and then the tail of that very block. A nonempty statement list fails before the recursive check. The order after that check bounds registration at the intermediate state. The control specializes the result to a statement-free quantified body.

## Checkpoint 178

Both fairness primitives preserve model inputs through the argument scan, lifted action or path, and optional changes closure. Registered calls instead follow the checker lookup at the declaring unit with the same final registration order. The control puts the named changes closure before the positional action.

## Checkpoint 179

The successful checker split leaves exactly sequences, universal quantifiers, paths and path calls. The unit and formula continuations now pass along equality of the inner and outer registration orders, so both path forms use the same smaller-budget proof. The nested list control needs no recursive premise.

## Checkpoint 180

A successful fairAt returns the fairness tag and preserves the model inputs for subsequent temporal checking. Its only recursive operation is the completed fairnessInAt proof at the preceding budget. The control observes both the returned tag and the protected resolution at checkDepth.

## Checkpoint 181

Temporal path qualification is read-only. Its successful dispatch either returns directly for a state or step predicate or enters the formula at its registered unit. The fairness target already has an unconditional budget induction. The predicate closure case uses the enclosing expression for both capture and parameter support. Its control observes a step closure under a temporal operator.

## Checkpoint 182

Negation and statement-free blocks preserve the inner check's model inputs for each returned tag. A within block replaces any outer bound before checking its tail, then validates the returned state formula. Its control starts with an existing bound and uses a different nested bound.

## Checkpoint 183

Both operands of a temporal binary expression run in order before the checker selects state, history or Boolean validation. Distinctness at the final state supplies both intermediate order checks. The implication control keeps an arbitrary pair of operands and their actual final registration table.

## Checkpoint 184

Temporal universal and existential binders use the enter, names, recursive tail and leave runs recovered from the successful scope. The registration bound propagates back through those runs. The existential control starts at an arbitrary enclosing unit and checks the watched name after scope exit.

## Checkpoint 185

Splitting the successful temporal checker run rules out invalid forms and non-path callees. The conditional induction combines all completed cases at arbitrary budget. TemporalCalls remains open for path calls, including operators, fairness primitives and registered references. The control applies that conditional result at the checker's public budget.

## Checkpoint 186

ModelCheck combines registration effects with resolution preservation. Its bind rule recovers the first run's order bound from the continuation. Applying it to a history argument and a branching argument needs only the smaller temporal check and each validator. The control observes the final name after a branching check.

## Checkpoint 187

The history loop traverses the checker's range of argument indices in order. Each iteration obtains support from the argument list and uses temporalHistory for the expression and its validator. The two-argument control models the since operator and checks the final resolution slot.

## Checkpoint 188

The fallback call branch takes its formula body and unit directly from the qualified lookup. It uses the smaller temporal proof for a temporal target and the completed fairness proof for a fairness target. The control specializes to zero arguments without assuming a particular registration or body.

## Checkpoint 189

The probability branch obtains the inner predicate from the actual one-element argument lists, including the unnamed inner argument. The recursive check has no inherited bound and must return a closed state predicate. The control observes resolution after a successful eventually goal.

## Checkpoint 190

The path-call proof follows positional validation, qualification and the zero-argument formula test before probability, history, branching and linear operators. It covers bounded and unbounded leads_to, fairness primitives and the registered fallback. modelTemporal now discharges TemporalCalls for every checker budget. The control uses the public temporal checker with a zero-argument call named almost_surely, which can resolve to a registered formula.

## Checkpoint 191

ModelCheck.withBody follows the successful inner run and the checker's actual body restoration. The caller keeps the resulting registration log and watched name. A fairness setting uses the fresh formula body at depth zero. The control checks that the resulting table still supports registered formula tails.

## Checkpoint 192

Property checking uses the fresh formula body. A path selects the formula kind and home unit from the checker lookup. An inline property runs the completed temporal induction with no bound. The control checks the first generated property label for an inline predicate closure.

## Checkpoint 193

ModelCheck.members supplies actual membership for each iteration, so the source of an expression follows from the checked setting. It covers the history argument loop and both fairness loops, including the refinement counter. The control uses a two-item fairness list in a refinement.

## Checkpoint 194

The property loop carries each accumulated ModelInfo to the next check, including its property count. It uses the existing property proof under the same fresh body and follows the nested probability and past-time restrictions before appending each label. Connecting this loop to the enclosing lowerModel run remains open.

## Checkpoint 195

The unit transport rule combines the checker effect under the declared unit with preservation at that unit, restoring the caller's unit afterwards. Applying it to specification fairness needs only the setting's support at the declaring unit. The control checks the restored caller and watched name together.

## Checkpoint 196

A successful findSpec reads the current import table and selects a supported spec from that checker state. The specSettings loop is read-only. Its accepted set entries supply the checked list at the returned unit, including when the caller is in another unit. This adapts induct-expr's readLoop argument to name support.

## Checkpoint 197

modelRefinement obtains the spec and settings from the successful calls. It checks behavior in that unit, follows the optional recording update to the refined array and checks counted fairness in the same unit. It then validates the map in the caller. The effect and slot proofs for recording explicitly account for the one changed field.

## Checkpoint 198

Each successful refinement appends the generated property and step labels to the current model information. The optional expectation check sees that accumulated result. The refinement and expectation writes share a local proof that their updates preserve registration and resolution fields by definition. The control expands the checker loop before applying the result.

## Checkpoint 199

modelChecks connects the property list to both fairness sources and then the refinement and expectation checks. It gets imported settings from the selected spec and uses the same iteration for inline settings. The control composes a successful lookup and spec read directly with this suffix, without a new assumption on the imported entries.

## Checkpoint 200

The checker rejects conflicting inline init, next or fairness settings when a spec is selected. A successful choice passes the spec's supported entries to the continuation at the unchanged input state. The no-spec branch carries none. The control uses either choice to supply the model suffix without any separate support premise on the choice.

## Checkpoint 201

The read-only loop argument now covers both specification and model accumulators. The model proof follows lowerModel false, which rejects a contracts setting before the private resolver runs. It derives support at unit zero for the actual accumulated entries. The control obtains the properties expression by lookup in those entries.

## Checkpoint 202

modelBehaviorChoice composes each successful behavior branch with the same continuation. The spec branch uses settings at the returned unit, the local branch uses model settings and the assumptions-only branch invokes noStates. The control passes the actual returned type to modelStateType in all three cases.

## Checkpoint 203

The predicate collector checks each callable in list order, using the current state type and required arity. Source support comes from the setting lookup and its actual list members. The control specializes to the two-state step constraint setting. The enclosing lowering proof will check the collector against the five checker calls.

## Checkpoint 204

modelLowering now follows Check.lowerModel false directly. It derives settings, spec and behavior from the successful run and uses modelChecks for the property through expectation suffix. All action and predicate checks carry their actual states, including across imported specs. Only ModelInputs on entry and distinctness of the final callable order are needed. This completes the name-resolution counterpart of induct-expr's model lowering result.

## Checkpoint 205

modelExit uses the recorded model run at unit zero and obtains callable-order distinctness from the remaining checker history and selection. ordinaryAbsent joins this to setup, model entry and the late drain. The only local preservation hypothesis concerns the selected block when it is direct. Specialized resolution remains a separate obligation.

## Checkpoint 206

In BodyRecordNameSite, recordedAbsent follows the job at the recorded block index to identify its source unit. A single KeepsName proof over the two concrete addresses now protects both tables. The ordinary fallback uses the same occurrence charge even for queued bodies.

## Checkpoint 207

NameHead tracks one charged resolution in an action statement. The actual prefix determines the selected checker input by determinism. The charge excludes competing writes in both the prefix and the remaining statements and tail. The control puts the site after another statement.

## Checkpoint 208

NameHead.absent recovers the enclosing declaration and occurrence bound from the selected history. It transports the statement proof across block entry and exit, then applies recordedAbsent to the translator's lookup. The direct call control excludes action dispatch at the path span.

## Checkpoint 209

inferredHead splits the resolution budget across the pattern, annotation, callee and payload. The negative probe and the inferred value share the recorded intermediate state. The resulting proof follows the let's binding writes without treating the pattern as a match.

## Checkpoint 210

implicitAgreement retains the StmtPath when classifying direct calls to Some, Option::Some and the two rational builtins. The inferred branch uses the actual annotated input, negative probe, child run and post-binding state. Both resolution tables exclude a stale action lookup.

## Checkpoint 211

negativeAgreement keeps the same action head across method, generic and direct dispatch. This closes LocalConflict under selection and scan. ValuePath.reflectsLocals now derives translator absence for every checker miss, including the internal step spelling, without a separate action hypothesis.

## Checkpoint 212

Visit.uncoveredShort applies noLocalConflict to every failed direct row. It returns an actual supplied shorthand, its visible checker binding and either the self spelling or a destination mentioning Nat. An entirely free row needs no exception for internal spellings.

## Checkpoint 213

RecordScan.shortParts reads the source type at the exact shorthand identifier. The successful comparison and destination layout yield PartsAt at depth 64. No equality between the field's span and the record's span is needed.

## Checkpoint 214

RecordScan.readVar translates a visible variable at the declared layout, including top-level Nat checks and nested Nat conversions. The control reduces an actual singleton trFields call to this read with the source identifier's span.

## Checkpoint 215

Visit.visibleShort recovers compatibility after the actual preceding fields and follows the saved local resolution. It gives priority to a shadowing local, then uses receiverFor on a miss. The same proof handles plain, Nat and nested Nat destinations.

## Checkpoint 216

Visit.shortSource classifies each supplied shorthand from the visible checker binding or the committed nullary constructor. ShortSource.deeper transports these facts across the temporary used for a computed spread. The variable read is still performed in the destination environment.

## Checkpoint 217

RecordScan.orderedRow proves trFields succeeds and its terms have exactly the declared types. It consumes explicit child visits, shorthand lookups and inherited projections in one traversal. orderedRead retains the full tuple index and rules out truncation by zip. The control supplies two shorthands in reverse order.

## Checkpoint 218

Visit.orderedRecord constructs a ready value from the checked row and the smaller value induction. Variable bases keep the caller scope. Computed bases use the fresh base binding for both shorthand and explicit overrides. No DirectRow, receiver exclusion or Nat restriction is required.

## Checkpoint 219

Visit.orderedVariant uses the final declaration and recorded constructor index for both the row layout and the sum injection. Its fields use orderedRow, including visible, receiver and constructor shorthands. The only recursive translation premise concerns smaller checked values.

## Checkpoint 220

Visit.orderedStruct follows the actual checker split and consumes the smaller value induction in the target scope selected by the spread. The lane-local ScanCases.translate now calls it directly for uncoerced struct syntax, including named payloads. The induction and its remaining callbacks moved to BodyRecordScanCases to avoid an import cycle. The frozen #440 judgments, selection and limits are unchanged. Recorded conversions still belong to meet.

## Checkpoint 221

A specialized type does not by itself rule out an ordinary conversion.
`Visit.typeOverlap` uses both retained type slots at the same checked
visit. The expression lane's saved address and registry proofs reduce
a double hit to a queued method with formula return syntax omitted from
direct headers. The control excludes this overlap for a direct body.

## Checkpoint 222

A conversion source must either support a checker coercion or have
been retyped in place to Nat. Under this table invariant, a conversion
at a nominal visit must be ordinary with a specialized type. The
successful site check excludes both kinds of conflicting type write.
`Visit.nominalOverlap` reduces this case to the queued formula overlap.
The invariant still needs transport through the recording run.

## Checkpoint 223

The checker can write intermediate types when flattening an if-chain.
An ordinary replacement that changes a recorded source sets the
expression conflict flag. A keyed join keeps the previous source.
`ConversionSources.inner` handles both recording modes, including
intrinsic conflicts and checks with recording disabled.

## Checkpoint 224

An actual intrinsic check supplies both the active address and the
type at a clean address. `ConversionSources.trace` uses these facts
for the matching expected-value check, including keyed insertion
without replacement, ordinary assignment and in-place literal narrowing.
It needs the invariant only after the intrinsic body.

## Checkpoint 225

The declaration traversal now takes the observed property and the
proofs for its writes as arguments. The same mutual checker inventory
proves `checkedSources`, using the expression lane's lexical rules
and the two actual wrapper depths. `Visit.conversionSources` starts
from the checked model. Nominal structs at direct expression spans
therefore need no conversion assumption. A possible ordinary fallback
under a queued method with formula return syntax remains open.

## Checkpoint 226

The local scan determines a nominal owner for a record literal,
an update or a named variant. This also handles contextual option
constructors before assuming anything about conversions. An effective
destination would require a missing keyed conversion and both ordinary
slots at the very same span. The control checks the computed spread
case without supplying its owner.

## Checkpoint 227

At a scanned struct with a conversion, both ordinary observations
would have changed between resolution and the second drain. The
interval proof supplies the expression lane's signature, registered
formula and direct-write separation facts for that exact history.
Either ordinary frame suffices to rule out the remaining fallback.

## Checkpoint 228

The expression lane's ordinary frame takes the signature, registered
body and direct-write facts at the addressed span. `Visit.scannedStruct`
uses the frame for either ordinary table to eliminate the possible
fallback, then translates the actual declaration-ordered fields. This
is conditional on the frame proof. The control uses only the type
observation. No per-site conversion, lookup or owner fact is required.

## Checkpoint 229

The lane-local `ScanCases.translate` now dispatches structs before
the generic conversion case. Its `meet` callback excludes all structs.
The remaining ordinary frame obligation uses the type or destination
observation over the real recording interval. The expression lane's
frame proof still needs to be connected here. The frozen statement
and checker judgments are unchanged.

## Checkpoint 230

The same interval proof covers enclosing expressions via
`Visit.convertible`. Under the ordinary frame, `Visit.conversionRead`
gives the conversion callback the actual recorded source and its
eligibility. A field returning a nominal value cannot take that path.
A component with a destination now supplies its source without a
caller lookup. The source predicate still allows a Nat rewrite and
does not assert that the recorded destination matches this visit.

## Checkpoint 231

A clean conversion pair records both the checker compatibility test
and the coercion test, or a Nat source rewritten in place with the
same Nat destination. `ConversionPair.narrow` rules out any other
old destination during a literal rewrite, including for symbolic
range bounds. A sequence with incompatible element conversions
illustrates why the coercion test alone is insufficient.

## Checkpoint 232

The checker traversal now carries the actual destination in
`CoveredWant`. A clean keyed or ordinary lookup witnesses a
`ConversionPair`. A literal rewrite uses the preceding intrinsic
write to identify the old source, and proves that the earlier
destination must have been Nat. The control rejects a mismatched
Bool destination even when the source is an eligible integer.

## Checkpoint 233

`ConversionSources.pairOrCrossed` classifies effective translator
reads at a clean site. A mismatched pair requires a specialized
type, a missing specialized destination and both ordinary hits.
The earlier source-only exclusion now follows from this result.
A control checks that even in a specialized context the ordinary
type alone suffices when the specialized type is absent.

## Checkpoint 234

Under the same ordinary frame, `Visit.conversionPair` excludes
independent fallback using the actual checker history.
`Visit.destination` recovers the effective source and proves
that the recorded destination has the layout of the checked result.
The checker types may differ. This applies
to projections with no expected type as well as explicit fields.

## Checkpoint 235

The conversion callback now receives the actual pair, the checked
destination layout and the recursive comparison proof. The latter
comes from the selected site for nested destinations. Scalar Nat
ends the comparison immediately. The control runs `natMeet` on a
projected tuple with a nested Nat destination. Translation of the
underlying projection with the marker set is still open.

## Checkpoint 236

The root call context has no active conversion marker.
`ValuePath.unmarked` transports that fact through each statement
move and every ordinary value edge, including the extra temporary
under a computed spread. A destination hit therefore starts the
translator's marked recursive call at the first visit.

## Checkpoint 237

Given the marked recursive translation, `Visit.converted`
provides both value and expected-layout translation one step up.
It uses the recorded pair for nested `natMeet` and the same
`natField` proof for scalar Nat as explicit and shorthand fields.
The latter now share the proof instead of unfolding `toNat` twice.
The marked recursive translation is still an open obligation.

## Checkpoint 238

The local scan induction now calls `Visit.converted` on enclosing
expressions. `ScanCases.marked` requests just the inner translation
at one less fuel with the same address set in the context.
`ScanCases.meet` excludes all enclosing expressions. Structs
still discharge before this split. The marked translation remains
to be proved from the children.

## Checkpoint 239

The scan lemmas for stored fields and tuple components now retain
the actual conversion charge. A destination hit costs one step
before projection and expected-layout descent. The existing plain
cases specialize the same argument to zero charge.

## Checkpoint 240

The shared `Visit.fieldBranch` separates the actual derived call
from the stored receiver run, declaration and child scan. It
supplies the plain projection proof and a control for the marked
case. The latter consumes three steps before the receiver. The
recursive translation at that smaller budget remains open.

## Checkpoint 241

The plain and marked projections share `Visit.projectStored`.
`Visit.markedField` separates the derived call and obtains the
stored receiver's exact checker run, intrinsic type, layout and
smaller scan. Its child obligation is the receiver's expected-layout
translation at the parent marker, without a field index or a
translation of the projection. The control reconstructs the full
converted field from that smaller call.

## Checkpoint 242

The same conversion-pair proof now follows a protected child slot.
`Visit.receiverPlain` uses the receiver's checker run and the
field edge to exclude a nominal conversion inside a converted
projection. It uses the enclosing visit without manufacturing a
plain `ValuePath` for the receiver. The ordinary frame remains
the shared prerequisite.

## Checkpoint 243

A converted field of `self` now gets its receiver translation from
the actual checker trace and receiver scope. The marker does not
affect the variable lookup. A stored declaration rules out the
derived branch, leaving no child translation obligation. The
control exercises the Nat destination on a declared stored field.

## Checkpoint 244

The induction routes converted fields through `Visit.markedField`.
The generic marked callback can take a field only with a derived
checker run. The receiver callback takes the smaller projection
base with its exact scan and state. It excludes self, which is
translated from scope, and receives the proof that the nominal
receiver has no conversion. Other receiver translations remain open.

## Checkpoint 245

The checked path lookup is shared between plain values, derived
receivers and marked stored projections. `Visit.localBase` uses the
actual receiver trace followed by the parent recording. The
induction excludes both self and local paths from its remaining
receiver callback. The control discharges a converted stored field
of a local without a supplied resolution or child translation.

## Checkpoint 246

Both component branches use `Visit.componentBranch` to recover the
base run, its recorded tuple type and the selected index from the
actual checker visit. The scan accounts for the destination charge
before the projection and its expected-layout child. The control
checks the second component with a recorded destination.

## Checkpoint 247

The marked component shares its index and layout proof with the
plain branch. `Visit.markedComponent` requires only the smaller
operand translation at the marker. The operand can have its own
destination. The control reconstructs the full converted result
at the original fuel.

## Checkpoint 248

The checked local proof follows either field or component syntax
to the same receiver run. `Visit.directTuple` discharges a direct
operand whose own destination is absent. A tuple-valued local can
itself have a conversion, so that case remains separate.

## Checkpoint 249

A tuple operand can have a destination independently of its
component. `Visit.tupleDestination` follows its protected slot
and recovers both the checked pair and its layout. The nested
comparison follows from the operand's own scan using the same
`PartsAt.ofSite` proof as the outer conversion.

## Checkpoint 250

The induction now excludes components from the generic marked
callback. Direct operands use the receiver proof. For the others
the only translation requested is the smaller expected-layout
operand with the originating marker. Any operand conversion is
accompanied by its actual pair, layout and comparison proof.
The component control uses this dispatch to obtain trAt.

## Checkpoint 251

PartsAt.convert applies the recorded conversion at a fresh address
even when the incoming marker belongs to the parent projection.
The scan supplies the conversion bound and the translation context
supplies the layout. The control uses a tuple operand with a different
address and the operand's own destination.

## Checkpoint 252

Visit.tupleFresh derives distinct addresses from recording agreement
and the checked index. At a shared address, compatibility would
identify the two layouts at every depth. The tuple spends depth before
its item, so both would fail at every depth. This covers singleton
tuples whose translated type is identical to the component's. The
nested conversion control no longer assumes address separation.

## Checkpoint 253

The ordinary frame obligation from checkpoints 226–252 is closed.
`Visit.slotPair` uses `BodyExpr.Ordinary.intrinsic` with the pair
observer to obtain `ordinaryFrames`. At the address of the recorded
visit, `FormulaOverlap.absent` excludes the conflicting ordinary type.
The argument also covers a receiver or tuple operand through its
`ValueSlot` edge. The induction, its supporting theorems and their
controls no longer take a frame premise. Translation of general
marked operands is still open.

## Checkpoint 254

The operand check has no expected type. An empty set would fail
and a nonempty set would have set type. This gives
`ProjectionBase.ready` for nominal and tuple operands.
`Visit.tupleArgument` reconstructs both translations from one value
call, consuming the operand's own conversion step only when recorded.
The controls check both marker choices and their budgets.

## Checkpoint 255

Both projection callbacks now ask for the smaller value call.
`ScanCases.field` recovers the nominal argument, while
`ScanCases.component` applies the tuple conversion proof at the
operand address. Neither callback supplies an expected-layout
translation or a conversion proof. General marked value translation
and the derived-method continuation remain open.

## Checkpoint 256

The resolution scan pays for the path after the operand's own
conversion charge. `Visit.tupleLocal` reads the checked local at
the path span and applies that conversion at the expression span.
The converted component control now succeeds without assuming that
the local's destination is absent.

## Checkpoint 257

The self operand has a positive value budget even after charging
its conversion. `ProjectionBase.selfInner` obtains this from the
operand scan and reads the receiver slot under the chosen marker.
The control translates a converted component of self without a
destination premise for the operand or a recursive translation.

## Checkpoint 258

The scan induction selects `DirectOperand` by the checked scope
alone. Both projection callbacks exclude local and self operands
regardless of destination. For stored fields the checker supplies
conversion absence. Tuple projections use the indexed component
check to handle either destination branch.

## Checkpoint 259

The field continuation receives the exact callable signature.
`DerivedSite.dispatch` uses the retained getter row and
`BodyStmt.methodKeys` on the recorded history, together with the
owner declaration already in the site. `PendingCall` now requests
only the non-direct receiver and inlining of its actual term.
The control ties the translated key and retained result to the
same resolved name.

## Checkpoint 260

The derived receiver ends before the field-name write. Its own
post-state supplies the protected value slot, so the ordinary
frame argument rules out a conversion there too. Stored and
derived projections now exclude the same scope-bound operands.
For a direct getter receiver only inlining remains.

## Checkpoint 261

Moved the existing field resolution split and `fieldCallScan` into
`BodyRecordLocalScan` so path descent can use the same recorded key as
field dispatch. A control extracts the receiver scan at one less unit
without assuming the receiver is a direct read.

## Checkpoint 262

The records induction now follows a getter receiver at one less
translation unit. The edge requires an unconverted parent and a
function resolution at its field name. Slot, scope, table and scan
transport follow the same checker child as a stored projection.
The control descends through two getters with independent keys.

## Checkpoint 263

`DerivedSite.operand` reconstructs the checked receiver with the
layout used by dispatch. The child ends in the state consumed by
`noteRes`. The control uses two units of slack between the selected
path and the local scan, as at a let destination.

## Checkpoint 264

`DerivedSite.receiverReady` instantiates the smaller value induction
at the exact receiver scan. This derives both `tr` and `trAt` with
no restriction on receiver syntax. The control projects the computed
receiver term when the selected path has extra fuel.

## Checkpoint 265

`ScanCases.derived` now requests only inlining on the exact typed
receiver term. `ScanCases.pending` builds the shared `PendingCall` from
the smaller checked visit and that inlining obligation. This preserves
the interface used by the expression lane at `2171883b8`. The ordinary
getter case uses this proof in `ScanCases.translate`. Conversion-marked
getter calls and the inline body proof remain open.

## Checkpoint 266

The field scan now retains the recorded conversion charge through
dispatch. `getterBudget` gives both the receiver and inline call the
same remaining budget. The marked control exercises a positive charge
and the nested ordinary control still spends one unit per getter.

## Checkpoint 267

`DerivedRun.site` recovers the method key, receiver layout and two
scan jobs at the post-conversion budget. The ordinary field proof
uses the same extraction as the marked control, including the exact
resolution write following the receiver.

## Checkpoint 268

`DerivedSite.project` consumes one call with the caller's marker
shared by the receiver and the inlined body. The ordinary proof
selects the existing marker. The marked control sets it to the field
span, so dispatch does not charge the conversion twice.

## Checkpoint 269

`DerivedSite.receiver` and `DerivedSite.finish` allow the caller's
marker to vary while keeping dispatch in the original checked context.
A marked direct operand still needs only the inline body. The shared
`PendingCall` has the same parameters as before.

## Checkpoint 270

`ScanCases.translate` handles every field before the general marked
case. A derived read uses the recovered site, callable registration,
receiver conversion absence and direct operand proof. The remaining
`convertedCall` obligation covers computed receivers under the field
marker and inlining on the translated term. The control consumes the
marked result through the enclosing conversion.

## Checkpoint 271

The tuple-self control is conditional on a tuple component visit.
A separate control starts at a requested state method with a nominal
state. From the committed entry and frame it derives the checker
result for self and the translated variable under a field marker.
It assumes neither a component visit nor a receiver translation.

## Checkpoint 272

`Visit.converted` no longer assumes a fresh marker. When it already
matches this span, `Enclosing.more` uses `Fuel.atType` and excludes
the expected-type literal shortcuts to recover the result at the
larger budget. Otherwise the ordinary conversion proof applies.
This prepares for nested receivers under an outer marker.

## Checkpoint 273

`ValueScan.atStatement` proves that clearing the translator's
conversion marker gives precisely the statement's selected scan
context. The control changes the receiver's translation marker
while retaining the original scan. This uses the committed request
and each actual statement transition.

## Checkpoint 274

Use the statement scan throughout the records induction, including when a caller conversion has marked the translation context. Visit.saved carries the ordinary pattern table vacancy from the selected committed run into the scan. The control asks for that vacancy at a field visit under a caller marker.

## Checkpoint 275

A getter with a recorded destination descends with the caller's marker and two fewer units. ValuePath.marker tracks the recorded destination through further children. DerivedSite.markedReceiverReady supplies the computed receiver by induction, including a nested field in the control. ScanCases.convertedCall now asks only for inlining on the receiver term returned by tr.

## Checkpoint 276

Both stored fields and tuple components descend through conversion, projection and trAt. The control projects a component of a stored tuple field. The marked component and plain field spend five units together and reuse the original statement scan.

## Checkpoint 277

ProjectionBase.fromPath supplies tr and trAt from the same checked receiver run and the path-specific marker. It keeps the scanner budget separate from the expression path budget, including two units of slack at a let.

## Checkpoint 278

Visit.markedField passes the actual absence of a derived resolution and the remaining budget to the stored branch. Visit.storedProjection consumes those facts to build the child path. The stored-field control now requires no ScanCases value.

## Checkpoint 279

Visit.componentProjection takes the expected-layout result of the smaller visit directly. The component control drops its ScanCases assumption, including when the tuple has a conversion of its own. The induction no longer needs a separate computed operand premise for either projection.

## Checkpoint 280

Both computed getter branches now use ScanCases.inlineGetter. The recorded destination determines the caller marker and the remaining budget. The existing plain and marked getter controls exercise both reductions. Inlining on the exact returned receiver is still open.

## Checkpoint 281

tupleRemaining recovers the budget after any recorded conversion and proves the exact scan at each index. For the second element of a converted pair the control spends four units, including the outer conversion.

## Checkpoint 282

ValueEntry identifies a plain or converted descent by the recorded destination. The element edge uses that evidence to charge the parent, preserving the actual prefix run, expected type and child state in both cases. The control follows the second element of a converted pair.

## Checkpoint 283

The same induction over BodyExpr.Items now translates every suffix in its actual caller context. ValueEntry.charge removes the recorded charge from the local scan independently of the expression path, keeping their original slack.

## Checkpoint 284

ValueEntry.tupleTerm translates a tuple using the same item and layout induction for both caller modes. The marked branch skips only the current tuple's conversion, and the ordinary branch keeps the caller's previous marker. The pair control supplies only smaller checked visits.

## Checkpoint 285

Visit.tupleReady handles absent and present destinations using smaller visits under the recorded marker. ScanCases.translate handles tuple construction before the generic conversion split. ScanCases.marked excludes tuples, and the new control obtains both translations for a nested pair without assuming ScanCases.

## Checkpoint 286

Reuse ValueEntry for matches. Both the scrutinee scan and the arm plan use the post-conversion budget. The marked Boolean wildcard control follows the ordered test without requiring a successful constructor lookup.

## Checkpoint 287

Use the same entry evidence in the scrutinee path, scan and checked visit. The control translates the scrutinee under the match marker from its actual checker result. The path can exceed the local scan by two units.

## Checkpoint 288

The ordered result is derived from the original checked visit and the actual target queue. sequentialValue now ties the translation context to the recorded entry. The Boolean control uses the translator's constructor refusal and does not assume a constructor table.

## Checkpoint 289

The constructor chain now runs at the translation context fixed by ValueEntry. The original visit still supplies each selected checker branch. On a completed refusal, retry uses the original queue budget under the same marker. A control forces an ordered Option match and supplies no payload translations.

## Checkpoint 290

scannedValueDispatch uses the selected scan at the original caller and the translation context fixed by the same recorded entry. The Option control now requires the ordered arm plan before supplying the retry queue. It does not supply a probe refusal proof or payload translations.

## Checkpoint 291

`QueueAt.route` lifts a reached head to the statement lane’s
`Sibling.Route` while retaining the original body and source span.
The control expands a disjunction and skips a conditional first
alternative. Both steps count toward the fuel of the original row.

## Checkpoint 292

The checker visit stays at the caller while `queuePlan`, `valueQueue`
and `scannedValueQueue` use the caller with its translation marker.
Only the unit and final tables enter the lookup proof. The control
checks the first `true` head in a marked match with a `false` fallback.
A checker run rejects the original singleton for missing `false`, then
accepts the two arms. Translation uses the resulting recorded tables.

## Checkpoint 293

`scannedValueMatch` accepts either recorded entry. It debits conversion
before locating the scrutinee and hands both dispatch strategies the
same caller. The Boolean wildcard control now uses a caller entry
without assuming a conversion on the Boolean result (checkpoint 331).
It needs no constructor lookup hypothesis.

## Checkpoint 294

`QueueAt.orderedRow` uses the recorded scrutinee and the expression
lane's inference schedule. Statement replay locates the original
checked row. `RowAt.orderedLocals` then transfers absence to the exact
`matchPat` result, even for a later alternative. The control extracts
the checked body and reverse visibility together after a skipped test.

## Checkpoint 295

`ScanCases.translate` excludes matches from the generic marked
callback. `ScanCases.matchTerm` applies the smaller scrutinee hypothesis
under the paid marker and hands each ordered branch its original
checked row, route and reverse visibility at the returned pattern
context. Nonliteral arm bodies and general payload induction remain
open in `ScanCases.arms`. The control uses a conditional first head
and a wildcard fallback.

## Checkpoint 296

Ordered and flat arms now share the same scrutinee schedule and
indices from `matchIndices`. `ValueChain.payloadRow` gets constructor
membership from the remaining chain, then uses `selectedFlat` to
recover the checked row, writes, exports and reverse visibility. Its
control reads the body under the context produced by one field let.

## Checkpoint 297

`ValueChain.keep` transfers the statement path's freshness for
`m`, `p` and `ignore` through the records paths, including a computed
spread. Only sum suffixes extend the environment before a payload.
The control takes a second constructor and checks both payload roles.

## Checkpoint 298

`ValueChain.payloadFrame` carries the caller through the scrutinee
and the inference prefix, installs the field lets via `FieldWrites.install`
and exports to the same checker state that reflects local absence.
The control probes fields in reverse declaration order.

## Checkpoint 299

`Visit.armTrace` takes the body from the selected row. Its trace
retains both checker wrappers and the common layout before and after
conversion. Ordered branch induction now receives this trace at the
same state as reverse visibility. The retry control checks both facts.

## Checkpoint 300

`Visit.payloadChildren` passes the selected body trace, frame and
reverse visibility directly to the pending flat branch. The marked
scan supplies the payload budget after conversion and two dispatch
steps. General body translation remains a premise for both strategies.

## Checkpoint 301

`ValuePath.matchSpace` transports the statement lane's freshness
and tag evidence through marked children and computed overrides. A
control reserves the match temporary two levels down. Flat read
preservation now delegates to `BodyExpr.ChainEnv.keep`.

## Checkpoint 302

`QueueAt.orderedRow` now supplies the forward frame as well as
reverse visibility. Statement replay checks the reached leaf, then
`Sibling.installed` transports its exports into the source arm. The
successful test fixes the actual lets and context. The marked retry
control now checks both scope directions at the recorded body.

## Checkpoint 303

`ArmTrace.receiver` closes an unconverted self read at the arm's
expected budget. The frame supplies the receiver variable and its
layout. The control derives that frame after installing a named field.

## Checkpoint 304

Both callbacks now require translation only for the remaining arms.
`ArmTrace.pending` handles a plain receiver under the frame installed
by the selected pattern. In the ordered case the final state follows
from `patternCaller` at that same result.

## Checkpoint 305

`armPathScan` recovers the value scan under the installed pattern
context from the arm's expected scan. Path resolution depends on
the underlying context. A constant opens its own declaration source.
The control keeps the name and expression spans distinct.

## Checkpoint 306

`localArmValue` derives local resolution from the pattern frame,
the actual path check and the final table suffix. The control takes
the scan at expected type and checks the projected budget. Supplying
the suffix and ruling out specialization shadowing at arm exits are
still open.

## Checkpoint 307

`Visit.armDuring` uses `RowAt.suffix` and `ArmSteps.interval`
from expression induction. The successful body fixes the state
before leaving scope. The reverse-field-order control connects
that exit to the final tables.

## Checkpoint 308

Visit.armFree transports the recording mode through the scrutinee, the
actual inference prefix, pattern and body. In ordinary mode the enclosing
visit rules out a specialized resolution at every site. The payload control
now checks this alongside the suffix interval.

## Checkpoint 309

Visit.armLocal reads the local using the installed pattern frame, the
row's actual body run and its suffix interval. Its control uses a marked
match with a named payload. It assumes a successful local lookup at the
selected row and no conversion on the read.

## Checkpoint 310

Both arms callbacks now ask for OtherArm. Visit.closeArm supplies the
local-path case with the selected row and scope. Flat branches reuse
ArmContext.sameCaller and ordered branches reuse patternCaller. The
named payload control discharges the residual callback by exclusion.
Converted local reads and general compound bodies remain open.

## Checkpoint 311

BodyRecordInline imports BodyExprGetter downstream of BodyRecordScanCases
to avoid a cycle. DerivedSite.getter supplies the receiver check, name
write, dispatch, signature and actual inline scan at the scanner context.
The control recovers the registered getter with self and no explicit
parameters using GetterSite.declaration from induct-expr at 1e0a12c36.

## Checkpoint 312

ValuePath.noRecBindings starts at the selected statement path and
follows records edges including marked receivers and computed spreads.
Visit.getterRoute uses the actual frame's active list. A foreign getter
or a different key is inactive even under a conversion marker.

## Checkpoint 313

DerivedSite.getterChecks combines the shared declaration and scan checks
with the records caller. For inactive getters it recovers the block scan
and strict budget bound. The caller and scan context agree on the
stacks used to select the route.

## Checkpoint 314

DerivedSite.inlineTerm invokes BodyExpr.GetterInline.ordinary with the
actual records caller, receiver and remaining budget. GetterWork only
asks for an inline result for an active call or a recursive retry. The
marked control uses a different key and supplies the callee block and
return scan without assuming an inline result.

## Checkpoint 315

ScanBranches.withGetters builds ScanCases from the other branches and
GetterBodies. The latter is indexed by the checked field visit and the
actual translated receiver at the remaining budget. Both plain and
marked controls now use this construction. Recursive calls, retries,
return scans and translation of callee bodies remain open.

## Checkpoint 316

localArmReady uses ValueEntry at the local expression's own span. Both
cases read the checked binding through the actual body exit. A recorded
destination spends one additional step before the inner read. The
control starts at the expected scan and checks the exact remaining
budget. Reassembling the conversion still needs destination agreement.

## Checkpoint 317

ValuePath.slotAgreement reads the stored type after a descendant's
expected check. Visit.slotDestination pairs that read with the recorded
destination and transports the child layout through compatibility.
Visit.destination uses the root slot, and the control uses a match
scrutinee whose layout may differ from the match result.

## Checkpoint 318

ValueSlot.arm uses RowAt.suffix and ValueArms.separate to protect the
selected body's recording in checker order. The local prefix proof
handles both earlier and later arms. During.viaValueRun carries the
result through the enclosing match. The control reads a compatible
type for the actual checked row and the exact result without a hint.

## Checkpoint 319

Visit.armDestination transports the checked arm's stored type and
destination to the context installed by translation. Only the caller
must agree. The proof uses the value scan to supply PartsAt and the
arm result layout from RowAt. The named payload control reads the
destination at the path expression's span inside a marked match.

## Checkpoint 320

Visit.armLocal now handles the three possible routes at a local read.
An absent destination uses the plain result, an already installed
marker uses the inner result with extra fuel, and a fresh destination
uses the recorded conversion parts. Both match strategies exclude
local reads from OtherArm. The named payload control no longer assumes
the absence of a conversion. Other expressions remain open.

## Checkpoint 321

Visit.convertedArm takes a smaller marked result at a checked row
and returns the expected translation. It uses the actual destination
and handles an inherited marker by lifting the expected result alone.
Local reads use it directly. The field control is conditional on the
smaller translation. Set literals still require their own handling.

## Checkpoint 322

armSelfScan transfers the expected receiver scan to the installed
arm's caller and retains the strict conversion charge. Its control
checks that two units cannot pay for the expected wrapper, a recorded
conversion and the receiver read together.

## Checkpoint 323

checkedReceiver factors the receiver lookup out of the projection and
plain arm proofs. It takes an intrinsic checker run and the layout in
the installed scope, so a surrounding expected check need not return
the same type. The control uses the remaining marked scan budget.

## Checkpoint 324

Visit.armReceiver handles an installed receiver with or without a
recorded conversion. The expected scan pays for the marked inner
read, and Visit.convertedArm restores the wrapper. The payload control
now leaves the receiver's destination unrestricted.

## Checkpoint 325

Visit.closeArm discharges receiver and local reads before calling
OtherArm in both flat and ordered matches. The named payload controls
use the dispatcher and rule out the remaining callback by the shape
of the receiver or the checked local binding. Nonlocal paths and
marked Boolean literals remain open.

## Checkpoint 326

Visit.booleanSlot uses compatibility with the actual checked result
to identify a Boolean source. The protected slot then excludes both
kinds of conversion pair, including a fallback to an ordinary write.
Its scrutinee control needs no destination or recorded-type premise.

## Checkpoint 327

booleanLiteralResult follows the successful expression trace through
the intrinsic run and expected-type check. The row control extracts
the Boolean type with an arbitrary checker-supplied hint.

## Checkpoint 328

Visit.armBoolean transports both recorded lookups through the actual
arm row and caller. It needs a successful non-immediate expected scan
and the Boolean checker result. The path control exercises a nonliteral
body with an enclosing marker and a distinct installed context.

## Checkpoint 329

OtherArm excludes Boolean literals independently of the caller's
marker. Visit.closeArm uses the selected row to refute a destination
on the literal itself. ValueBranch.atExpected then translates it
at the scanned budget in either strategy. The control retains an
inherited marker and supplies no conversion lookup.

## Checkpoint 330

Visit.booleanArms uses the checker's arm permutation to recover each
source literal. It discharges both queues without requiring a plain
destination lookup per body. The Boolean wildcard control now supplies
only the outer and scrutinee lookups.

## Checkpoint 331

Visit.booleanMatch combines the checked scrutinee and both arm queues
at the entry budget. The wildcard controls no longer assume either
child lookup. The earlier fixed destination on a Boolean result was
too strong. An enclosing marker can be inherited even when the
match itself needs no conversion.

## Checkpoint 332

Visit.booleanMatchPlain follows the first checked row, using its
accepted hint for an explicit expectation or its sibling join for
inference. The result cannot have a recorded destination. The wildcard
translation control now requires only selection and the checked visit.
An empty arm list is excluded because it supplies no result witness.

## Checkpoint 333

Visit.literalMatch handles every scrutinee through its smaller visit.
The local path, generic path, stored receiver field and nested tuple
controls no longer assume unconverted literal bodies. The Boolean
scrutinee proof uses this same rule.

## Checkpoint 334

Visit.finalPathWrite now retains the strict budget after conversion.
scannedNullary uses the same resolution and payload index for a plain
or marked constructor at that smaller budget. Its path control keeps
the source name and expression spans separate.

## Checkpoint 335

Visit.genericReady uses the checked member and injection at the
charged budget. The generic scrutinee control no longer assumes an
absent conversion. ScanCases.translate now leaves only ordinary paths
in ScanBranches.marked. The separate meet and other cases remain.

## Checkpoint 336

scannedPath dispatches from the checked path run under a plain or
marked entry. scannedLocal and scannedNullary both use the remaining
budget. The fallback retains the checker evidence for a constant or
atom, and the ordinary constructor control no longer assumes a plain
destination.

## Pattern replay at c3ddfc892

`scannedReplay` derives a clean replay from the successful shared arm
plan. Both flat dispatches, ordered entry, and retries use this fact
before selecting children. A changed role stops at `PatternReplay`,
including a changed constructor in a nested payload. The control records
the two occurrences of `None` and the enclosing `Some` at distinct spans,
then changes only the inner role to a binding.

The later-alternative proof keeps the checker's actual final state.
`AlternativeRuns.restore` follows the checked scope transitions even
when later alternatives write roles. Only the first product of the
suffix needs lookup evidence for `AlternativeRuns.bodyReads`.

## Checkpoint 337

At a marked ordinary path, `Visit.markedPath` handles local and
constructor reads and excludes a nominal atom via `Visit.convertible`.
The only remaining `ScanBranches.markedConstant` case has the actual
resolution write, definition check, and matching final resolution.
The control needs only exclusion of a constant at the path span.

## Checkpoint 338

`Visit.pathReady` gives readiness at the original scan budget, including
any conversion. It takes either the checked local lookup or exclusion
of pending constant and atom reads. The ordinary constructor control
no longer supplies a value entry. The local match control no longer
assumes an unmarked scrutinee.

## Checkpoint 339

`Visit.tupleReady` now requests the smaller proof only for an actual
element at its own scan depth and budget. The mixed tuple control
combines ordinary and generic paths without assuming an unmarked tuple
or unmarked elements. Prefix preservation comes from the shared scope
proof.

## Checkpoint 340

`Visit.pathMatch` selects the match entry and translates its local
or constructor scrutinee at the smaller budget. Boolean bodies use
the recorded rows. The nested tuple control removes all three
destination assumptions, for the tuple, each match and each path.
It retains the source shapes and excludes pending path resolutions.

## Checkpoint 341

A successful arm plan covers every `ArmLeaf` even if a flat probe
skips it. `ArmLeaf.replayed` follows each expansion down one level.
For a path, `ArmLeaf.pathRole` obtains the scanner's comparison with
the first recorded role at that pattern's span, including the owner
and index in the constructor case. The control follows a second
alternative into a nested disjunction.

## Checkpoint 342

`QueueAt.leaf` retains the source arm through each expansion and
conditional tail. Value branches and action origins now use this
single induction. The same evidence gives role agreement for the
constructor at any reached path head, with the original plan budget
independent of the current queue budget.

## Checkpoint 343

`replayNamed` splits the actual struct lookup from the named variant
case, preserving each supplied field's type and pattern. The shorthand
control uses `replayPathRole` at the synthesized identifier span. It
starts at replay, before the separate struct pattern limit.

## Checkpoint 344

`replayPositional` pairs each supplied subpattern with its declared
field. The nested Option control recovers both indices from replay,
using the outer type at `Some` and the payload type at `None`.

## Checkpoint 345

`replayField` follows the shared `PatternFields` traversal for tuples
and positional or named payloads. Each child spends one replay level,
regardless of translation cost or declaration index. The control
reaches a constructor in the second tuple slot under an arbitrary
payload field. Struct shorthand remains covered by `replayNamed`.

## Checkpoint 346

`Visit.replayLeaf` reconstructs the enclosing scan and the scrutinee
type from the selected value visit and its checker run. The caller
supplies neither a successful arm plan nor a final constructor table.
`scannedEntry` handles the destination charge here and in path matches.

## Checkpoint 347

`stepReplayLeaf` obtains the scrutinee check and arm loop from the
reached action. The same result supplies the source origin and the
type used by replay. The control recovers the binding or constructor
role in a later alternative without a separate scan, type read, or
assumption about the final constructor table.

## Checkpoint 348

`QueueAt.patternPassed` follows the reached prefix back to the
successful ordered plan. A failed test there would give the same
pattern issue, including its location and kind, at the original plan.
The control passes a nullary constructor before testing a binder in
the value translator's deeper scope.

## Checkpoint 349

`stepOrderedScan` recovers the ordered suffix from a selected action.
Only flat variants require evidence of a first refusal at the actual
payload layout. The checked arms and the successful replay plan rule
out exhaustion. The later Boolean alternative control now obtains its
own pattern scan.

## Checkpoint 350

`stepOrderedHead` recovers the layout, source origin, replay and
successful pattern result with ready lets at each ordered head.
The action body passes its own scan at the remaining budget.
The exhaustive Boolean control derives the first test and reaches
the second alternative without supplying either scan or the layout.

## Checkpoint 351

For a reached constructor probe, `stepFlatHead` gives the selected
leaf's origin, actual payload bindings, replay and full-budget action
scan. The Option control passes the first constructor and takes the
second through a wildcard, with no separate replay assumption.

## Checkpoint 352

`roleRecording` extracts the scrutinee type and full role from the
scanner comparison. Ordinary fallback requires an absent specialized
entry. The control rules out replay of a constructor when that entry
records a binder, regardless of what the ordinary table contains.

## Checkpoint 353

`Origin.sourceRun` gives the source split and checked prefix for
an action head. After expansion the original pattern supplies the
state passed to the body. The later path control now recovers the
whole alternative check alongside the replayed path role.

## Checkpoint 354

`ArmLeaf.stepSource` supplies the original `PatternPath`, full replay
and exact checker result for a selected action. An ordered queue control
recovers these inputs after arbitrary earlier tests. It takes the layout
only as the index of its queue, without a separate lookup premise.

## Checkpoint 355

`PatternPath.tupleReplay` splits the checked component run into its
prefix, selected check and suffix. Replay descends one level per tuple.
The control reaches the second element of a nested pair and recovers
its actual input after both preceding checks.

## Checkpoint 356

`InferenceOrder.probes` identifies the source-arm search used by
the pattern path with the checker's search over unguarded inputs.
Only in-range indices enter the comparison. The empty-set control
selects the second body and then returns to the first source arm.

## Checkpoint 357

`BeforeRow.enter` follows the actual earlier patterns and bodies
through scope exit. Distinct indices prevent an early stop, including
when source arms have identical syntax. The control recovers entry
for index zero after inference starts at index one.

## Checkpoint 358

`InferenceOrder.patternPath` combines the search and prefix at the
same source index. It uses the parent's recorded scrutinee and the
actual scope entry. Supplied result types skip the search. The
unannotated control enters index zero after checking index one.

## Checkpoint 359

`ArmLeaf.valueSource` recovers the scrutinee check, original
pattern path and replay from the selected match. The control uses the
second Boolean alternative and obtains the body check in the actual
pattern result state, with the checker-chosen expectation and layout.

## Checkpoint 360

`Visit.patternAtIndex` recovers the full replay depth, scope entry,
pattern result and expected body check without losing the original
index. The empty-set control derives the nonempty sibling's earlier
visit from the selected match and proves the first body's expectation
is present.

## Checkpoint 361

`checkedPathObservation` recovers the actual probe and role-table
update for a binding or a nullary constructor. It covers later
alternatives via the existing export proof. An update preserves an
earlier entry, so this result alone does not identify the final lookup.

## Checkpoint 362

`ValueRuns.roleInterval` composes the statement lane's committed
intervals across scope entry, the checked pattern, its body and scope
exit. The induction only covers the actual sibling indices. A reversed
pair of short paths with Boolean bodies preserves the selected read
even if the body span coincides with the watched pattern span.

## Checkpoint 363

`ValueRuns.patternIntervals` uses the unique inference indices to
exclude the selected arm from both sibling obligations. The prefix
ends after entering its scope. The suffix begins at the actual body
result. The control recovers the second pattern after a short path
and a Boolean body without assuming that the target preserves its
own role.

## Checkpoint 364

`Visit.roleIntervals` follows the inference permutation and the
restored source row. It uses the existing `coverageState` proof (now
public) and the shared recording step for the expected conversion.
The remaining local premises cover only the scrutinee and other arms.
For a singleton path match with a Boolean scrutinee and body,
the control derives both intervals around the pattern with no role
premises. The outer checker history still needs to reach the match
and carry the result to the final read.

## Checkpoint 365

`BeforeRow.frame` composes the shared `armPreserves` proof across
earlier rows. `InferenceOrder.patternFrame` also accounts for the
scrutinee, seed probes and scope entry. `Visit.roleIntervals` now
returns the frame at the exact pattern input. The path control checks
the recording flag, unit and callable owner at that state.

## Checkpoint 366

`shortRoleResult` combines the first write and surviving read from
`BodyStmtRoleFrame` with the scanner's replay. The actual checker
result agrees with the final lookup for a short name. The constructor
control recovers the index without assuming equality of constructor
tables. Payload fields and the two outer intervals remain separate.

## Checkpoint 367

`Visit.shortRole` supplies the checked path, exact role result and
body layout from outer history, scrutinee, sibling and body induction.
The Boolean control needs just the outer intervals and a short path
at the selected match. It derives the binding result at the checked
input and does not assume a constructor lookup or a pattern run.

## Checkpoint 368

`orRoleInterval` consumes the exporting pattern's actual result and
then the scoped tail. `AlternativeRuns.roleInterval` reuses bounded
replay, supplying the accumulated interval to every child. The
control checks two short paths at distinct spans against a separate
watched role without assuming a state for the second alternative.

## Checkpoint 369

`occupiedShortInterval` transports an existing specialized entry
along the committed prefix. A repeated same-span pair of alternatives
cannot displace that entry. This argument uses specialized occupancy
only. An ordinary hit alone cannot rule out a later specialized write.

## Checkpoint 370

`PatternPath.tupleIntervals` splits the checker traversal at the
specified component. Its prefix and suffix share the actual pattern
scope. The control selects the middle component, retaining both
surrounding path checks and the child's smaller replay depth.

## Checkpoint 371

`patternListFrame` combines the checker's lexical and state effects
for the actual prefix. Earlier tuple components may add names to the
current scope. They preserve the receiver, outer scopes and complete
recording mode, including the flags that select the role key.

## Checkpoint 372

`tuplePrefixFrame` uses the shared ordered pattern translation on
the checker prefix. Its result supplies the child's frame with the
actual translated lets and context. The control checks a binding
before the second component. The prefix lookup and scan budget are
still inputs at this step.

## Checkpoint 373

`tuplePrefixBudget` recovers the prefix budget and the exact
remaining fuel at the selected component. The control computes a
two-field scan and obtains one step for the second wildcard.

## Enumeration from the checker

[Syntax](../../formal/Surface/Surface/Syntax.lean#L47) and
[`exprBodyAt`](../../formal/Surface/Surface/Check/Expr.lean#L776)
have 37 expression constructors. Nine enter this family, counting shared
dispatch for paths and calls. The table includes the helper folds and
the action entry. The common recording, conversion, layout and fuel cases
in the [statement](whole-bodies.md) apply throughout.

| Expression | Checker split and obligation |
| --- | --- |
| `.struct` | `structExprAt` resolves Self, named, explicit or inferred generic owner, or a named variant payload. Split empty and nonempty rows, explicit destination, local (including Nat), constructor shorthand and inherited fields in declaration order. Split absent, variable and computed bases. Reject variant spread. Apply `OptionStruct`, `ConstantShorthand`, `AtomShorthand`, `NestedNatShorthand` where applicable. |
| `.field` | Stored projection by owner and field index, or `derivedField` call with the checked base as receiver. |
| `.tuple`, `.component` | Empty and nonempty products, matching component expectations or inference, checked index and nested projection. |
| `.path`, `.genericPath`, `.call` | Nullary, positional and specialized variant constructors. Preserve declaration precedence and argument order. Split contextual Option from inferred `Some` and `InferredQualifiedSome`. |
| `.match_` | Value inference may check another arm first. Restore source order after joining. `stepAt` checks scoped step branches in order. Both require exhaustiveness. Split flat dispatch, retry, sequential empty suffix, alternative expansion, unconditional stop and conditional continuation. |
| `.guardedMatch` | The checker rejects action guards. For values it checks the ordered arms and guards. Only unguarded arms contribute to exhaustiveness. The scan reports `GuardedMatch`. |

All nine [`PatternKind` cases](../../formal/Surface/Surface/Check/Expr.lean#L2563)
enter `patternAt`. Use each actual result's context and ordered lets.

| Pattern | Cases |
| --- | --- |
| `.wild`, `.path` | Unchanged scope or nullary constructor. If lookup fails, reject qualified paths and uppercase names registered as constructors. Otherwise bind the path text for zero or one segment. Distinguish a first binding from a repeated alternative lookup. |
| `.int`, `.bool`, `.bitVec` | Integer or contextual fixed-width test, Boolean test, explicit `BitPattern`. |
| `.positional`, `.named`, `.tuple` | Empty and nonempty projection lists, recursive subpatterns, explicit fields, shorthand and omitted rest fields. Check struct fields before trying a named variant. For a recorded struct, `structPatternLimit` gives `StructPattern` at the pattern span with positive fuel. A repeated field in a named pattern is a checker rejection. |
| `.or` | Ordered expansion at arm heads, including the binding obligation above. `NestedAlternative` outside expansion. |

[`letPatternAt`](../../formal/Surface/Surface/Check/Expr.lean#L2209)
accepts single names, wildcards binding `_` and recursive tuples.
Named struct lets require `structLets`, which `StmtReached.plain`
rules out at selected ordinary sites. Experimental struct bindings incur `StructPattern`.
`bindersAt` accepts names and tuples. Keep the checker's `(tuple)` and
bound action's `(step)` separate from source names. Check
`RefutableBinding` on destructuring. Of the three statement forms,
`.let_` uses those binding rules, `.require` adds no binding and
`.requireLet` requires a refutable pattern and extends only the suffix.

Of the five type forms, `tyAt` builds `.tuple` and `.range` directly,
resolves `.path` and selected `.anyTrait`, and rejects `.fnType`.
For range fields, follow both `boundConstAt` results at their recorded
owner and unit, with no lower adjustment and the exclusive upper
adjustment. Check the generated `typeOkOf` through nested layouts.
