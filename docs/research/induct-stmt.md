# F0019, #440. Statement induction

[BodyStmt](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean)
uses the actual checker runs underneath [the proposed statement](whole-bodies.md).
The `experimental-whole-batch` recipe builds it and checks all 107 named
theorems with [the axiom audit](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean).
Theorems `valueInduction` and `actionInduction` prove
statement composition conditional on the indicated child hypotheses and
lookup equations. Neither asserts whole-model soundness.

## Enumeration

[Syntax](../../formal/Surface/Surface/Syntax.lean#L102) has one block
constructor, `mk stmts tail span`, and three statement constructors.
Both inductions eliminate `Stmt` without a default case. The following
rows split them by the [checker](../../formal/Surface/Surface/Check/Expr.lean#L2088).
Every row is handled by the inductions. The remaining read equations are
explicit premises of the theorems. There are no admissions in the module.

| Checker branch | Translation step or rejection |
| --- | --- |
| `blockAt`, empty list | `valueNil` passes the checked tail term through unchanged. |
| `blockAt`, `let_`, single name without annotation | `valueName` consumes the expression child before extending the environment. |
| `blockAt`, `let_`, annotated name | `letTerm` uses annotation replay and the value or destination child. `annotatedTail` reaches the empty suffix. |
| `blockAt`, `let_`, wildcard or tuple | `valuePattern` consumes the pattern child, wraps its lets in order and checks the suffix at the tail layout. |
| `blockAt`, `require` | Impossible by `valuesInduction`. |
| `blockAt`, `requireLet` | Impossible by `valuesInduction`. |
| [stepBlockAt](../../formal/Surface/Surface/Check/Expr.lean#L2680), empty list | `actionNil` preserves the tail at the same continuation. |
| `stepStmtAt`, `let_`, `one_of(maps(d,r))` | `stepDraw` supplies the suffix to the maps child under the pick temporaries or directly for symbolic keys. |
| `stepStmtAt`, `let_`, other `one_of` | `stepDraw` binds the element of the translated set. `binaryDraw` checks a two-argument call other than `maps`. |
| `stepStmtAt`, `let_`, bound action with a path | `stepBound` supplies the callee with the continuation under the result binding. |
| `stepStmtAt`, `let_`, bound action without a path | `stepBound` binds the step tuple and `wrapAction` introduces the ordered pattern bindings. |
| `stepStmtAt`, `let_`, ordinary value with a simple name | `stepName` uses the negative action lookup, translates the RHS and binds the name. |
| `stepStmtAt`, `let_`, other ordinary pattern | `stepPattern` consumes the pattern child and wraps the bindings in order. |
| `stepStmtAt`, `require` | `guardRun` recovers the Boolean check and its post-state. `guardCons` guards the translated suffix. |
| `stepStmtAt`, `requireLet` | `stepMatch` guards the suffix with the pattern condition. Only that suffix receives the bindings. |

`blockRun` retains the loss of literal status for nonempty value blocks.
`stepBlockRun` keeps the action scope around the whole loop. `stepsCons`
and `valuesCons` recover each intermediate checker state. The folds keep
checker depth constant and quantify over independent translation fuel.

## Tail and branch boundaries

* [stepBranchAt and stepAt](../../formal/Surface/Surface/Check/Expr.lean#L2799)
  dispatch a block or another step. `actionBlock` and `valueBlock` lift block
  results. `actionIf` preserves both guards in order. `valueIf` uses the
  recorded join type. The checker flattens else-if chains and rejects a
  missing else in both modes. Extracting the children from that loop remains open.
* There is no assignment or early-return statement. Each branch returns
  its tail. A field update uses `ExprKind.struct` with a base. For init
  and next, `returnStruct` passes the result to the continuation and
  `stateResult` discharges the top return. The record child must still
  derive the row for construction, variable spread or computed spread.
  `returnSelf` proves the receiver leaf directly.
* The step child also covers `random` with a value block, `any` with
  binders and either arms or a block, exhaustive `match_`, tail action
  calls and the fallback value at the state type. Boolean `all` and
  `exists_` are rejected as steps. These are dependencies of the tail
  hypothesis. No statement case claims a proof for those families.

## Open lookup laws, round 8

`ValueReads`, `StepReads` and `matchRead` state the outstanding local
lookup obligations. The checker returns an effective type after coercion.
`PatternRead` asks for the recorded type with the same layout, allowing
the source types to differ. The maps and pattern children still need
their own lookup laws in the mutual proof.

* **Annotation replay.** Compare `Check.tyAt` at the original site with
  `Cx.letAnnotation` for ordinary lets and `Cx.annTy` for bound actions
  and choices. A bare `Self` in an ordinary let needs the recorded RHS
  struct owner. Otherwise establish agreement or `AnnotationScope`.
  A cache hit in `aliasTys` or `constTys` must agree with fresh resolution
  under the applicable substitution in the declaration unit. Reusing a
  name alone does not establish this.
* **Constant bound owner and range equality.** For each constant endpoint
  recover its defining unit and declaration through imports. Equality of
  range types must preserve both effective bounds, including the exclusive
  upper adjustment. This matters for annotation replay, state layouts
  and the closed-key strategy of `one_of(maps(...))`.
* **Action resolution and signature.** Relate the checker probe after the
  annotation to `calledAction` and `actionOf` in the effective instance.
  Preserve negative results for ordinary values and the return layout for
  bound names and tuples.
* **Expression and pattern lookup.** Recover effective type, resolution,
  pattern and coercion writes independently, including fallback reads.
  The set element, scrutinee, pattern bindings, tail type and branch join
  each need their own site. The `plain` premises on `returnSelf`,
  `valueBlock` and `valueIf` still need local absence of a coercion or
  the separate conversion case. Record children need field owner and
  layout agreement for explicit and inherited fields.

## Deriving statement visits

[BodyHistory](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyHistory.lean)
starts from `Check.checkModel g model true = .ok st`.
`checkedHistory` factors the resolved recording input, the run and the
final effects update. A successful check cannot have collected any
errors in either pass. The proof follows the ordinary unit and item
loops, the first pending instance queue, model lowering and the second
queue. Each visit records the state on both sides of its actual check.
A failed body whose writes were rolled back cannot supply a visit.

[BodyVisits](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyVisits.lean)
uses the position in that schedule, including for repeated keys.
`checkedAt` splits the actual signature lookup. It produces a successful
function or action block whenever the signature has a body.
`At.installed` derives the receiver and parameter scope in checker
order. `atUnique` fixes the full state at each position.
`checkedEntries` proves the graph-indexed `CommittedEntry` for the first
dispatch of each key. `entryUnique` and `noOtherReplay` use the same
recording input on both sides. The expression and statement families
can import [BodyEntry](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEntry.lean)
for the common entry and scope definitions. `initScope` proves the empty
scope. `stateScope` uses the checked state layout and target state
variable for a receiver or a single named parameter.

[BodyProvenance](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyProvenance.lean)
proves `checkedStatements` from the successful recording check alone.
For every dispatched body it derives the scope brackets, each checked
head, every suffix through the empty suffix and the tail check. The
checker depth, expected return type, result and final state stay fixed
across a suffix transition. A matching guard retains its actual pattern
result and the successful refutability check. `predicateResult` recovers
the Boolean result of a predicate from the checker itself.

[BodyBindings](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyBindings.lean)
derives the typed writes for ordinary and action lets. A negative
action probe can change the state. A positive probe records an edge
and may install a step slot. The dedicated choice case retains the
set check and element type. `patternTrace` proves the order of nested
tuple slots and source names. `patternVisible` identifies the last
write even when the name is also a slot spelling. Given a successful
binding translation, `valueReads` and `actionReads` prove the same
origin order and lookup coverage at independent fuel levels.
`writeScope` and `nameScope` transport a typed scope given the new
layout and preservation of the receiver and unshadowed targets.

The [graph controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
compare selected init, next and test entries with prior recordings,
exercise receiver and named forms of next and the test, and check the
substitution and recording point of `G<Int>::make`. The predicate with a
parameter named `(tuple)` uses its own selected root. Its argument check
rejects missing, mistyped and extra arguments, a missing source parameter
and an extra receiver. The old prefix projection returned
an earlier init even when a later predicate failed. The new projection
rejects that run with the checker diagnostic.

## Proof boundary

The inductions use `BodyLimits.roots st = .ok rs` to recover occurrence
uniqueness. `StmtReached` remains a local projection of the
[proposed shared judgment](whole-cache-coherence.md#shared-reachability-judgment).
The new derivation covers actual checker visits. Two bridges remain
open for the state-only path from the earlier checkpoint.

* **Selected declaration lookup.** `RootLookup` is the open law for
  `roots st = .ok rs`. Each requested occurrence must have an installed
  declaration and a dispatch. Every visit of its key must agree with
  the selected item, unit, callable kind, arguments and result.
  `selectedKeyUnique` rules out substituting another item or unit at
  the same key under this law. `roots_callable` relates two final tables.
  It does not establish when a key was dispatched.
  `checkedRoot` uses the law to derive the graph-indexed `Entry` and
  the initial scope. Init takes no receiver or parameters. Next and
  indexed tests take exactly `[state]`, either a receiver alone or one
  named parameter alone. Only these state arguments require a target
  layout and a binding for the state variable.
* **Recording input preservation.** `stateEntry` specializes that proof
  to the earlier state-only interface if the resolved input equals
  `recordingStart st`. Proving this equality requires preservation of
  units, model and plain substitutions through the checker. The
  graph-indexed evidence uses the resolved input directly.

Neither bridge is a hypothesis of `checkedStatements`. Extending
the source trace to target frames still requires the layout,
freshness, lookup and fuel facts of the joint induction.

## Reusing statement visits in expressions

At [`induct-expr` 73c4aed9](https://github.com/vrai-lang/vrai/blob/73c4aed930e1094c96fa07da96447323071e3513/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExpr.lean#L203),
`ValuePath.firstLet` reaches the first RHS in `let a = true; let b = a; b`.
It cannot reach the second RHS or the tail.

1. Import [BodyProvenance](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyProvenance.lean#L137).
   Use `checkedStatements hc` once. Keep the positional visit for
   induction and the first committed visit for the selected key. Their
   indices can differ. Factor `checkedRoot` to return that visit’s
   `BlockTrace` alongside `Entry … (.graph g m)` and the initial scope.
   This removes the need for prefix replay.
2. Walk `Suffixes.cons`. Extract the `exprAt` run from each value-bearing
   `Head` and pass it to `expectedRun`, preserving the state after any
   annotation or negative action probe. For `one_of`, visit the domain.
   A bound action follows the call edge. Use `writeScope` for each
   ordered let binding. At the empty suffix, distinguish `Suffixes.value`
   from `Suffixes.action` before descending into the tail.
3. Check that the second RHS sees `a` and the tail sees `b`. Keep
   `RootLookup`, recording modes, coercion agreement, layout and fuel explicit.

## Checkpoint 3 awaits shared checker lemmas for #440

The [shared Pick rule](whole-cache-coherence.md#shared-reachability-judgment)
needs a link between final declarations and committed visits in the
same recording run. `History.completed` proves that every scheduled
visit ran successfully. To derive `Picked`, we also need to prove that
every selected callable had a visit. This belongs in the shared checker
proof. It requires no change to `checkedCases` or selection.

### A selected initializer can still be pending

The focused Lean reproducer varies the
[`specialized` graph](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L144).
Give the ordinary `State::init` the body `State { x: 1 }`. Set the model's
`init` directly to the generic path `G::<Int>::make`, with a fresh path
span. Keep `State::next` and let `make` return `State { x: 1 }` with
its literal at span `452..453`. The recording check and selection succeed.

| Point in the [schedule](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyHistory.lean#L352) | Observation for `G<Int>::make` |
| --- | --- |
| After ordinary visits and the first drain | No declaration, signature or dispatch. Only `State::init` and `State::next` have run. |
| After [model lowering](../../formal/Surface/Surface/Check/Model.lean#L1127) | `roots` already selects the final key, item and unit. Both `fnDefs` and `callables` lookups equal their final values. The body is pending and `monoTy` has no entry at `(key, 0, 452, 453)`. |
| After the second drain | The only new visit dispatches the initializer. The queue is empty and the recorded type at that site is `Int`. |

The middle state is a prefix of the run. It illustrates why
[`roots_callable`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L167)
and declaration uniqueness alone cannot certify a completed visit.
The example satisfies the desired correspondence at the end of the run.

### What the shared proof needs to supply

Fix [`w : BodyHistory.History g m st`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyHistory.lean#L384)
from `hc` and use `roots st = .ok rs`. For each selected key `k`, the
shared proof needs both directions of the correspondence.

* **Coverage.** If `signature (st.callables.get? k) = some a`, obtain
  `∃ i p, At w i p ∧ p.key = k`. The projection excludes formulas.
* **Preservation.** For every `At w i p` with `p.key = k`, prove
  `st.fnDefs.get? k = some (p.item, p.start.cur)` and
  `signature (st.callables.get? k) = some p.sig`. The source kind
  agrees with `p.sig.action` and
  `p.sig.params.length = p.item.params.length + p.item.selfParam.toList.length`.
  The parameter loop uses `zip`, so its success alone cannot prove arity.

Track ordinary headers from [declaration](../../formal/Surface/Surface/Check/Model.lean#L440)
to dispatch. For [specializations](../../formal/Surface/Surface/Check/Expr.lean#L3064),
track each registration through queue insertion and removal, including
jobs added by another body or by lowering. Preserve earlier entries
through later checks and discard rolled-back probes. A successful
[run](../../formal/Surface/Surface/Check/Model.lean#L1288) finishes both drains.

A separate local step is to project
`st.fnDefs.get? r.key = some (r.fn, r.unit)` from the
[selector](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L75)
at init, next or the indexed test.
[`checkedAt` and `atUnique`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyVisits.lean#L337)
turn coverage into `dispatched` at that position. Preservation then gives
agreement for every matching visit. The zero or one argument in
`requestedSignature` and the arity equation give all three shapes of
`rootArguments`, completing the reduction to
[`RootLookup`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyProvenance.lean#L283).

For replay, the needed checker invariant is
`Cache.source w.final = Cache.source w.source` for `w.run`.
[`Cache.source`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CacheCoherence.lean#L19)
contains exactly the units, resolved model and plain substitutions.
Inverting `w.input` gives `w.source = recordingStart w.source`.
The effects update in `w.output` preserves all three fields. Thus the
invariant gives `w.source = recordingStart st` without equating the
other checker fields or assuming a second run follows the same history.

Two temporary Lean proofs checked these reductions. The first takes
the selector projection, coverage and preservation as hypotheses. The
second takes equality of the source fields across `w.run`. These checks
leave the checker invariants and the selector projection open.

## Statement transitions and controls

`StmtPath.suffix` consumes the actual head check. `Move` counts the block
wrappers and specifies the target environment. A guard, choice, matching
guard or simple value binding spends one unit. Destructuring a value
block binding and ordinary action lets spend two. `valueSuffix` and
`actionSuffix` preserve the final result and continuation. `Ready` checks
each pattern binding in the environment left by the preceding ones.
`InlineChild` and `MapsChild` quantify over continuations. Their callers
prove the suffix under extensions that preserve live caller variables.

`Scope.visible` requires a target at the checked layout for every
successful local lookup. Graph identifiers can have any spelling.
The [binding translator](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean)
records the origin of each write before installing the locals in checker
order. A tuple slot aliases the scrutinee, a nested tuple slot holds a
projection and a non-path action binding also aliases the result as
`(step)`. A tuple map key is available as `(key)`. A later source binding
of the same spelling shadows a slot. Guards and match arms use `matchPat`
and introduce no tuple slot.

`Move.name` and `Move.choice` check the scope after the head statement.
`sourceBool` rules out an integer frame for a Boolean at any name.
`namedSlotMove` and `namedSlotLayout` check the annotated `(tuple)` edge.
The gate checks the value and bound action tuple paths through their
tails, including projection zero of `(tuple)` and `(step)`, a shadowing
component, nested destructuring and a tuple map key. `tupleMissing` and
`missingSlot` rule out dropping either a component or the tuple slot.

`Move.pattern` and `Move.bound` use the actual `matchBinding` result.
`Move.matching` uses the guard's `matchPat` result. `bindingCaller` and
`patternCaller` establish that `moveCaller` preserves every context field
except locals and temporary depth.
For `let _ = true; K` with `const K: Bool = true`, the gate translates the
recorded block and reproduces the cycle error on the fabricated stack.
`wildRead` supplies the concrete read for `wildPost`. `matchMove` checks
the nonbinding guard. `noCycle` excludes adding `K` on either edge.

The original unrestricted premise allowed `let _ = true; true` to have
an integer layout without reaching its tail. `noBoolAsInt` excludes
that mismatch at every prefix. `noBoolToIntReturn` excludes a Boolean
action with `Out.top .int`. `receiverPresent` recovers the receiver and
layout under fresh extensions. `annotatedTail` checks the previously
missing edge from a single annotated name to the empty value suffix.

The translation of `one_of(choices(a,b))` used to fall through to an
ordinary let because the maps optimization matched any binary call.
The special pattern now requires the literal name `maps`, in agreement
with the checker and scan. The `binaryDraw` regression checks the whole
dispatch equation independently of the child translations.

The conditional theorems still need the mutual child proofs, including
the frame and budget facts, the limit split and the lookup laws above.
The local path starts at request blocks. Following nested bodies and
assembling the three whole-model regressions belong to the shared proof.
The statement, selection and limit inventory are unchanged.
