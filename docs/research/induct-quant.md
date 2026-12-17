# Quantifiers and sets, #440

## Checkpoint 2 interface change request for #440

At `2e7661e1` (whole-bodies `43fd9ebc`), an empty `any` can pass the
action scan with one unit left. Translation needs two. This blocks the
`any` case of [`BodyStmt.LeafChildren`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAction.lean#L71)
without involving a pattern, constructor, cache or lookup.

### Counterexample

Take `e = Expr.mk (.any [] (.arms [])) sp`. The
[step checker](../../formal/Surface/Surface/Check/Expr.lean#L2908) enters
scope, checks the empty binder list and visits zero arms. The graph
judgment includes this case even though `any` is rejected as a value.

* [`walk`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L507)
  checks that the action fuel is positive, then calls `action` with zero.
  In the [`any` branch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L364)
  both loops are empty. Natural subtraction gives `left = 0`, and no
  child checks that allowance. Thus `Scanned 1000 c 1 (.action e)` holds
  for every scanner context `c`.
* [`StepTerms`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAction.lean#L39)
  now requires `∃ a, trAny 0 Φ Γ cx F alg out [] (.arms []) = .ok a`.
  [`trA 1`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1233)
  makes exactly that call. [`noAnyFuel`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean#L73)
  gives `fuelErr` before arm dispatch. At two units, [`anyEmpty`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean#L59)
  instead gives `.ok (alg.any [])`.

The following fixture uses the [`WholeBodyLimits` graph helper](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L28)
and distinct expression spans. It places the boundary in `State::next`
of `demo` with the production budget.

```lean
private def emptyAny (count : Nat) : Graph :=
  let guards := (List.range count).map fun i =>
    let n := 600 + 16*i
    Stmt.require (.mk (.bool true) ⟨n+8,n+12⟩) ⟨n,n+13⟩
  let tail := Expr.mk (.any [] (.arms [])) ⟨17120,17124⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
    (nextBody := some (.mk guards tail ⟨500,17126⟩))
```

[`stepIn`](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L309)
starts `trBlockA` at 1000. Each guard spends one on the suffix.
With 998 guards the last guard enters `trAt 2` and checks `true` at
one unit. The empty statement suffix enters `trBlockA 2`, hence
`trA 1`. This also satisfies the existing strict bound `998 < 999`.
The table follows by reduction of the fuel rules. The graph fixture
has not been executed.

| Guards | Action fuel | Current scan | Translation | Requested scan |
| ---: | ---: | --- | --- | --- |
| 997 | 2 | success | empty choice | success |
| 998 | 1 | success | `exhausted` | `BodyFuel` at ⟨17120,17124⟩ |

### Proposed change and impact

In `BodyLimits.action`, after scanning the binders, check
`budget c e.sp (n - bs.length) "any"` for `.arms []`. This is the
allowance for the final `trAny` call. Checking `left` there would reject
the 997-guard control because it already subtracts that last unit.
Keep the existing scans for nonempty arms and blocks so they retain
their child diagnostics.

Use the existing `BodyFuel` tag. No change to selection, `Reached`,
the checker, the translator or the joint visit rules is needed. The
reviewed fix should check both fixtures through `Check.checkModel` with
recording, `roots`, `scan` and `stepActOf` in `experimental-whole-batch`.
This would let the induction justify the positive allowance required by
the empty-arm base case instead of assuming it at a reached action.

## Checkpoint 1

[BodyQuant](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean)
works inside the [F0019 checked-body proof](whole-bodies.md). The
`experimental-whole-batch` recipe in `formal/Pipeline` builds the completed
proofs. [WholeBodyQuantTest](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
audits their dependencies against `propext`, `Classical.choice` and `Quot.sound`.
The [open cases](../../formal/Pipeline/scripts/WholeBodyQuantOpen.lean)
are a standalone script outside the gate and the library import graph.
The starting points are successful runs of the checker and
`BodyLimits.roots st = .ok rs`. Selection supplies occurrence and declaration
uniqueness. It does not identify the observations made by an arbitrary
intermediate checker state.

## Enumeration from the checker

The 37 distinct outer alternatives of
[exprBodyAt](../../formal/Surface/Surface/Check/Expr.lean#L725) include
`set`, `map`, `setOf`, `mapOf`, `range`, `quant`, `any` and `random`.
Membership, method calls and choices also enter through `binary`, `method`,
`call` and the action statement checker. The relevant nested
[constructors](../../formal/Surface/Surface/Syntax.lean#L38) are
`Quant.{all,exists_,choose,sum}`, `Binder.mk`,
`Domain.{in_,type}`, `AnyBody.{arms,block}`, `BinaryOp.in_`,
`TypeExprKind.range` and `Stmt.let_`. There is no separate `contains`
or `one_of` constructor.

The last column counts individual open branches in the local Lean examples.
The rows separate the recursive helpers from their callers.

| Checker entry | Cases and obligations | Open |
| --- | --- | ---: |
| [bindersAt](../../formal/Surface/Surface/Check/Expr.lean#L2303), Boolean quantification | Empty list passes the block through. For `in_` and `type`, recover the pattern type, extend the quantifier scope and instantiate the suffix at the new environment. | 2 |
| [stepAt](../../formal/Surface/Surface/Check/Expr.lean#L2908), `any` | Empty binders lead to a block or ordered arms, including zero arms. Cons splits expression domains into ordinary draws and `maps` draws. Type binders use finite domains. | 3 |
| [setOf](../../formal/Surface/Surface/Check/Expr.lean#L843), `trUnion` | Zero binders give `EmptySetOf`. Split each domain constructor at the last binder. There the optional Boolean filter and value share scope. Earlier binders use closed expansion, guarded expansion or symbolic union. | 4 |
| [set and map literals](../../formal/Surface/Surface/Check/Expr.lean#L809) | Empty braces admit set and map layouts, subject to `EmptyLiteralType`. Empty pairs require a map. Nonempty sets infer a common element. Maps join keys and values independently in entry order. | 4 |
| [callExprAt](../../formal/Surface/Surface/Check/Expr.lean#L1403), `maps` | Two positional sets produce a set of maps. Check intrinsic dispatch before using the result as a domain. | 1 |
| [exprBodyAt](../../formal/Surface/Surface/Check/Expr.lean#L928), `quant` | `all` and `exists_` check a Boolean block. `choose` returns the binder type. `sum` returns Nat on Nat and Int on Int or an interval. The last two require one name (`QuantifierBinder`). A checked sequence sum hits `SequenceSum`. Set sums have closed and symbolic paths. | 4 |
| `setOf` wrapper | Recover the checked set layout and any conversion at the expression span. | 1 |
| [mapOfAt](../../formal/Surface/Surface/Check/Expr.lean#L2418) | One matching name uses `domainWantAt`. An ordered tuple of at least two matching names checks the key and value in separate scopes. A failed `keyMatches` gives the `MapKey` condition. | 2 |
| [binaryAt](../../formal/Surface/Surface/Check/Expr.lean#L1683), `in_` | Literal set with a fixed-width or Int probe, left-driven inference, right-driven direct range, right-driven ordinary set. Keep Nat probe erasure separate from the domain type. | 4 |
| [methodExprAt](../../formal/Surface/Surface/Check/Expr.lean#L1543) | `contains` needs a declared or pure method or the checker rejects it. Only `contains_key` has the intrinsic map rule. Preserve declaration precedence in both cases. | 2 |
| [range value](../../formal/Surface/Surface/Check/Expr.lean#L894) and [range type](../../formal/Surface/Surface/Check/Expr.lean#L307) | Value endpoints share the same Int budget. Type endpoints use the stored unit and effective upper adjustment. The lower adjustment must be false. | 2 |
| [random](../../formal/Surface/Surface/Check/Expr.lean#L2903) | Draw from a set, check the value block at the state type, then resume the continuation. | 1 |
| [stepStmtAt](../../formal/Surface/Surface/Check/Expr.lean#L2793), `one_of` | One positional set and one name. Split ordinary draws from `one_of(maps(d,r))`. Check `ChoiceName`, `AnnotationScope` and `NatChoice` before resuming the suffix. | 2 |
| **Total** | **15 local examples** | **32** |

The checker rejects `any`, `random` and `one_of` in value position and
rejects `all` and `exists_` as steps. The shared binder loop accepts a
single name or a tuple, records the pattern and forbids a later expression
domain from reading an earlier tuple part. The projection proof must
exclude `RefutableBinding`. Only the sequence comprehension and sum
paths pass the sequence flag. Sequence construction belongs to the
[sequence rule](whole-body-rules.md#expression-rules).

## Structural results

`bindersRun` equates the generalized loop at empty accumulators with
`Check.bindersAt`. `bindersCons` recovers the intermediate checker state,
types and tuple parts. `bindersInduction` uses both domain constructors
and keeps checker depth fixed. `scopeBinders` exposes the state entering
the continuation and the scope restoration. `booleanRun`, `armsRun` and
`anyBlockRun` identify the corresponding scoped checks.

`anyArms` uses the actual branch checks in order. Its child hypothesis
works for any action algebra, including the predicate interpretation.
`quantNil`, `anyBlock`, `anyEmpty`, `boolDomain`, `emptySetElements` and
`emptyMapEntries` cover the translation bases. `noUnion` gives the
translator equation on zero binders. `rangeValue` composes two already
translated endpoints when the outer site has no conversion. The checked
occurrence still needs its own conversion proof.

## Budgets and open laws

For an allowance of `n+1` at the named
[translator](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L882),
the following are the child arguments. Each child must pass its own
positive-fuel check. Sibling budgets are independent.

| Parent | Child allowance |
| --- | --- |
| `trQuant` or ordinary `trAny`, cons | `n` for the domain, pattern and suffix. A value domain enters `tr` one step below `binderDom`. A type domain enters `typeDom` there. |
| `trQuant` or `trAny`, nil | `n` for `trBlockAt`, `trBlockA` or every `trA` arm. An empty arm list needs no child. |
| `trUnion` | `n` for the domain, binding and inner union or final filter and value. An enumeration probe can fall back to the symbolic union. |
| [`trAt`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L448) on a set of bitvectors | A nonempty literal enters `trListAt` at `n`. Element `i` (zero-based) gets `n-1-i` and the empty suffix needs `n > items.length`. An empty literal enters `tr` at `n` to recover its type. |
| `tr` on an uncoerced range, choice or sum | `n` for both endpoint checks, or for the domain and body independently. A type range descends through `typeDom`, `tyDom`, `trBound`, then `trAt` with the stored unit and recording owner, locals and receiver cleared. |
| `trOneOfMaps` | `n` for keys, values and the first `trPicks`. With `j` closed keys, the final empty pick needs `n > j`. For positive `j` the tightest value-set check receives `n-j`. The continuation retains the enclosing caller's allowance. |

[JointTrace](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointTrace.lean)
at `040c2a70` uses `Visits.noUnsafe` and `TraceCovered.confirmed`.
`domainInconclusive` rules out a successful visit at a queued domain,
including at zero fuel. A retry, repeated value read or shared bound
cannot supply a single-visit certificate. Inconclusive is not a body limit.
The source proof still has to account for each applicable route, including
`BodyFuel`, `UnenumerableType`, `ProductSize` and `OpenEnumeration`.

The [cache comparison](whole-cache-coherence.md) merged at `60ab6b09`
checks selected semantic indexes against fresh resolution. The following
applications to intermediate checker states and translations stay open
pending review.

* Effective expression, pattern, coercion and resolution observations
  survive subsequent writes with independent ordinary and instance fallback.
  Absent intrinsic writes must stay absent. Conflicts use `SiteConflict`.
* A stored constant bound has the resolved declaration owner, including
  imported aliases. Range type equality preserves both effective endpoints
  and the exclusive adjustment.
* Alias and constant cache hits under substitution agree with fresh
  resolution in declaration scope, independently of caller bindings.
  This includes binder types and choice annotations.
* Closed values and cardinalities agree with the applicable enumeration
  strategy, including symbolic fallback and fresh environments.

## Round 9 reachability

[BodyReached](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean)
provides the frozen source judgment. `selectedTrace` applies
`checkedReached` to the successful recording check. For a requested
signature, it obtains a dispatch position and extracts the first committed
visit of that key from the same history. The two positions can differ.
It exposes the item, unit, signature, committed entry and bracketed
`BlockTrace`. The proof uses [BodyDispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDispatch.lean)
to derive `RootLookup` from selection and `Tables`.
The [checker lemmas](checker-lemmas.md) supply callable coverage and
declaration preservation for the selected run.

At the [statement boundary](induct-stmt.md#deriving-statement-visits)
the local cases consume `ValueReached` or `ActionReached` and the shared
frame, scope and continuation. They use the following projections.

* `Operand` distinguishes predicate tails, value lets, guards, matching
  guards, ordinary step lets, choice domains and action value tails.
  It keeps the annotation and negative action probe where applicable.
  The [statement index](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCases.lean) already excludes the outer block wrapper.
  The allowance for a direct expression in a guard is two below the
  block allowance. An ordinary action let passes through `trLet` and
  `trLetValue`, spending three before the unannotated expression.
* `guardOperand` recovers the expression check and the checked suffix
  at its post-state. `anyVisit` derives scope entry, the binder run,
  the block or arm checks and scope exit from a reached action tail.
  `choiceSuffix` applies `Move.choice` and `actionSuffix` under the
  post-frame and live-variable preservation required for the draw.
* `LocalValue` keeps the raw and effective values, recording boundary,
  expectation and layout of the same operand. `LocalBlock` relates a
  checked child block to its consumer. `LocalBinders` retains the
  prefix run, type and tuple history, scope and remaining allowance.
  Its `bound` environment starts at the outer scope. Each suffix uses
  the updated environment after the binder and its ordered pattern lets.
  `extendBinder` proves that applying these writes on both sides preserves
  extension. `LocalBinders.frame` transports the updated scope to the
  suffix. The range-type case starts in a reached `any` binder.

`anyShadowsInt` checks the ordinary `bindPat` rule when a Boolean `any`
binder shadows an integer local. The new target reads as Bool. Requiring
the suffix to extend the original integer binding gives a contradiction.
Tuple components whose names collide with constructors remain open for
the round 16 shared constructor lookup.

The regression theorems `noMissingSelf`, `noBoolBlockAtInt`,
`noBoolResultAtInt` and `noBoolActionAtInt` exclude a missing receiver,
a Boolean block with an integer expectation or layout, and a Boolean
action with an integer return handler. The last one uses the statement
family's `noBoolToIntReturn` directly.

The local examples stop at direct statement operands and binder
subproblems. The mutual induction still needs descent into nested uses,
scope and fuel transport, general continuations, lookup agreement and
the named limit split. Reproducing the three admitted models through
`checkedSound` remains open. No example exports a soundness theorem.
