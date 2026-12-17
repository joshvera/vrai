# F0019 expression induction, #440 checkpoint 1

[BodyExpr](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExpr.lean)
uses the successful `Check.exprBodyAt` equation at a selected recording
state. The `experimental-whole-batch` recipe builds the module.
`bodyInduction` generalizes over both checker states, expression,
expectation and value. The recursive premise accepts any smaller checker
depth. Translation fuel is a separate index. `expectedRun` exposes the
successful body, recording and expected-value checks. It leaves agreement
of the body and recorded values to the recording proof.

The proved rules cover Boolean and context-free integer checker leaves,
translation of ordinary, narrowed and suffixed literals, receiver and
lexical reads, Boolean negation and inclusive or exclusive intervals.
The literal and read rules take the applicable local observations
explicitly. `intervalRun` recovers the state between the two endpoints.

## Temporary premise for the expression induction

The [shared family signatures](whole-cache-coherence.md#family-signatures)
are proposed in the statement. Their Lean definitions are pending.
[BodyExpr.ExprReached](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExpr.lean)
combines the expression projections of `Reached` and `At` for now.
The selection equation fixes the ordered roots. The induction retains
the raw value and post-state, the effective result and final state,
and the exact checker depth and remaining translation fuel.

* [BodyEntry](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEntry.lean)
  supplies both families with `Entry` and `CommittedEntry`. The selected
  initializer, successor or indexed predicate starts in the complete
  pre-block state replayed from the recording input. `ValuePath` tracks
  the expression, state, expectation, checker depth and remaining
  translation fuel from that entry.
* `ExprReached` requires a recording model check, a successful source
  scan and site check, and the same intrinsic value in the recording
  wrapper. The value continuation is `expectedV`. Its input must be
  compatible with the destination. Its result has the checked type after
  coercion and is the result of the enclosing `exprAt`. That type fixes
  the target layout before induction. The direct branch uses the raw
  layout only when it agrees. Coercion and lookup agreement remain open.
* `Scope` relates visible bindings and the receiver to their layouts.
  `scopeExtend` preserves that evidence under fresh extensions.
  `selfRun` recovers the receiver guard and type from the checker.
  `ExprReached.selfPresent` and two Lean examples exclude a missing
  receiver and a Boolean value passed to an Int continuation.

[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
checks two recordings with the same receiver ID and different types for
`self.x`. The rejection proof uses the committed prefix and scope entry to
exclude the Bool read from the Int entry. A second graph reads component
zero of `"(tuple)"` inside a nested block. Both families use the ordered
writes in [Pattern](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean).
The statement controls exercise shadowing in both directions.

These are local premises. The shared proof must recover the actual block
entry and subsequent sites from the same model run, extend the paths
through statement suffixes, nested expressions and calls, and account
for limits independently of the scanner. The present paths cover direct
predicate and action value tails, a leading guard or unannotated predicate
let, and range endpoints. All start with the empty function environment.
The shared call edges will need the active recursive signatures in that
environment. These local paths do not establish coverage. The local
example exports no soundness theorem. The three whole-model fixtures
remain regression targets for the general proof.

## Receiver lookup sweep

The graph form of `Wrapper { self }` records a local at the field name.
The receiver lives in `Cx.self`, while a later `let self` writes to
`Cx.locals`. The three translator lookups below now use `Cx.receiverFor`
after a lexical miss. `WholeBodyLimitsTest` pairs the shorthand with
`Wrapper { self: self }` and shadows the receiver with a Bool local.
The receiver has an Int layout, so using it for the Bool field fails
the target type check.

The shorthand fix keeps the existing choice of lexical binding or
recorded constructor wherever either already supplied the field.
**Callers that absorb translation failures can change output** even
when the whole model translated successfully before the fix.
At `5886b78e`, [`fairOf`](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L363)
replaced a failed fairness translation with an empty list. In the
regression, only `State::keep` uses `Wrapper { self }`. The initializer
and successor are unchanged. With the fix at `431e330e`, the model
retains the requested weak fairness action, which returns its receiver.

Sites in [Tr](../../formal/Pipeline/Pipeline/Surface/Tr) at this checkpoint
include direct lookups and lookups after extending the local list.

| Site | How it uses the name |
| --- | --- |
| `Expr.lean:98` | `stateRecv` recognizes a one-segment receiver path. It currently has no production caller. |
| `Expr.lean:502` | `trPath` resolves a recorded local and falls back to the receiver for `self`. |
| `Expr.lean:778` | `trFields` preserves the recorded constructor branch. A recorded local matching the field can use the receiver with the same conversions as a lexical binding. |
| `Whole/Records/AssumptionReads.lean:61` | `expressionSites` starts without a receiver and follows only receiver-free helpers. |
| `Preservation/BodyBuilder.lean:118,157` | `scalar` checks named Int and Bool locals. Its receiver-field case is separate. |
| `Preservation/Guards.lean:73` | `intTarget` chooses the current or enclosing lexical target for the scalar proof. |
| `Whole/Records/BodyEntry.lean:23,24`, `Whole/Records/BodyExpr.lean:90,336` | Scope includes the receiver fallback. The expression proof splits on lexical lookup and leaves receiver agreement open. |
| `Families/Records.lean:19,23`, `Preservation/MixedFields.lean:28`, `Preservation/RecordSource.lean:50`, `Whole/Records/ConstantFrame.lean:25` | Premises for local, constructor and constant derivations. |
| `Calls/Composition.lean:35`, `Domains/Universal.lean:31,33,47`, `Preservation/GuardedBindings.lean:16`, `Preservation/Guards.lean:31,49,96,136,354,356,389`, `Preservation/LocalScope.lean:20,33`, `Preservation/ParamReturn.lean:48,53` | Lexical binding and scope extension proofs. |
| `FragmentBranchRender.lean:24,40,44`, `FragmentDualTailTr.lean:21,33`, `FragmentFlagTr.lean:13,18`, `FragmentScopeTr.lean:20`, `FragmentSeqTr.lean:17,22,30`, `FragmentTypedRender.lean:17,33,47` | Proofs about parameters and bound variables in fragment grammars. |
| `CarTalk/Arithmetic.lean:45`, `CarTalk/Body.lean:17,18`, `LiveClock/Reads.lean:53,66`, `RangeState/Steps.lean:119`, `RangeState/Terms.lean:74`, `SumsEven/Terms.lean:67`, `Whole/Lock/Helper.lean:31`, `Whole/Lock/Terms.lean:41,73` | Model-specific hypotheses about known locals. |

The other context uses collect live variables (`Cx.lean:124`,
`Calls/Composition.lean:16`), install bindings (`Cx.lean:175`,
`Pattern.lean:241`) or require an empty lexical list
(`Preservation/ActionForest.lean:126`).

## Open lookup laws in round 8

* Effective type, resolution and coercion observations must survive later
  writes independently for each table. Literal narrowing may replace Int
  with Nat. Flattened chains may omit intermediate writes.
* A constant endpoint must retain the declaring unit and resolved key
  across imports. Alias and constant type cache hits must agree with
  uncached resolution under the active substitution.
* Range type equality must preserve the identities of both endpoints
  and the effective upper adjustment. A display spelling is insufficient.
* Helper and method calls need the resolved declaration, instantiated
  signature and active call identity. The controls below exercise the
  active-key repair.

## Active call identity

The [original controls at 3258fbb5](https://github.com/vrai-lang/vrai/actions/runs/49961180249)
showed an acyclic call from `State::init` to free `init()` entering the
recursive branch. For a Nat result this reported `NatRecursion`. For
a malformed u8 literal the scan missed `BitDigits`.

The #440 repair through `d47b900f` uses `Cx.active` to preserve the
resolved declaration across changes of recording owner and display label.
The shared [controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L616)
now cover the original four graphs, genuine recursion and a same-named
predicate helper. The expression call case remains open for the proof
that active keys identify the checked callee and instantiated signature.

## Constructor enumeration

Comparing [`ExprKind`](../../formal/Surface/Surface/Syntax.lean#L58)
with the outer alternatives of [`exprBodyAt`](../../formal/Surface/Surface/Check/Expr.lean#L725)
gives the same 37 constructors. Repeated `any` and `quant` alternatives
count once each. The table is a source audit, not a proof.

| Dispatch | Constructors |
| --- | --- |
| Literal values | `bool`, `int`, `bitVec` |
| Reads and projections | `path`, `genericPath`, `selfValue`, `field`, `component`, `index` |
| Operations and calls | `unary`, `binary`, `range`, `call`, `method` |
| Static literals rejected in ordinary bodies | `floatLit`, `charLit`, `strLit` |
| Rejected as values | `hole`, `guardedMatch`, `try_`, `within`, `any`, `random`, `closure`, `lambda` |
| Products, collections and binders | `tuple`, `set`, `setOf`, `map`, `mapOf`, `seq`, `seqOf`, `quant` |
| Record, branch and block interfaces | `struct`, `if_`, `match_`, `block` |

* Preserve the intrinsic result, ordinary or specialized write, literal
  narrowing and expected conversion separately. Reads split into lexical
  local, receiver, constant, model atom and nullary constructor. Field
  lookup splits into stored projection and derived call. Indexing splits
  into sequence and map.
* Both unary operators are `not` and `neg`. The 21 binary operators are
  `implies`, `or`, `and`, `eq`, `ne`, `lt`, `le`, `gt`, `ge`, `in_`,
  `union`, `intersect`, `xor`, `shl`, `shr`, `add`, `sub`, `concat`, `mul`,
  `div`, `rem`. Follow [`binaryAt`](../../formal/Surface/Surface/Check/Expr.lean#L1615)
  through flattened chains, typed chains, membership and paired inference.
  Intermediate spans in a chain need not have a recorded type.
* [`callExprAt`](../../formal/Surface/Surface/Check/Expr.lean#L1330)
  splits named and specialized helpers and constructors, inferred `Some`,
  `maps`, `enabled` and `steps_to`. The last two need step induction.
  [`methodExprAt`](../../formal/Surface/Surface/Check/Expr.lean#L1501)
  covers declared methods, pure implementations, fixed-width casts and
  modifiers, `to_int`, `to_nat`, `len`, `is_empty`, `subsets`, `flatten`,
  `min`, `max`, `keys`, `contains_key`, `remove`, `update`, `push`, `head`,
  `tail`, `slice` and `elements`. The [signature tables](whole-body-rules.md#finite-intrinsic-signatures)
  give the overloads, static exclusions and named limits.
