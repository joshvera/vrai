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
