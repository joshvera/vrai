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

The final local example applies the induction to the typed translation
goal. Its `Live` parameter stands for the still-to-be-derived relationship
between a reached check, the final state, scope and budget. Selection alone
does not establish it. Each open case has an explicit `sorry`. No result
about arbitrary `Live` is exported. The three whole-model fixtures remain
regression targets for the later general proof.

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
  signature and active call identity. The following controls expose a
  counterexample for that last law.

## Active call identity

At `7511e936`, a call from the selected action `State::init` to a free
function `init` can enter the recursive branch before the helper has
been visited. This blocks the [call case](whole-body-rules.md#calls-and-methods)
and the [closed limits](whole-bodies.md#closed-limits) argument.

### Reproducer

The `experimental-whole-batch` recipe in `formal/Pipeline` runs
[`helperAtInit`](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L616).
It constructs a graph with one field `x`, an initializer returning
`State { x: helper() }`, an identity successor and no tests. The free
helper takes no arguments and returns a literal. Rename only the helper
and its reference, keeping the spans fixed. Each control requires
`Check.checkModel g "demo" true`, successful `BodyLimits.roots`, the
recorded resolution and exactly one edge from the initializer to a
callee with no outgoing edges. It exercises `stepActOf` at the layout
from `stateOf`, the equation required by `Records.First`.

| Free function | Body | Scan | Initial translation |
| --- | --- | --- | --- |
| `seed() → Nat` | `1` | OK | OK |
| `init() → Nat` | `1` | `NatRecursion` at the call | refuses recursive function over Nat |
| `seed() → u8` | `.bitVec "u8"` | `BitDigits` in the helper | refuses the literal |
| `init() → u8` | `.bitVec "u8"` | OK | refuses the literal |

[Hosted controls at 3258fbb5](https://github.com/vrai-lang/vrai/actions/runs/49961180249)
observed all four rows. The Nat case has no recursive source edge to witness `NatRecursion`.
The second pair uses a graph literal accepted by the checker's suffix
test. The missing digits witness the existing `BitDigits` limit even
when the scan misses it. The two failures thus affect opposite directions
of the proposed scan equivalence.

### Identity decision for review

[`callableKey`](../../formal/Surface/Surface/Check/Model.lean#L433)
distinguishes `State::init` and `init`. Both
[`scanRoot`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L457)
and [`stepIn`](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L304)
start with `["init"]`. [`invoke`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L135)
tests the resolved key against that stack and cuts the edge. In contrast,
[`inlineFn`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1147)
retries a perceived recursive call under `letRec` unless a Nat signature
stops it. This explains why the digit error is still reached in translation.

For #440 review, use resolved declaration keys for active calls in both
the scan and translation. Check predicate entry and nested action calls
too. [`inlineA`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1456)
deliberately keeps a bare name for elaboration compatibility, so review
that behavior before changing either side. After repair, both Nat cases
should translate, both digit cases should report the helper site and a
genuinely recursive Nat function should still hit `NatRecursion`. The
reproducer pins the discrepancy until that decision. No new limit or
selection exclusion is assumed here.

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
