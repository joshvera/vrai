# Checker rules for [checkedCases](whole-bodies.md#statement-for-review)

This is the case split for #440, including the specialized action recording
repair in `4258bee5` and [ordered bindings and tests](whole-bodies.md#ordered-bindings-and-tests-icr-7-509)
from ICR #7. It covers the ordinary
[recording checker](../../formal/Surface/Surface/Check/Model.lean#L1420)
on graphs, including inputs the parser would never build. The unit of
coverage is a successful typing branch of a reached body, including helper
calls, constants and range bounds. The [limits](whole-bodies.md#closed-limits)
are source predicates. The cases below describe proposed proof obligations.

* **Layout**, **value**, **pattern** and **step** construct the corresponding
  induction result after applying the child hypotheses. **Call** uses the
  declaration and instantiates the value or step hypothesis for its body.
  **Check** recovers a premise for these cases without emitting a term.
* **Reject** means derive a contradiction from a successful ordinary check
  at this position. Preserve that checker error on rejected inputs. **Static**
  means the branch requires `staticOnly` or a type available only there.
* A **limit** applies after successful checking. For example, a checked
  guarded value match can translate and still fall outside the proof.
  [The ICR #7 controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L502-L620)
  distinguish these outcomes from checker errors and covered bindings.
* Before following any recorded edge, root selection establishes
  [`SpanInjective`](whole-bodies.md#occurrence-identity) for the checker's
  units and [`Declaration.Distinct`](whole-bodies.md#checker-write-coverage)
  for named indexes. Two occurrences sharing a key fail selection with `SiteConflict`,
  including when one writes nothing. An incomplete walk fails with
  `OccurrenceDepth`. Both failures exclude the `selected` premise.
* At each reached node check effective recording keys (`SiteConflict`), layout
  and depth, then apply its rule, including the source fuel cost (`BodyFuel`).
  Propagate child limits with their site. Unknown values needed for an enumeration or
  strategy incur `OpenEnumeration`. A known failure can select symbolic maps.
  Check each resolution, type, pattern and coercion at its own key, falling
  back to the ordinary table independently. A conflict in a request path
  fails root selection before the body theorem applies. An implicit
  intrinsic or field inheriting a declaration incurs `SiteConflict`.

## Entry and type rules

[run](../../formal/Surface/Surface/Check/Model.lean#L1327) sequences
`declareTypes`, `declareConsts`, `checkGivens`, `defineTypes`,
`declareCallables`, `declareDerived` and `declareSpecs`. Recover checked
symbols and type layouts. Invert `defineConsts` for the assigned value,
`defineCallables` and `defineCallable` for the receiver and ordered parameters.
`defineMono` and `drainPending` give the same split under substitution.
An action checks a step block. A function checks its body against the
declared result through [`fnBlock`](../../formal/Surface/Surface/Check/Model.lean#L527-L553).
For a nominal result, `resultBlock` selects its scoped loop when
`hasTryLet` finds a top-level propagating let. All other functions use
the ordinary `block` trace.

In the scoped loop, `resultParts` requires a built-in Result return type.
Follow `resultStmt` in order at `checkDepth`. For an unannotated
`let x = e?` with a single identifier, check `e` without an expectation.
Require a Result operand with the same error type as the return type.
Bind its success type to `x` and continue from that state. The checker
records the operand and leaves the wrapper without a type write. The scanner reports `ResultTry` at the wrapper
for either `Ok` or `Err`. A different error type fails checking. Ordinary
lets in this loop use their optional annotation and `letPatternAt` at
`checkDepth`. Reject guards and check the tail against the declared result.
[`ResultSuffixes`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyResultTrace.lean#L14-L41)
carries this continuation.

Use both successful error checks, including the drain after `lowerModel`,
and show `markRecursion` preserves the needed facts.

`lowerModel` supplies the selected behavior and ordered state predicates via
the request frame. Require `BooleanAt` for each selected invariant and
constraint, since `lowerModel.predicates` checks only the argument types.
An incorrect result is a frame refusal. `stateFormulaAt`, `historyPredicateAt`, `fairnessInAt`,
`temporalAt` and `fairAt` check other request classes. The frame must discharge
their exclusion, along with refinements, handlers and stateless requests,
before applying this inventory. A declaration elsewhere in the graph need
not be a reached root.

The tables name all 47 depth-indexed judgments in
[Check/Expr.lean](../../formal/Surface/Surface/Check/Expr.lean).
The public wrappers instantiate `checkDepth`. Helpers in the same rows
specify the successful branches of those judgments.

| Checker rule | Case or limit |
| --- | --- |
| `tyAt` on `.tuple`, `.range` | Layout of the ordered product or integer interval. Follow both bounds and preserve inclusivity. |
| `tyAt` on `.path`, `.anyTrait`, `.fnType` | Layout after substitution, `Self`, a local selected implementation, a qualified name or generic instantiation. Built-ins are Bool, Int, Nat, the eight fixed widths below, Set, Seq, Option, Map and Result with arities 0, 1 or 2 as appropriate. Reject a function type, unselected trait or Temporal/Fairness as a value type. |
| `resultTy`, `resultParts` | For the unshadowed built-in `Result<T,E>`, intern the nominal variant under `("$Result", [T,E])` with payloads `Ok(T)` and `Err(E)`. Recover both types from the recorded origin. Constructor names alone do not identify a Result. |
| `namedTypeAt`, `bareAliasStepAt`, `typeNamedAt` | Check local and imported names, cached definitions, alias chains and expansion. Layout of atoms, structs and variants by declaration. Apply `RecursiveLayout`, `OpaqueLayout`, `LayoutDepth`, `TypeCheckDepth`. Static types use the static rows below. |
| `boundConstAt`, `constTyAt` | Use [`recordBound_preserves` and `recordBound_lower`](whole-bodies.md#range-bound-identity) for the effective endpoint. Check the cached or freshly checked declaration type. Follow assigned values by value induction. Reject a type dependency cycle. A value cycle is `ConstantCycle`. |
| `instGenericAt`, `instTysAt` | Layout by checked actual types. Reuse a cached instance or follow the newly allocated struct or variant definition. |
| `matchPatAt`, `declareMonoAt`, `stampImplAt`, `ensureMonoAt` | Check implementation type matching, substitution and method registration. Invert the matching pending body using its own key. A nonmatch supplies no call rule. |
| `defKey?At`, `pureMethodAt`, `selfCallAt`, `methodKey` | Check owner, Option or pure implementation lookup and receiver compatibility. Call the selected declaration. On a miss continue through the checker dispatch below. |

## Expression rules

The table covers all 37 [ExprKind](../../formal/Surface/Surface/Syntax.lean#L58)
constructors. An expression used directly as an action tail also needs the
step dispatch below.

| Rule or form | Case or limit |
| --- | --- |
| `exprAt`, `exprInnerAt`, `expectedV` | Check the intrinsic type, ordinary or instance write and expected conversion. Split no expectation, compatible unchanged result, nonnegative literal retyped to Nat and recorded conversion. Recorded scalar Nat uses `toNat`. For every other recorded destination, `natMeet` compares types through unequal option payloads, set elements, map values and tuple slots, with `NatDepth` at zero. Without a recording, `trDest` makes this comparison only for nested Nat. Reject incompatible expectations and negative Nat literals. |
| `exprBodyAt` on `.bool`, `.int`, `.bitVec` | Value at Bool, Int or checked width, including contextual narrowing. `BitWidth` outside the finite table. `BitDigits` for invalid digits, separators, suffix or value at the recorded width. Unsuffixed operands must fit Int before applying the sign and fit the destination afterwards. |
| `.floatLit`, `.charLit`, `.strLit` | Static. Reject in ordinary bodies. |
| `.path`, `pathExprAt`, `resolveCtorAt`, `usedCtor`, `usedCtorPath` | Value of local, scoped constant, model-constant atom, or nullary constructor resolved by expectation, unique name or qualified owner. Resolve at the path span and read the type at the expression span. A local named `self` can denote the receiver after lexical lookup. Reject a bare function, ambiguous name or missing payload. |
| `.genericPath`, `.selfValue` | Value of specialized nullary variant or checked receiver. Reject other standalone generic paths and absent self. Generic callees have their own call rule. |
| `.tuple`, `.component`, `tupleTys?` | Value product in source order with or without component expectations, or projection at a checked index. |
| `.set`, `.seq`, `sameTypeAt` | Value by common element type with context or sibling inference. Empty literals require context and the `EmptyLiteralType` split. Empty braces at map layout construct the empty map. |
| `.map`, `.index` | Value by separate key and value inference or expected map. Empty pairs require both types. Index Map(K,V) with K to get V, Seq(T) with Int to get T. |
| `.setOf`, `.seqOf` | Value after ordered binders, optional Bool filter and projection. `EmptySetOf` only for the set case. For sequences use literal traversal or required closed enumeration, subject to `SequenceBinder`, `SequenceDomain` and `OpenEnumeration`. Empty sequence binder list emits the filtered singleton or empty sequence. |
| `.mapOf`, `mapOfAt` | Value with single binder as key, or comprehension over the tuple of binder names in order. Apply `MapKey` before invoking the set comprehension rule. |
| `.struct`, `structExprAt` | `OptionStruct` for recorded Option, including `None {}`. Value by declared row for Self, named, inferred or specialized struct with optional base, or named variant payload. Explicit slots use destination conversion. After supplied inputs pass, a literal without a base incurs `LiteralFields` for the first omitted declaration. Explicit and shorthand names both count. Shorthand splits local, constructor, `ConstantShorthand`, `AtomShorthand` and `NestedNatShorthand`. |
| `.field`, `derivedField` | Value by stored projection or call of the checked derived function with the base as receiver and no explicit arguments. An ordinary getter with extra parameters incurs `CallArity` at the field name. |
| `.call`, `callExprAt`, `callArgsAt`, `positional` | Call a named or specialized function, inject the resolved constructor with ordered payload, or use the call table. Reject computed callees, named arguments, wrong arity, formulas and actions as values. Check `CallArity` before pairing ordinary pure arguments. |
| `.method`, `methodExprAt` | Call the resolved receiver declaration, use the method table or call the selected pure implementation. Check `ReceiverForm` and `ForeignMethod`, then `CallArity` for ordinary pure calls or `RecursiveSignature` and `NatRecursion` on recursive pure calls. A method name alone never selects an intrinsic. |
| `.unary`, `.binary`, `.range` | Value by the finite operator table below, or two Int endpoints producing Set(Int) with inclusive or exclusive upper endpoint. |
| `.if_`, `ifExprAt` | Value by Bool guards and branch blocks with final else. Recover nested spans and common result under expected type or inferred sibling join. Reject missing else. |
| `.match_`, `needsContextAt` | Value by checked scrutinee and exhaustive scoped arms. Restore source order after context-driven inference. Check `PatternReplay` on all arms, including alternatives and nested or shorthand fields, before flat or sequential matching. |
| `.block`, `blockAt` | Value by scoped let list then checked tail. Preserve the checker's loss of literal status after a statement. |
| `.quant` | Value by the four quantifier rows below. |
| `.any`, `.random` | Reject in value position. Use step rules at an action tail. |
| `.guardedMatch`, `checkMatch` | Reject in an action context. In a value context, check each optional Bool guard and its arm body with the same pattern locals. Only unguarded arms witness exhaustiveness. Apply `GuardedMatch` at the match expression. |
| `.try_` | Apply `ResultTry` at the `e?` wrapper in the `resultStmt` case above. Reject a standalone `.try_` or any other use through `exprBodyAt`. |
| `.hole`, `.within`, `.closure`, `.lambda` | Reject in ordinary bodies, including both lambda styles. |

## Patterns, domains and steps

| Rule or form | Case or limit |
| --- | --- |
| `patternAt` on `.wild`, `.path`, `.int`, `.bool`, `.bitVec` | Guards and arms use `matchPat .testing` recursively. Wildcards introduce no local. Resolve a constructor at the checked type and unit before treating a path as a binder. Test literals directly. Unsuffixed integers checked at a fixed width have an equality case. Explicit fixed-width patterns incur `BitPattern`. |
| `.named`, `structPattern` | For a struct, check the fields and bind shorthand names in the arm scope. Apply `StructPattern` at the pattern. For a named variant payload, resolve the constructor and check field projections, shorthand names and omitted rest fields. |
| `.positional`, `.tuple`, `.or` | Pattern by payload or tuple projections. Expand arm alternatives in order, checking equal bindings. `NestedAlternative` outside expansion, including in a guard. |
| `heads`, `uncoveredAt`, `missing`, `exhaustive` | Check Bool, tuple, variant/Option or open head space. Split wildcard rows and constructor specializations, including alternative flattening. Require coverage for matches and a missing case for a pattern guard. |
| `letPatternAt` | Bind a single name even when it spells a constructor. Ordinary destructuring uses `matchBinding false`. Write `_` for a wildcard and `(tuple)` before the children of each tuple, including an empty tuple. A nested `Wrap` shadows the previous local and the next arm still tests the constructor. Recheck annotations under the effective unit with the bare struct `Self` recovery for values, or apply `AnnotationScope`. Ordinary recording has `structLets = false` and rejects struct lets. Experimental struct bindings recurse in field order and incur `StructPattern`. Reject other pure lets. |
| `domainWantAt`, `valueDomainAt` | `.in_` checks a set, allowing sequences only for sums and sequence comprehensions. `.type` requires a finite type, rejecting full fixed-width domains. Enumerate Bool, intervals and atoms directly, products and variants (including Option) by rows, sets by powerset and maps by subsets of keys. Apply `UnenumerableType`, `ProductSize` or `OpenEnumeration` only where required. |
| `bindersAt`, `namesAt` | Check left-to-right extension by a name or tuple, recorded pattern types and restrictions on dependent tuple parts. Destructured domain bindings use `matchBinding false`. The names-only wrapper checks the parts list. |
| `.all`, `.exists_` | Value from Boolean block under set or type binders. The empty list returns the block. |
| `.choose`, `.sum` | Choice returns the bound type under a Bool predicate. Sum returns Nat on Nat, Int on Int or range. Apply `QuantifierBinder`, then `SequenceSum` on a sequence domain. Set sums may use symbolic recursion. |
| `actionCallAt` | Call by checked receiver, plain path or specialized member. A specialized action records the instantiated function key at the base path span after argument checking. Preserve argument order, callee scope and result. Apply `ReceiverForm`, `ActionCycle` and `NatActionResult`. A miss falls through to value checking. |
| `stepBlockAt`, `stepStmtAt` on `.let_` | Step by ordered scoped extension. Split choice, bound action with a name or pattern, and ordinary value binding. For any non-path action result use `matchBinding true`, writing `(step)` before the pattern. Ordinary value destructuring uses `matchBinding false`. Carry all writes into the suffix. Check `ChoiceName`, `NatChoice` and `AnnotationScope` where applicable. |
| `.require`, `.requireLet` | Step by Bool guard or refutable pattern with bindings visible to the suffix. Reject both in value blocks. |
| `stepBranchAt`, `stepAt` | Step block directly, else dispatch to random, any, if with mandatory else, exhaustive match, action call or value at the state type. Reject `.all` and `.exists_` as steps. |
| `.random`, `.any` | Step by a set draw with a value block, or ordered binders followed by `.arms` (list of step branches) or `.block` (step block). Include empty lists and the maps choice optimization. |

## Finite intrinsic signatures

The tables enumerate schemas. Type variables range over checked types
admitting the layout rule. `I` ranges over Int, Nat and intervals. `B` is
one of `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`. Repeated B
means identical signedness and width. `P` is `probeTy`, taking Nat to Int,
Set(Nat) to Set(Int), and leaving every other type alone. Results below
precede any enclosing expected conversion. Every unmarked row is a value
case.

### Operators

[Binary checking](../../formal/Surface/Surface/Check/Expr.lean#L1617)
uses `binaryAt` for Boolean chains, implication, membership and dispatch,
`chain` for flattening and `typedChainAt` for repeated subtraction, union,
intersection and concatenation. `defaultBinaryAt` propagates collection
expectations or uses `pairAt`, `pairRhsAt` and `pairCheckedV`. These cover
either context direction, a left literal inferred from a fixed-width right
operand, and erasure to a common type. `binaryValuesAt` classifies the
result using `arithmeticTy` and `bvBinary`. Carry the accumulator type
through each chain, including repeated addition, multiplication, division
and remainder. Use the sibling join for mixed union and concatenation.

| Operator | Operands | Result or limit |
| --- | --- | --- |
| `.not` | Bool | Bool |
| `.not` | B | `BitNot`. The checker returns B while the translation rule requires Bool. |
| `.neg` | I or B | Int or the same B. Check a negated contextual integer as one literal before checking the operand. |
| `.and`, `.or`, `.implies` | Bool, Bool | Bool |
| `.eq`, `.ne` | any checked pair of common layout | Bool |
| `.lt`, `.le`, `.gt`, `.ge` | I, I or B, B | Bool |
| `.add`, `.mul`, `.div`, `.rem` | I, I | Nat exactly when both values are natural and at least one has type Nat, else Int |
| `.sub` | I, I | Int |
| `.add`, `.sub`, `.mul`, `.div`, `.rem`, `.intersect`, `.union`, `.xor`, `.shl`, `.shr` | B, B | B |
| `.in_` | P(T), Set(T) | Bool. Also cover left-driven inference and literal sets at Int or B. |
| `.le` | Set(T), Set(T) after pairing | Bool by subset with fresh `subsetS` and `subsetX` temporaries |
| `.sub`, `.intersect`, `.union` | paired sets, including the probe for difference and intersection | set at left type or joined union type |
| `.concat` | paired sequences | sequence at joined type |

### Calls and methods

[Calls](../../formal/Surface/Surface/Check/Expr.lean#L1374) and
[methods](../../formal/Surface/Surface/Check/Expr.lean#L1544) use the
checker resolution branch, including its precedence over other meanings
of the same text. A declared function, action or constructor has the
ordered parameters of its declaration. A nullary constructor can also be a
path. The [active stack](whole-cache-coherence.md) contains the resolved
keys of enclosing declarations. A recursive call uses the same key as an
active declaration. A shared method name alone cannot trigger
`NatRecursion`.

For ordinary pure calls compare the actual count with the length of the
recorded parameters after dropping the receiver slot, before zipping.
The checker registers a derived field by result type alone. Successful
scanning, receiver agreement and `Declaration.arity` together imply that
a getter has no explicit parameters. Recursive calls retain
`RecursiveSignature` for mismatches.

After an ordinary pure body succeeds, check its return in the callee's
home unit under the callee key. A recorded destination has already been
checked at the tail. For an unmarked result with nested Nat, require
the recorded tail type and compare it to the declared result at depth
64. An exhausted comparison gives `NatDepth` at the callee tail, including
for derived getters. A missing source remains a recording error.
`inlineReturnRecorded` rules that error out for selected checked calls.

An active pure function without an installed signature needs a second
body traversal. At `inlineFn` budget `n`, recheck the receiver at `n-1`
and the arguments at that same expected-type budget in caller scope.
Install the checked argument tuple and result layouts for the body.
With `p` formals including the receiver, enter `trBlock` at `n-3-p`.
This pays for the call, the `p` projections, the empty `unpack` and
`trBlockAt`. A call with the signature already in scope checks the packed
arguments only. Foreign method dispatch resets both stacks.

The `experimental-whole-batch` control selects a predicate whose tail is
`self.test()` under `d` right-nested conjunctions. Its first call has
`998 - 3*d` expression fuel. Reaching the same call inside the rebuilt
body costs another `7 + 3*d`. The scanner and translator accept depths 1 and 164
and exhaust at 165 and 200. A mutual call through a free function checks
that the inner definition retains the outer signature.

These are the only intrinsic alternatives in ordinary bodies.

| Spelling and inputs | Result or limit |
| --- | --- |
| `None`, `Some(T)` with expected Option(T) | Option(T) via recorded constructor index 0 or 1 |
| `Some(T)` without expected option | inferred Option(T) |
| `Option::Some(T)` in the same inference branch | `InferredQualifiedSome`. The unresolved fallback only recognizes the one-segment name. A recorded qualified constructor uses injection. |
| `maps(Set(K), Set(V))` | Set(Map(K,V)) |
| `enabled(action returning S)`, `steps_to(action returning S, S)` | Bool via the step hypothesis at the predicate interpretation |
| `one_of(Set(T))` | Step binding T only in a let. Include `one_of(maps(...))` with either closed keys or symbolic choice. Reject as a value. |
| I or B receiver, `to_u8()`, `to_u16()`, `to_u32()`, `to_u64()`, `to_i8()`, `to_i16()`, `to_i32()`, `to_i64()` | the respective B destination |
| B receiver, `to_int()` | Int |
| B receiver, `wrapping_add(B)`, `wrapping_sub(B)`, `wrapping_mul(B)`, `wrapping_shl(B)`, `wrapping_shr(B)`, `saturating_add(B)`, `saturating_sub(B)`, `saturating_mul(B)` | same B, exactly `bvModifier` |
| Int or interval receiver, `to_nat()` | Nat |
| Set(T), Seq(T) or Map(K,V) receiver, `len()`, `is_empty()` | Int, Bool respectively, including the range length specialization |
| Set(T) receiver, `subsets()` | Set(Set(T)) |
| Set(Set(T)) receiver, `flatten()` | Set(T) |
| Set(I) receiver, `min()`, `max()` | Nat for Nat elements, otherwise Int |
| Map(K,V) receiver, `keys()`, `contains_key(P(K))` | Set(K), Bool respectively |
| Map(K,V) receiver, `remove(P(K))`, `update(K,V)` | Map(K,V) |
| Seq(T) receiver, `update(Int,T)`, `push(T)`, `tail()`, `slice(Int,Int)` | Seq(T) |
| Seq(T) receiver, `head()`, `elements()` | T, Set(T) respectively |

`always`, `eventually`, `leads_to`, `weakly_fair` and `strongly_fair`
are rejected as ordinary value calls. Set `contains` is absent from the
checker intrinsic cases even though the translator has that spelling.
For any remaining method dispatch the checker must supply a declaration
or reject. The scanner reports `UnclassifiedIntrinsic` if a call has
neither a declaration nor a recognized intrinsic rule. Prove this case
unreachable under the current ordinary checker.

### Static branches and closure of the split

`checkModel` sets `staticOnly` to false. Invert `scalarType?`, the literal
guards and the origins of operand types to exclude the following static
rules. Keep `StaticScalar` for the corresponding layout failure if the
entry point is ever widened.

| Static inputs | Checked result |
| --- | --- |
| Rational or float D (`f8`, `f16`, `f32`, `f64`), unary negation, addition, subtraction, multiplication, division, also remainder for floats | D |
| paired D comparisons and equality | Bool |
| `Rational::new(Int,Int)`, `Rational::from_int(Int)`, `I.to_rational()` | Rational |
| `Rational.floor()`, float `is_nan()` and `is_infinite()`, `String.chars()` | Int, Bool, Bool, Seq(Char) respectively |
| Set((T,T)) receiver, `closure()`, `reachable(T)` or `reachable(Set(T))` | same relation, Set(T), Set(T) respectively |

For the proof, invert a success of each checker judgment above. Split on
the syntax constructor and then on every successful resolution, overload
and context branch, including empty lists. Failed alternatives contribute
only the facts used by the next branch. In particular the last method
fallback is a selected pure implementation, and the last step fallback
is an expression at the state type. Neither generates an unknown intrinsic.
A residual checker success with no row blocks the proof. Require explicit
constructor matches in the inversion lemmas and a contradiction for each
error leaf. The inventory is a source audit for statement review. The
kernel exhaustiveness obligation remains `checkedCases`.
