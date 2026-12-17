# F0019 records and matches, #440 review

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
[audits all 29 named theorems](../../formal/Pipeline/scripts/WholeBodyRecordsTest.lean).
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
context. The five [unfinished examples](../../formal/Pipeline/scripts/WholeBodyRecordsOpen.lean)
remain outside every gate. Their 29 open obligations cover checker inversion,
layout, budget, children and branches. They do not establish `checkedSound`.

## Enumeration from the checker

[Syntax](../../formal/Surface/Surface/Syntax.lean#L47) and
[`exprBodyAt`](../../formal/Surface/Surface/Check/Expr.lean#L725)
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
| `.guardedMatch` | Checker rejection, including the action fallback to expression checking. |

All nine [`PatternKind` cases](../../formal/Surface/Surface/Check/Expr.lean#L2543)
enter `patternAt`. Use each actual result's context and ordered lets.

| Pattern | Cases |
| --- | --- |
| `.wild`, `.path` | Unchanged scope or nullary constructor. If lookup fails, reject qualified paths and uppercase names registered as constructors. Otherwise bind the path text for zero or one segment. Distinguish a first binding from a repeated alternative lookup. |
| `.int`, `.bool`, `.bitVec` | Integer or contextual fixed-width test, Boolean test, explicit `BitPattern`. |
| `.positional`, `.named`, `.tuple` | Empty and nonempty projection lists, recursive subpatterns, explicit fields, shorthand and omitted rest fields. A repeated field in a named pattern is a checker rejection. |
| `.or` | Ordered expansion at arm heads, including the binding obligation above. `NestedAlternative` outside expansion. |

[`letPatternAt`](../../formal/Surface/Surface/Check/Expr.lean#L2186)
accepts only single names, wildcards binding `_` and recursive tuples.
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
