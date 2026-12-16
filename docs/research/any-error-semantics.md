# When an arm of `any` fails

**Keep the error bit and the ordered candidates.** For [F0019](../F0019-surface-semantics.md)
and [#249](https://github.com/joshvera/vrai/issues/249), compare full successor
generation at one state first. A search report answers a different question.

At `self.n = i64::MAX`, let X return `S { n: self.n + 1 }` and Z return
`S { n: 0 }`. The table shows field values for a checked step with a
consumer that accepts every yield.

| Arms in order | Lean source `Raw` | Spock yields before returning | Result of generation |
|---|---|---|---|
| X, Z | `([0], true)` | none | overflow |
| Z, X | `([0], true)` | 0 | overflow |
| Z, Z | `([0, 0], false)` | 0, 0 | complete |
| X, Z behind `require false` | `([], false)` | none | complete |

These predictions follow from the code at `d909990f`.
A true prefix enters the choice. It cannot guarantee a visit to Z
([ledger](approximation-ledger.tsv#L92), rows 92, 125, 128, 131, 134).

## What survives in Lean

Lean filenames below are relative to [Surface/Tr](../../formal/Pipeline/Pipeline/Surface/Tr/),
with [Preservation](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/) as the default.

* **Explicit arms.** `Raw` pairs a list with a failure bit. A failed return
  gives `([], true)`. A false guard gives `([], false)`, a failed guard
  `([], true)`. Both suppress their subtree. Siblings concatenate lists
  and OR bits, starting at `([], false)`. Thus an in-range literal survives
  an earlier fault just like a computed success. Duplicates survive.
  Error positions, causes and counts disappear (`Source.lean:35–38,79–80,123–130,142–161`).
* **Binder choice.** The separate `Domains.choose` folds the same operation
  over an integer interval in ascending order, with a block body.
  For `self.n - i` over `-1..=0` at the maximum, `i = -1` faults and `i = 0` still
  contributes the maximum. General binders fall outside the explicit-arm
  reader (`Domains/Choice.lean:11–12`, `Domains/Interval.lean:43–49`, `Fragment.lean:209–219`).
* **Typed actions.** Plain `let x = one_of(s)` and the interval translation
  use `oneOf`. A bad domain faults. An empty set gives no yields and no
  fault. Each sorted member runs the continuation, combining like `any`
  (`Expr.lean:1256–1264`, `Domains/Choice.lean:39–59`,
  [Mode.lean:385–402](../../formal/TypedTLA/TypedTLA/Mode.lean#L385),
  [Actions.lean:113–123](../../formal/TypedTLA/TypedTLA/Actions.lean#L113)).

Source `expansion` rejects the **entire** failed batch, even its good prefix
(`Source.lean:182–184`, `ScalarReach.lean:15–20`). Typed `NextC` can follow a
survivor, but `SafeC` requires a clear bit at every reachable origin.
Reflecting reachability needs clean source expansions (`ScalarSafety.lean:18–24`,
[Constrained.lean:119–133](../../formal/Pipeline/Pipeline/Constrained.lean#L119)).

### Which results depend on the fold?

| Change | Dependency |
|---|---|
| #353 | `complete_guarded` proves translation and guard structure independently of evaluation. Its shape and validity premises restrict the tail to 1–8 fitting literal records, excluding X. It makes no claim about runtime guard totality (`Fragment.lean:183,209–215`, `FragmentGuardChoice.lean:340–349`). |
| #358 | `prepare` and `prefix_run` separate failure, disabling and arrival at the ordered source fold. Entry and helper binding do not depend on sibling order. Even an unused failing actual matters (`PrefixSelection.lean:89–97,149–162,201–204`, `ParamReturn.lean:189–207,220–228`). |
| #363 | On the demo graph, `ForestStep.selected` preserves both components given leaf evidence. For closed leaves `Supports.safety` requires a clean, nonempty result satisfying the bound. A nested overflow leaves `([0,0,1], true)` and refutes safety (`ForestStep.lean:52–57`, `DirectSafety.lean:177–182,235–251`). |
| #366 | `Domains.choice` uses `Same.append` for the complete suffix. Stopping on failure would change this induction. `derive` and `universal` are independent of the choice fold (`Domains/Choice.lean:39–59`, `Domains/Interval.lean:136`, `Domains/Universal.lean:11–16,40–46`). |
| #371 | `siblings` and `selected` carry the fold through resolved helpers and nested choices under supplied checker premises. At the maximum, the true-guard example keeps `([7], true)` (`ActionComposition.lean:28–46`, `ActionForest.lean:43–64,151–157`, `ActionExamples.lean:154–166`). |

## Which error does Spock report?

For ordinary interpreted `check`, the [engine](../../spock/crates/spock_engine/src/)
compiles explicit arms in order and loops over binder values
([`lower.rs:5396–5406,5457–5463,7019–7021`](../../spock/crates/spock_types/src/lower.rs#L5396),
`compile.rs:1178–1186,1200–1205`). Checked overflow is undefined.
Only a matching `Try` can catch undefinedness. Otherwise the first executed
fault returns from the VM with location information. Swapping two failing
arms at distinct spans can change the diagnostic even with identical raw
results (`rt.rs:76–80,96–99,286–301`, `vm.rs:452–467,794–807,966–980`).

That ends this state's enumeration. Breadth-first search checks earlier
buffered yields first. If the error wins, the **run ends** with
`Outcome::Error` carrying kind, message, span and trace to the parent.
The earliest frontier position and yield index win across workers.
A new state's invariant violation at or before that position takes priority
(`search.rs:3646–3649,3664–3685,3912–3946,3242–3283,3301–3324,1748–1750`).
With a single parent and invariant `n > 0`, Z then X reports a violation
if Z is new and admitted. X then Z reports overflow. Short-circuit
`enabled` can stop at Z. Symmetry forces exhaustive evaluation
(`compile.rs:1748–1766,3047–3049`).

## TLC and TLA+

In [Vrai's pinned TLC](https://github.com/joshvera/vrai/releases/tag/tlc-6926ea7),
Boolean [bounded existence][exists] (`\E x \in S : P(x)`) stops at the first
true witness in enumeration order. [Disjunction lists][list] and [binary
disjunction][or] stop at the first true operand. An evaluation exception
encountered first propagates. For `P(x) == (1 \div x = 1)`, evaluating
`P(1) \/ P(0)` skips [division by zero][div]. Reversing the operands exposes it.

Exhaustive [next-state generation][next] explores alternatives
even after a yield. A reached error goes to the [worker][worker] and
[stops checking][stop]. TLA+ itself assigns meaning even where the operator
leaves the value unspecified. For instance `3/0 = 3/0` holds by reflexivity.
There is no logical exception or arm order ([Lamport, §6.2, p. 67][logic]).

## Proposed refinement and first milestone

Continuing is useful for diagnostics and for explicitly partial actions
where an unmet precondition disables a branch. An angelic search for one
witness can accept a good alternative. Silently disabling overflow would
prune behavior and make universal safety easier to prove. It would even
remove the failure in #363's example, contrary to [RFD0001:663–666][rfd].

Keep all five results unchanged. Read each step as `(candidates(s), fault(s))`.
Prove the bit is set iff some live evaluation fails. Induct over the prefix,
domain and arms, counting failed guards but excluding masked bodies.
After clean initialization, a reachable step fault in the scalar model means
`∃ s, sourceReach src s ∧ fault(s)`. Each incoming step needs a clear bit
and a candidate passing the constraint. Extending this to binders requires
connecting the separate `choose` evaluator to reachability.

**Target, per state.** For related inputs, Spock's VM with an always-accepting
sink returns an uncaught evaluation error iff `fault(s)`. On success it
emits the same ordered list with duplicates. Require supported syntax,
matching checked arithmetic, sufficient depth and capacity, no handlers
or search reductions. Depth exhaustion alone sets the bit (`Source.lean:143`).
Prove compilation, guard masking and domain order preserve evaluation.
The bit establishes existence only. Diagnostics and partial yields need
events up to the first fault. Even the overflow text differs. Lean IR
includes the offending value (`OrderedNumbers.lean:61`, `rt.rs:300`).
Lifting the equivalence to search requires visiting the origin with
no competing stop, as Z then X shows.

**First prove the Lean IR instance.** For any integer labels `xs`, show
`SpockIR.collect (xs.map Order.event)` fails iff some label is outside
i64. This follows from [Den.lean:135–157][den] since every label produces
an event. Induct to recover exact order and duplicates on success.
After a yield, `firstOk` returns true while `collect` still reports the
first error ([Eval.lean:422–436][collect]). Apply `Trace.ordered_guards` to the live
labels of the scanned demo arms and reuse `Same` for the source and typed
results (`Actions.lean:15–25`).
This covers actual `lowerA` output even though `lowerModel` refuses the
constrained model (`OrderedArms.lean:22–30`, `OrderedLowering.lean:54–64,187–195`).
Agreement with Rust remains a separate obligation.

Test extensibility by adding a guarded local `let` via `Trace.ordered_in`
(`OrderedLowering.lean:26–35,175–185`). Add only the scan and evidence of
slot capacity and frame size beyond the usual validity and trace premises.
Require fewer obligations than a separate collection proof and zero edits
to existing proofs. Use the demo's closed sum `i64max + 1` in both orders,
a masked overflow and a moved middle fault with equal aggregates
(`ReplayControl.lean:94–98`, `OrderedControl.lean:44–68`). Check the last
mutation on the event stream. The bit alone should miss it.

[exists]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L2228-L2243
[list]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L2311-L2325
[or]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L2634-L2649
[div]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/module/Integers.java#L154-L159
[next]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/tool/impl/Tool.java#L1211-L1256
[worker]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/tool/Worker.java#L115-L123
[stop]: https://github.com/tlaplus/tlaplus/blob/6926ea7990abf2fbc3f549680b6d9e42c4b1426d/tlatools/org.lamport.tlatools/src/tlc2/tool/ModelChecker.java#L648-L680
[logic]: https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=85
[rfd]: ../../spock/docs/rfds/RFD0001-spock-language.md#L663-L666
[collect]: ../../formal/SpockIR/SpockIR/Eval.lean#L422-L436
[den]: ../../formal/SpockIR/SpockIR/Den.lean#L135-L157
