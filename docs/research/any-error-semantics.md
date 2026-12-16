# When an arm of `any` fails

**Trying later arms preserves the safety verdict if every fault stays fatal.**
For pure, terminating steps within budget, keeping and erasing post-fault
candidates are observationally equivalent for pass/fail. Keep the ordered
list and error bit ([F0019](../F0019-surface-semantics.md), [#249](https://github.com/joshvera/vrai/issues/249)).

Start at `self.n = i64::MAX`. X returns `S { n: self.n + 1 }`, Z returns
`S { n: 0 }`. A true `require` enters the choice without guaranteeing a
visit to Z ([ledger](approximation-ledger.tsv#L92), rows 92, 125, 128, 131, 134).

| Arms | Lean `Raw` prediction | Predicted VM yields | Observed result, count |
|---|---|---|---|
| X, Z | `([0], true)` | none | overflow, 1 |
| Z, X | `([0], true)` | 0 | overflow, 2 |
| Z, Z | `([0,0], false)` | 0, 0 | ok, 5 |
| X, Z under `require false` | `([], false)` | none | ok, 1 |

Predictions use `d909990f`. Only the last column is measured. Spock 0.15.0
(`2bd1c24`) ran uncached with one worker, deadlock off and no invariants
for these rows. JSON `generated` includes init and all levels (Z,Z runs twice).

The [12 specs](any-error/) cover four table rows, X,X, three invariant
cases, constraint and init errors, and two nested choices.
[`just docs/research/any-error/replay`](any-error/justfile) compares
[recorded results](any-error/observed.tsv) with the [release build](../../README.md#build)
or a supplied absolute Spock path.

## What survives in Lean

`Fragment.lean`, `Expr.lean`, `FragmentGuardChoice.lean` and `Domains/` are in
[Surface/Tr](../../formal/Pipeline/Pipeline/Surface/Tr/). Other unlinked Lean
files are in [Preservation](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/).

* **Explicit arms.** `Raw` concatenates candidates and ORs failure bits.
  Failed returns and guards give `([], true)`, false guards `([], false)`.
  Both kinds of guard suppress their subtree. Literal and computed
  successes survive earlier faults, in order with duplicates. Fault
  positions and causes disappear (`Source.lean:35–38,79–80,123–130,142–161`).
* **Binder choice.** Separate from the explicit-arm reader, `Domains.choose`
  folds identically over ascending integers. At MAX, `self.n - i` over
  `-1..=0` faults then yields MAX (`Domains/Choice.lean:11–12`,
  `Domains/Interval.lean:43–49`, `Fragment.lean:209–219`).
* **Typed actions.** Plain `let x = one_of(s)` and the interval translation
  use `oneOf`. A bad domain faults. An empty set gives no yields and no
  fault. Each sorted member runs the continuation, combining like `any`
  (`Expr.lean:1256–1264`, `Domains/Choice.lean:39–59`,
  [Mode.lean:385–402](../../formal/TypedTLA/TypedTLA/Mode.lean#L385),
  [Actions.lean:113–123](../../formal/TypedTLA/TypedTLA/Actions.lean#L113)).

**Why the verdict agrees.** Source `expansion` rejects the whole failed
batch, so erasing later candidates preserves `sourceReach`
(`Source.lean:182–184`, `ScalarReach.lean:15–20`). Typed `NextC` can follow
survivors. Both policies reach the first faulty origin by identical clean
steps. Its bit falsifies `LocalC`, hence `SafeC`, regardless of extra states.
Without reachable faults all steps on reachable paths agree
(`ScalarSafety.lean:18–24`, [Constrained.lean:115–133](../../formal/Pipeline/Pipeline/Constrained.lean#L115)).

Partial actions can disable a branch on a failed precondition. Angelic choice
needs one witness. Disabling overflow would prune behavior and mask #363's
safety failure ([RFD0001:663–666][rfd]).

| Proof | Dependence on full enumeration |
|---|---|
| #353 | `complete_guarded` proves translation for 1–8 fitting literal records, excluding X. It makes no guard totality claim (`Fragment.lean:183,209–215`, `FragmentGuardChoice.lean:340–349`). |
| #358 | `prepare` and `prefix_run` distinguish failure, disabling and fold entry. Unused actuals can fault before the fold (`PrefixSelection.lean:89–97,149–162,201–204`, `ParamReturn.lean:189–207,220–228`). |
| #363 | `ForestStep.selected` preserves both components given leaf evidence. For closed demo leaves `Supports.safety` requires nonempty, bounded, clean results. Nested overflow leaves `([0,0,1], true)`, unsafe (`ForestStep.lean:52–57`, `DirectSafety.lean:177–182,235–251`). |
| #366 | `Domains.choice` uses `Same.append` for the entire suffix. `derive` and `universal` are independent (`Domains/Choice.lean:39–59`, `Domains/Interval.lean:136`, `Domains/Universal.lean:11–16,40–46`). |
| #371 | Given checker premises, `siblings` and `selected` preserve the fold through helpers and nesting. At MAX the example keeps `([7], true)` (`ActionComposition.lean:28–46`, `ActionForest.lean:43–64,151–157`, `ActionExamples.lean:154–166`). |

## Which error does Spock report?

The [engine](../../spock/crates/spock_engine/src/) visits explicit arms in
order and loops over binders ([lower.rs:5396–5406,5457–5463,7019–7021](../../spock/crates/spock_types/src/lower.rs#L5396),
`compile.rs:1178–1186,1200–1205`). In ordinary interpreted generation
the first uncaught fault ends that state's enumeration with its span.
A matching `Try` can catch undefinedness including checked overflow
(`rt.rs:31–40,286–301`, `vm.rs:452–467,794–807,966–980`). X,X reported the first
addition. Ordinary `enabled` can stop at Z. Under symmetry or for actions
marked exhaustive by refinements, it continues because success can hide errors
depending on order (`compile.rs:1758–1766,3047–3049`).

Breadth-first search flushes earlier yields first. Across workers the earliest
problem by (frontier index, successor index) ends the run. New-state invariant violations win
ties with errors. Generation errors carry kind, message, span and parent
trace (`search.rs:3912–3946,3242–3283,3301–3324,1748–1750`). Use 3912–3917
instead of [Eval.lean:423][collect]'s stale 1832–1876.

**Neither direction of “run reports Error iff a reachable arm faults” holds.**

* With invariant `n > 0`, X,Z reported overflow but Z,X reported an invariant
  violation, even with an added constraint excluding Z. Step violations,
  map keys outside slots (invariant violations) or an earlier deadlock can
  also win (`search.rs:79–88,3713–3724,3307–3316,3919–3933`).
* Z,Z with constraint `1 / self.n == 0` reported division by zero. Source
  admission requires `some true`, so predicate failure adds no edge
  (`ScalarReach.lean:17`). Division by zero in init failed before any step.
  Invariant and terminal checks can also error (`search.rs:1633–1648,3276,3679,3928–3932`).
  Limits and budgets are distinct errors. Partial order reduction can
  replace full enumeration with `por_succs`
  (`rt.rs:37–41`, `search.rs:1788–1795,3821–3826`).

## TLC and TLA+

In [pinned TLC](https://github.com/joshvera/vrai/releases/tag/tlc-6926ea7),
Boolean [`\E x \in S : P(x)`][exists], [disjunction lists][list] and [binary
disjunction][or] stop at the first true operand or witness. Earlier
exceptions propagate. With `P(x) == (1 \div x = 1)`, `P(1) \/ P(0)` skips
[division by zero][div]. Reversing operands exposes it. Exhaustive
[next-state generation][next] continues after yields. A reached error
[stops][stop] the [worker][worker] and check. TLA+ leaves some values
unspecified. Even `3/0 = 3/0` holds by reflexivity. The logic has no
evaluation order or exceptions ([Lamport, §6.2, p. 67][logic]).

## Proposed proof and test

For supported scalar steps with sufficient fuel and capacity
(`Source.lean:143`), derive ordered events from syntax. Count failed guards
and exclude masked bodies. Prove the bit is set iff some event faults.
Project the prefix through the first fault, or all yields on success.
Erasing later events leaves this projection unchanged. Binder reachability
still needs a bridge from `choose`.

**Search targets.** Assume faithful compilation and enumeration, matching
checked arithmetic, state encoding and admission, clean nonempty
initialization and total constraint, invariant, step and terminal checks.
Use finite exact-state safety BFS without handlers, reductions or resource stops.

* By frontier exhaustion, `Outcome::Ok` implies every `sourceReach`
  origin has a clear step bit (`search.rs:1705–1709`).
* By tracing parents through clean earlier levels, a reported undefined
  operation **evaluating `next`** at s implies `sourceReach src s` and a
  set bit there. The message alone cannot identify the phase (`search.rs:3679`).

**First milestone, Lean only.** Leave all five results intact. Ordered lowering,
lexical lets, moved-error controls and collection membership already exist
(`OrderedLowering.lean:54–63,162–185`, `OrderedControl.lean:44–68`,
[justfile:283–297](../../formal/Pipeline/justfile#L283), [Den.lean:135–157][den]).
`Trace.ordered_at` and `Trace.receiver_program` allow receiver reads only in guards.
Their `walkAt` uses `labelIn` and plain `compute` for returns, rejecting X
(`GuardProgram.lean:148–164`, `OrderedArms.lean:65–67,89–100,175–184`).

Extend the return case with `computeAt` and `lower_at`
(`OrderedNumbers.lean:29–52,84–90`). For valid demo choices with checker
trace, sufficient slots, fitting n and literal offsets k, derive the
projection above from actual plain-target `actionProg` for guarded mixtures
of literals and `self.n + k`. Exhibit X,Z at MAX and MAX−1 to ensure
the premises admit both. Only the plain target lowers (`OrderedLowering.lean:52`).

**Extensibility test.** Freeze the flat proof. In a new module add nested
`any` (rejected at `OrderedArms.lean:277`). Prove that its events equal
the concatenated child events for arbitrary supported children. Apply the
unchanged projection theorem with zero new proofs about individual
returns, guards or first-fault selection.
For Z,(X,Z),Z check `([0,0,0], true)` and prefix `[0, fault]` at MAX,
then `[0,MAX,0,0]` without error at MAX−1. Moving X past the inner Z
must fail the prefix check. Dropping the final Z must fail the list check.

**Rust bridge.** Differentially replay those inputs with a VM sink accepting
every yield. Compare ordered prefixes and normalized first faults (Lean
includes the value, `OrderedNumbers.lean:61`, `rt.rs:300`). This empirically
tests what CLI reports leave unobserved.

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
