# Can the request fire on a fair run?

A model can have an initial state, a fair execution and a proof of
`P leads_to Q`, yet every execution reaching `P` can be unfair. Check
**every prefix** for a fair continuation and **each trigger** for a fair
witness. Report both answers alongside the property.

This is a design for [#255](https://github.com/vrai-lang/vrai/issues/255)
and [#163](https://github.com/vrai-lang/vrai/issues/163). The
[whole-model frame at f5403bb8](https://github.com/vrai-lang/vrai/blob/f5403bb8eb07fe61bf1a744e00e72601dab7dbd5/docs/research/whole-temporal-frame.md)
proposes retaining the selected requests in order. Leave that translation
contract unchanged, including its refusal of `changes:`. The checks below
consume the retained model. Claiming the same result about source runs
also requires correspondence of evaluations and behaviors.

For each admitted constant valuation, bind the evidence to the same
checked input, selected model, limits, constraints and fairness list.
Keep the setting, list position, syntax path, resolved declaration and
binder expansion index with its values. Two copies of the same request
need two rows. Record an empty expansion explicitly. Use the whole
property tree, since [the specialized lists](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean)
can omit inline leads-to and other shapes.

## Which steps count?

Work on full states. Write `I` for initial states passing the state
constraint, `C(s,t)` for the target state and step constraints, and
`N(s,t)` for `Next(s,t) ∧ C(s,t)`. A legal prefix starts in `I` and uses
`N` or implicit equality steps. Stuttering remains available even when
the step constraint excludes it. Let `R` be the states reachable this way.
Keep the separate [safety checks](../../formal/Pipeline/Pipeline/Constrained.lean)
on raw evaluations, including those before pruning.

For one instantiated fairness action `A` with view `v` (identity by default),
define these labels.

| Label | Test |
| --- | --- |
| Count | `B(s,t) := A(s,t) ∧ v(s) ≠ v(t)` |
| Enabled, constrained proof | `E_C(s) := ∃ t, B(s,t) ∧ C(s,t)` |
| Enabled, engine | `E_E(s) := ∃ t, B(s,t)` |
| Taken on a legal edge | `T(s,t) := B(s,t)` |

Search the entire action for enabledness, including alternatives outside
the observed cycle and even outside `Next`. Test the **actual pair** for
occurrence. A different action reaching the same view value need not
reach the same full state. On a legal edge a view change excludes
stuttering, so the edge already satisfies `C`.

For each clause use its own strength and the selected enabledness.
Weak fairness requires infinitely many takes if enabled continuously
from some point. Strong fairness requires infinitely many takes if
enabled infinitely often. On a repeating cycle, WF passes if some node
disables the action or some edge counts. SF passes if **all** nodes
disable it or some edge counts. Include the closing edge. Check all
clauses on the same run.

[Fair.onC and engineBehavior_fairC](../../formal/Pipeline/Pipeline/Constrained.lean#L514)
give the proof interpretation and the direction from engine-fair to
proof-fair runs. With matching actions, evaluations and legal graph,
a universal result over proof-fair runs transfers to engine-fair runs.
A proof-fair witness or extension might disappear. To reuse one in the
other direction, recheck it there or prove `E_E → E_C` for every clause
on `R`. The latter suffices for equality of the run sets. The constrained
theorem itself requires no such agreement.

### Evidence for projected fairness

Follow the [fairness view design](fairness-views.md). First enable only
experimental, ordinary unconstrained model fairness. Filter successful
action returns with a fresh successor binding and typed view inequality.
Prove that the resulting successor relation is exactly `B` and derive
both labels from it. Preserve strength, captures, scope and every binder
assignment. Keep the unprojected weak-`next` shortcut restricted to its
original shape.

Before using successor lists, check successful enumeration and defined
comparisons on the states used by the proof, including all reachable
states for closure and all off-cycle alternatives at a lasso node.
Check the action error flag even alongside a counting success. Require
defined constraints wherever used. A failed view, faulting sibling or
exhausted budget cannot establish disabledness. Test a failing view on
an unchosen successor.

Keep [ignored fairness visible](../../formal/Pipeline/Pipeline/Surface/Verify.lean#L526).
An empty `fairOf` result alone cannot distinguish absence, empty expansion
and failure. One unsupported clause blocks dependent temporal success,
even aggregate success with zero properties. Retain independent safety.
Keep [both refinement guards](../../formal/Pipeline/Pipeline/Surface/Tr/Refine.lean)
until the spec labels are checked on mapped sources and pairs and the
model labels on concrete ones. Require separate support for fairness
as a property, effect substitution and ranking helpers.

## D2. Does every prefix extend?

Check `I ≠ ∅` separately. [NV0](../../spock/crates/spock_smt/src/prove/nonvacuity.rs)
checks constrained initialization per valuation. For Lean, replay an
admitted initial witness or apply `SafeC.hasInitC` to checked safety.
An empty `I` makes prefix closure vacuous.

For a chosen interpretation let `Good` contain states with an infinite
legal suffix satisfying all fairness clauses, starting there without
another initialization test. The proposed bridge is

`(∀ legal prefixes p, ∃ fair run agreeing at every position of p) ↔ R ⊆ Good`.

Cut a fair extension at the endpoint for the forward direction. For the
reverse, splice the suffix at that state. A finite prefix changes neither
recurring takes nor eventual or recurring enabledness. In the constrained
case this targets `MachineClosedC`, whose legal paths can represent any
prefix by stuttering thereafter.

1. **Sufficient proof.** For each reachable state and each enabled
   clause, exhibit one successor that both counts for that clause and
   satisfies `N`. A proved inductive cover can replace `R` here. Use
   [the sub-action theorem](../../formal/Pipeline/Pipeline/Closure.lean)
   and `machineClosedC_of_subActionC` for the constrained reading.
   [Ranking VC 5](../F0017-proof-certificates.md#7-liveness-obligations-and-machine-closure)
   gives a stronger inclusion check for the constrained reading only.
   [Leads.sound](../../formal/Pipeline/Pipeline/Ledger/Rankings.lean)
   already returns closure with leads-to under its certificate premises.
   Generate the closure obligation independently even without rankings.
   A failed inclusion test leaves closure unknown.
2. **Exact finite fallback.** Index full reachable states. Check initial
   coverage, a path from an initial state to each index, exact successor
   lists up to edge membership including stutters, and all labels in both
   directions. Recompute the greatest fair core by pruning and take its
   backward reachability set. [LGraph.fairFrom_iff](../../formal/Cert/Cert/FairCore.lean)
   characterizes this set and [mcB_iff](../../formal/Cert/Cert/ClosureTest.lean)
   tests it at every node. Prove the graph-to-model equivalence for the
   chosen labels and constraints, extending the plain
   [closedB_iff](../../formal/Pipeline/Pipeline/MachineClosure.lean) route.
   This constrained adapter is new work. Keep the ordinary property
   checker's constraint refusal until its soundness argument covers them.
3. **Refutation.** Replay a reachable prefix and prove its endpoint has
   no fair continuation, for example by exclusion from that exact set.
   One unfair lasso, an unreachable extra node in a cover or a search
   timeout cannot establish this.

## Does this antecedent occur?

For an occurrence and assignment, `Hit` means there exists a fair run
and an applicable position on it satisfying the antecedent. Start with
total state predicates under fixed binders. Prove these reductions by
the same cut and splice argument.

| Request | Positions tested | `Hit` iff some state satisfying `P` is in |
| --- | --- | --- |
| `P leads_to Q` | Every position | `R ∩ Good` |
| Top-level `P implies Q` | Position zero | `I ∩ Good` |
| `always(P implies Q)` | Every position | `R ∩ Good` |

Under matching closure the intersection with `Good` is redundant. For
leads-to, `Q` may hold at the triggering position. Optionally test
`P ∧ ¬Q` too, to show that a response is ever owed beyond that point.
Neither witness establishes eventual response.

* **Witnessed.** Replay the legal prefix, position, assignment and
  successful predicate evaluation. For a state hit, remove implicit
  stutters and pass the prefix newest first to
  [isTraceCB](../../formal/Pipeline/Pipeline/Constrained.lean#L358).
  Retain the original position. Supply matching closure or a checked
  fair continuation, for example a loop through the endpoint or a stem
  to a later fair loop. A solver model satisfying `Inv ∧ P` alone may
  describe an unreachable state.
* **Absent.** Prove exclusion on the applicable set by exact enumeration
  or a checked invariant excluding `P` (initial exclusion suffices for a
  root implication). Distinguish unreachable, reachable only on trapped prefixes,
  and an empty fair language. Claim the second only with a reachable
  witness and exclusion of **all** fair hits. A bounded miss is unknown.
* **Unknown or unsupported.** Record the open premise or unsupported
  syntax. For step or future antecedents require a suffix and the actual
  [Temp.Sat](../../formal/Pipeline/Pipeline/Props.lean#L57) context. Leads-to
  uses `false` for its antecedent, implication flips the enclosing polarity.
  A stutter satisfies a boxed step and fails an angled one. Leave nested
  contexts without a position rule unsupported.

For fairness itself, report reachable enabledness separately from whether
the WF or SF antecedent can hold on a fair run. A reachable fair loop
enabled everywhere (WF) or somewhere (SF) witnesses the latter.
For exact finite exclusion, look for a nonempty strongly connected subset
of `R` with this enabledness pattern and a cycle. For every clause require
an internal take or its cycle disabling test above. Keep the original
labels even for exits from the subset. A repeated tour visiting every
internal edge realizes a witness. Conversely the infinitely recurring
states of a witness form such a subset. Testing only maximal components
can miss an always-enabled subcycle. To show a clause actually excludes
a behavior, check a legal lasso fair for every **other** clause and
violating this one. Redundant or disabled clauses can coexist with closure.

Record truth, closure and activation separately in the proposed extension
to the [ledger](../F0023-property-ledger.md). Require initialization
and closure for aggregate temporal success
under fairness, plus the existing safety, coverage and property checks.
Keep a checked fair counterexample even if another prefix is trapped.
A proved vacuous implication remains true. Award an explicit non-vacuity
claim only for witnessed occurrences, with all requested instances
accounted for and a nonempty domain for a family claim. Report missing
evidence per valuation without pooling witnesses across models.

## Distinguishing models

These are expected results from the definitions. All models allow
implicit stutter. Run each under both strengths unless specified.

**Counter and bit** (adapt [probe.rs](../../spock/crates/spock_engine/tests/probe.rs)
to one clause). Start at `(0,false)`. `A = next` always offers a bit flip
and, when guard `g` holds, an increment modulo three preserving the bit.
Repeat the two flips at zero. Bits follow visit order.

| View | `g` | Enabled | Taken | WF | SF |
| --- | --- | --- | --- | --- | --- |
| identity | true | 11 | 11 | pass | pass |
| counter | true | 11 | 00 | fail | fail |
| counter | false | 00 | 00 | pass | pass |
| counter | bit is false | 10 | 00 | pass | fail |

With increments disabled, stutter forever at the start. Only identity
fairness rejects it. With intermittent increments, stuttering forever
after one flip is fair even under SF. Yet the three-increment cycle at
bit false witnesses continuous enabledness on a fair run. The table
tests a particular run.
With increments always enabled, use the three-increment cycle and
fair action restricted to the wrap `2 → 0` to catch a missed closing take
under SF.

**Closure.** Each row has one fairness action. Unlisted moves are absent.

| Initial and next | Fair action | Expected observation |
| --- | --- | --- |
| `r → g` or `r → t`, then idle | `t → g` | `Good ∩ R = {r,g}`. The prefix `r,t` refutes closure. `t leads_to g` is vacuous. Staying at `g` refutes `g leads_to t`. |
| Same, add `t → g` to next | Same | Closed. `t` occurs on a fair run and fairness forces the return. |
| `r → g`, then idle | `r → t` | Sub-action fails at `r`. Every prefix can reach or stay at `g`, so closure holds. |
| `0 → 1`, then idle, constrain states to zero | `next` | Only zero is reachable. `E_C=0`, `E_E=1`. Stuttering there is proof-fair and engine-unfair. Only proof closure holds. |
| Same transition, constrain states to one | `next` | No admitted initial state. NV0 fails even though closure holds vacuously. |

**Triggers.** Start at zero, idle, and take `1 → 0` as the fair action.
For `(n=i) leads_to (n=0)` with `i ∈ {0,1,2}`, only zero fires and it
is answered immediately. Add `0 → 1` and `1 → 0` to next. Both models
are closed. Now `i=1` fires with a response owed, still absent at time
zero for a root implication. Two remains unreachable. Remove fairness
and the prefix `0,1` followed by stuttering refutes the `i=1` instance.

### What closes the issues?

For #255 compare Spock and the translated Lean evaluator on the same
instances, node and edge labels and lasso verdicts. Check both strengths,
the error controls, ignored fairness with empty properties and refusal on
either refinement side. For #163 require checked D2 evidence on constrained
and unranked models, and per-occurrence trigger results with replayable
witnesses or exclusion proofs. Mutate one constraint, swap two binder
records and remove one duplicate. Reject stale evidence in each case.
Audit new soundness theorems and their axioms in the hosted Lean gate.
Keep new checks experimental through negative controls and full-corpus CI.
This design adds no checker, theorem or review signature.
