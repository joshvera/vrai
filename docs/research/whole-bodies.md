# One record body rule for both lost_update models ([#440](https://github.com/vrai-lang/vrai/issues/440))

The two [models](../../spock/specs/lost_update.spock#L49) select the same
methods and invariant. Only the binding of `Proc` changes. Derive the bodies
from the selected declarations. For a checked binding with ordered labels
`ls`, use the atom literals indexed by `List.range ls.length` in both map
comprehensions, the action choice and the quantifier. Admission proves
typed translation and retention of the requested check. The invariant can
still fail for `two_procs`.

## Proposed statement

Use [FromAtoms at a3fdc165](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
and the four [Records.Grammar obligations](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L11).
Keep `Valid` unchanged, including the recording check, full source identity,
plain context, action and predicate resolution, and checked state slot.
Add one grammar indexed by the atom bindings `ds`.

```lean
theorem bodiesSound (ds) : Sound (bodies ds)

theorem admitBodies (v : Valid (FromAtoms ds) g m p)
    (h : derive ds p = some w) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t ∧
      AtomDomains p.st ds ∧
      ∃ ok, t = result p none w.constraints w.invariants w.initial w.next ok
```

`derive` checks the recorded source and constructs a typed witness for `p.S`.
The witness contains closed and receiver actions and two ordered lists of
state predicates. Its constructors take their terms from the source rules.
There are no caller-supplied target terms, site lists or success equations.
Each grammar field is the existence of its corresponding
source derivation, with the layout and table facts it uses. Prove that success
of `derive` supplies `Covered (bodies ds) p` and fixes all four outputs.
Prove soundness by induction on the derivations. Apply
[atomsComplete](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AtomFrame.lean)
and identify the retained outputs by determinism of layout, action and
predicate translation, inducting over `Aligned` for each ordered list.
The final equality pins the terms even when a wrong term has the right type.

## What the derivations check

* **Layout.** Traverse the root record in declaration order. Allow `Int` and
  maps keyed by the same declared atom type, with integer or nullary-variant
  values. Recover type IDs, units, fields, constructor order and labels from
  checker tables. Preserve source type identity even when layouts coincide.
  For `lost_update`, derive `Pc = sum bool (sum bool bool)` and
  `S = pair int (pair (map atom Pc) (map atom int))`. Prove the layout and
  `typeOkOf p.st (.def_ p.id) p.S p.init.unit = .ok none` by the
  [type rules](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L43).
  No field in this fragment generates a range check. Keep ranges outside it.
* **Initializer.** Check a closed, parameterless record return. Match each
  explicit write once by field name, reject missing or extra writes, and
  build the row in layout order. Allow integer literals and single-binder
  map comprehensions whose key is the binder and whose value is an integer
  or a resolved nullary constructor. Derive each destination equation before
  applying [Records.construct](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Records.lean#L81).
  Generalize the fixed slots and spans of [Threads](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Threads.lean#L24).
* **Step.** Check a receiver method choosing an atom and then an ordered list
  of action calls on `self` with that argument. Resolve each method span to
  its key, declaration, unit and callable signature. Require a nonrecursive,
  effect-free action taking that atom and returning this state. Check the
  actual in caller scope. Bind the formal in the [fresh callee scope](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1441)
  with caller names reserved. Derive the parameter let, equality guard and
  `Self { ..self, ... }` return. Allow field reads, indexing, integer addition
  and map updates. Derive each inherited projection from the original receiver
  and use `Records.update` for the complete row.
* **Tests.** Traverse every selected constraint and invariant, including
  repeats. Require a receiver-only Boolean method. Compose typed equality,
  implication and single-binder `all` with the same reads, constructors and
  map length (cardinality of the map domain). Distinguish built-ins from
  resolved methods. The quantifier's local scope ends before the consequent.

For each node, check the relevant type, pattern and resolution records at the
actual function key, unit and span. Track source locals, typed environment,
receiver and remaining fuel. Derive `binderDom` from the atom tables at each
site. Build the child terms in the extended scope. Reject unknown forms and
exhaustion. Prove the block equations at sufficient fuel and lift with
[block monotonicity](../../formal/Pipeline/Pipeline/Surface/Tr/Fuel.lean#L379)
to 1000 for actions and 999 under the predicate's `trBlockAt 1000` wrapper.
No call to a translator or acceptance test decides coverage.

## Which models would pass?

The [hosted atom census](https://github.com/vrai-lang/vrai/actions/runs/49870988657)
identified eight candidates. These are source projections pending hosted
verification. The target is **two new admissions**.

| Model | Expected result under this rule |
| --- | --- |
| `lost_update.one_proc` | All four witnesses with domain {0} |
| `lost_update.two_procs` | All four witnesses with domain {0, 1} |
| `tcommit.three_rms` | Layout and map initialization fit. The decision action needs guarded alternatives, set membership and predicate calls. |
| `asynch_interface.three_data` | Atom and range fields, then a nondeterministic initializer |
| `channel.three_data` | Nested `Chan` record with range fields |
| `key_value_store.small` | Option-valued maps, sets and nested maps |
| `kvstore.three_keys` | Option fields and variants with payloads |
| `two_phase.three_rms` | Payload variant and set fields alongside the supported map |

## Acceptance evidence

In hosted `whole-model-refusals`, run the same selector on every identity.
Build `ds` and `p` from the graph and recording state. Prove once that a
successful selection under the recording check yields
`Valid (FromAtoms ds) g m p`. Run the same `derive` used by the theorem.
No dispatch on file, model name, cardinality, fixed spans or type IDs.
Check the exact two new identities after derivation, deduplicate against prior
admissions and report the union over 264. Require recorded frame evidence and
the full witness for each hit. Audit the theorem and controls under `lean-full`.

For [lost_update](../../spock/specs/lost_update.spock#L15), check both initial
maps over the actual domain, filled with `Read` and zero, and `x = 0`. Check
the same domain in the choice and universal quantifier. Pin both branches.
Reading saves the old `x` and advances to `Write`. Writing uses `reg[p] + 1`
and advances to `Done`. Preserve untouched fields, the implication from all
processes being done to `x == pc.len()`, and explicit `deadlock = false`.

Prove that a stale binder or callee resolution breaks the source witness.
Reject a truncated two-process domain or a swapped constructor index in
the target. For well-typed source mutations, require loss of the original
target equality. Drop a guard, change the increment, overwrite an inherited
field or drop the invariant. Exercise the same controls on hosted graphs.
A changed program may still belong to the grammar.

## Next boundary for constants

[Hanoi](../../spock/specs/hanoi.spock#L6) reads `D` and `N` through the bounds
of `Disk` and `Tower`. A later constants rule must follow both endpoints from
field types and binder domains through `boundExprs`, including the defining
unit and exclusive-bound flag, and prove those reads in the cleared scope of
[trBound](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L648), or reject
the range. Scanning expression bodies alone would miss these dependencies.
