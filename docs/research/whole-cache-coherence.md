# Recording and semantic identity in F0019 (#440)

A recording answers where the checker observed a fact. Its key includes
the role, unit, full span and, for a specialization, the recording owner.
When translation or scanning follows a retained range expression it must
restore that expression's owner as well as its unit.

A type answers what a declaration means under its own substitution.
Range equality uses the normalized endpoint, with source locations
erased and names interpreted in declaration scope. It never compares
recording keys. An ordinary alias or constant has no type arguments or
caller `Self`. Generic declarations receive just their formal arguments.

Active calls use the resolved declaration key shared by `fnDefs` and
`callables`, including the declaring unit, owner and specialization when
present. `roots_callable` specializes `roots_coherence` to both indexes.
`Cx.forCall` pushes the callee key at each call. `Cx.active_entry`
shows that even a root labelled with a display name, as in `trRefine`,
uses its declaration key for recursion. `Cx.active_recording` shows that
a change of recording owner preserves the active declarations. Source
names still supply local variable names and diagnostics. For example,
`State::init` can call a free `init` without a recursive edge. A call
from the free function to itself is recursive. The controls also cover a
same-named predicate and helper, a nested action and a limit inside the
helper.

[`Cache.fresh`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CacheCoherence.lean)
starts `Check.run` with only the resolved units, model and trait bindings,
with recording enabled. This rebuilds the declaration indexes, nominal
allocations and ordered lists from source. For each materialized alias,
constant signature and generic alias, it checks the target type expression
again in its declaring unit. Each query starts with empty alias, constant
and endpoint tables and just the fresh nominal allocations in `monoTypes`.
It cannot read another query's results. A mismatch prevents root selection.

| Checker fields | Obligation |
| --- | --- |
| 11 occurrence and conflict tables | Recording only, under the existing occurrence and conflict checks |
| 2 bound tables | Check effective identity on reuse and compare the retained payload and provenance with replay |
| 12 declaration indexes and caches | Compare with declaration-scoped fresh resolution |
| 5 ordered multimaps | Compare complete lists in declaration or body order |

[`roots_coherence`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean)
applies `Cache.coherence` at successful selection. For every semantic
index and every key, the two lookups are equal, including absence. The
comparison covers the union of both key sets and requires Lean equality
of the values. `Cache.independent` gives the same lookup in any two
accepted cache populations over the same source, regardless of insertion
order. Source candidate lists remain ordered. Across different programs,
nominal ids can differ. The result is conditional on selection and does
not prove that every checked program is selected.

`experimental-whole-batch` tests both orders of two generic actions
sharing a bound, equal and unequal computed ranges at instantiation,
and ordinary types shadowed by a generic parameter. Each of the 19 maps
and seven related indexes has an independent mutation. The seven are
`monoTypes`, the two nominal arrays, `stateTy`, `derived` and the constant
and callable orders. Reordering a map or generic alias list preserves
selection. Swapping the results at two different substitutions fails it.
`whole-model-refusals` checks fresh agreement on the hosted inventory.

## Shared reachability judgment

Proposed interface for [checkedCases](whole-bodies.md#statement-for-review)
in `Whole.Records.BodyLimits`. The two families share one checker trace.
`World` packages the graph, model, recording state, ordered roots, the
three hypotheses below and the derivation of **that** checker run.

```lean
theorem checkedWorld (hc : Check.checkModel g m true = .ok st)
    (h : RequestFrame g m st rs) (sel : roots st = .ok rs) :
    Nonempty (World g m st rs)

inductive Reached (w : World g m st rs) : Point → Prop
  | root {p} : Picked w p → Reached w p
  | child {p q} : Reached w p → Direct w p q → Reached w q
```

A trace node retains the checker rule, inputs, depth, before state,
result and after state. Factor each successful bind at its intermediate
state. Keep every fold remainder, including the empty suffix. Identify
a visit by child positions in the trace, including the attempt number
for a probe. A `Point` carries that position, request index, focus,
active declaration keys and source return context `ret`. The following
rules define `Picked` and `Direct`. Neither is a family parameter.

* **Pick** the committed `defineCallable` or `defineMono` body for init,
  next or an indexed test. Match unit, key, item and signature using
  `roots_callable`. Enter with the actual owner, substitution, receiver
  and parameters. Init takes no state. Next and each test take one,
  by receiver or named parameter. Actions return the checked state and
  tests return Bool. Pick the selected state's checked layout obligations
  too, including bound expressions.
* **Descend** to any immediate premise of the executed
  [checker rule](whole-body-rules.md), including auxiliary checks.
  A let visits annotation, RHS and pattern in checker order. Its suffix
  starts in the pattern's post-state. A guard adds no bindings. Matching
  guards, arms, quantifiers and choices extend only their own branches.
  Successive binders see earlier ones. Restore the outer scope on exit.
  Suffixes keep the tail, expectation, final result and return context.
  Retain rolled-back visits as probes, ineligible as committed evidence.
* **Follow** a checked reference to its defining check in this trace,
  including queued instances, constants and retained bounds. Check
  actuals in caller scope. Enter the declaration in its own scope with
  its key active. The first recursive edge re-enters the checked body
  under a new signature and the [reduced budget](whole-body-rules.md#calls-and-methods).
  Only an already installed signature ends the expansion.
  Tail actions inherit `ret`. A bound action pushes its result type,
  pattern and saved caller suffix with its scope and outer return context.
  `enabled` and `steps_to` install their respective Boolean observations.

`Reached` is the least closure of these rules. Prove root introduction
by inversion of `hc` and child introduction from the parent run equations.
An equal subrun elsewhere, a matching span or a final table hit cannot
start a derivation.

### Family signatures

Here `d` is checker depth, `b,z` delimit the actual check and `k` is
the entire remaining translation allowance. The value and step suffix
foci refer to the loops **inside** the block scope. The expression focus
keeps `exprBodyAt d`'s raw value and post-state `mid`, the recording
boundary, the actual expectation and the effective result `v`. Keep
later literal narrowing, sibling coercions and flattened folds distinct
from the raw check. A fold need not write every intermediate type.

```lean
expr   (r : Reached w p) (site : p.focus = .expr d b e want raw mid v z)
       (a : At w p k Φ Γ c τ) :
       ∃ t, tr k Φ Γ c e = .ok ⟨τ,t⟩
values (r : Reached w p) (site : p.focus = .values d b want ss tail v z)
       (a : At w p k Φ Γ c τ) :
       ∃ t, trBlock k Φ Γ c ss tail = .ok ⟨τ,t⟩
steps  (r : Reached w p) (site : p.focus = .steps d b state ss tail z)
       (a : At w p k Φ Γ c τ) (h : Handles p.ret τ Φ Γ F alg out) :
       ∃ x, trBlockA k Φ Γ c F alg out ss tail = .ok x
```

`At` is the following conjunction for a committed use after the
[named limit split](whole-bodies.md#closed-limits). Prove it at roots
and transport it along the applicable edges. It cannot be chosen as
an unrestricted `Live`.

* No named limit applies and `c.st = st`. Unit, recording owner,
  `c.active`, recursive signatures in `Φ` and effective reads including
  absence agree with this path. `Front.lay st Front.layDepth T = some τ` for
  `T = v.ty` or `T = state` respectively. Raw re-entry uses its intrinsic
  type before conversion.
* Each innermost visible binding in `b.body.scopes` has its target name
  in `c` and layout in `Γ`. If `b.body.hasSelf`, there are `x, σ` with
  `c.self = some x`, `Γ x = some σ` and
  `Front.lay st Front.layDepth b.body.selfTy = some σ`. A named state
  parameter uses its local binding. For a value let of layout `σ` the
  suffix gets `Γ.extend (c.name x) σ` and `c.bind x`. Extend in pattern
  order, preserving unshadowed reads and reserved caller variables.
* The source rule costs fit `k`, including continuation re-entry. Start
  action blocks at 1000 and predicate blocks at 999. A guard at `k+1`
  gives both children `k`. A simple unannotated value let at `k+2`
  gives its RHS `k` and suffix `k+1`. Otherwise report `BodyFuel`.

`Handles` interprets the source return context. Its cases are
`Alg.act Φ τ` with `Out.top τ`, the two typed Boolean observations, and
binding a result of layout `τ` before resuming the saved suffix under
the outer handler. Prove that each accepts every term of layout `τ`
in every fresh extension preserving saved live variables. The bind case
uses the suffix induction hypothesis in that extension. Neither `Reached`
nor `checkedCases` assumes any translated term or continuation succeeds.

This excludes the missing receiver, a Boolean suffix with integer layout
and a Boolean action paired with `Out.top .int`. Trace extraction, the
extension laws, limit split and family proofs remain open.
