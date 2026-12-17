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

[BodyReached.lean](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean)
is the frozen #440 interface. It collects the judgment, its derivation
from `BodyStmt.checkedStatements` and the open obligations in one file.
A counterexample that requires changing the interface gets its own diff
and review round.

### Family signatures

For a function or action, `Reached w i v` gives the checked block at
position `i` and the committed entry for its key. Only the latter picks
the first dispatch. Use the [declaration correspondence](induct-stmt.md#proof-boundary)
to connect that entry to an actual request. Selection can see a generic
initializer before the second drain. Only a completed history can supply
its visit. The [checker proofs](checker-lemmas.md) establish coverage,
declaration preservation and stability of the resolved input.
[BodyDispatch](whole-bodies.md#from-reached-visits-to-the-model-translators)
applies them to selected requests.

Derive child checks from the enclosing head or tail equations. A let
visits its annotation, right-hand side and pattern in order. Its suffix
starts in the pattern's post-state. Preserve the expected type and
result through the empty suffix. For an expression, distinguish the raw
value from the effective result after narrowing or coercion.

Target proofs supply the layout, scope, active declaration keys,
continuation and remaining fuel for that same occurrence. The local
`ValueReached` and `ActionReached` in
[BodyStmt](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean)
describe request suffixes. Extending these results to nested bodies and
general continuations remains part of the family proofs.
