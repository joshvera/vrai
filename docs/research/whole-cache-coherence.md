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

The selection check will compare semantic lookups to a fresh elaboration
from the resolved units, model and trait bindings. The reference starts
with empty tables and resolves aliases and constant types without memo
hits. Nominal declarations retain their interned identity. Compare by
lookup, preserving source order inside a candidate list. A disagreement
prevents selection before the scanner follows any cache entry.

| Checker fields | Obligation |
| --- | --- |
| 11 occurrence and conflict tables | Recording only, under the existing occurrence and conflict checks |
| 2 bound tables | Compare effective meaning, keep provenance for the reader |
| 12 declaration indexes and caches | Compare with declaration-scoped fresh resolution |
| 5 ordered multimaps | Compare complete lists in declaration or body order |

One coherence theorem should give lookup equality for every semantic
field and key after successful selection. Two accepted cache populations
over the same source then agree regardless of insertion order. This does
not permit reordering source statements or comparing raw nominal ids
across different programs.

Exercise both orders of two generic actions sharing a constant bound,
equal computed ranges in separate generic instantiations, and ordinary
alias and constant types shadowed by a generic parameter. Mutating a
cached value without changing its key must also break selection.
