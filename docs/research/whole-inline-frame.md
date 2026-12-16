# A checked frame for models with inline actions (#248)

Proposed for statement review. A model can give its behavior directly. Requiring
a named spec hides these models before we inspect their records. Keep the named
case, including `lock.two_procs`, unchanged.

## Effective spec

For a model without a base or a spec reference, the effective entries are its
entire source entry list in unit zero. Require one explicit `init` and one
explicit `next`. Preserve every remaining request, including its span, order
and repeated predicate occurrences. An absent `deadlock` means true. A Boolean
setting keeps its value, including false. Never manufacture a spec declaration,
fill in a missing action or infer behavior from an assumption-only model.

## Proposed statement

Add `FromInline` beside the existing [record frame](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean).
Prove `fromInline : FrameSound FromInline`. Its two conclusions are
`entriesIn p.st = .ok (p.entries, 0)` with `p.unit = 0`, and
`stateless p.st = false`. Derive both from source and checker evidence.
Then specialize [Records.complete](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean).

```lean
Sound grammar → Valid FromInline g m p → Covered grammar p →
  ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
    t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t
```

Use the [whole-frame identity checks](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Selection.lean).
The first file has the entry path, the graph lists the requested name, and
exactly one declaration in that file has that name. Require a successful
recording check, matching unit-zero path and root prefix, model identifier,
declaration span and complete entries. Check every action and predicate
occurrence at its unit-zero path span against `resAt`, its declaration and
unit against `fnDefs`, and the corresponding source header. Translation
success and target terms supply no selection evidence.

Require exact equality with `p.entries` in the existing record grammar:
`init`, `next`, then optional constraint and invariant lists and an optional
deadlock flag, in that order. Reject extra entries, even empty fairness.
Keep `NamedLt.Plain`, state type, record ownership and field order, generated
type checks, all body coverage and ordered predicate alignment. Keep
`Whole.Valid`, `Whole.complete` and their scalar premises unchanged.

## Review checks

Distinguish checked inline selection from fitting the request grammar and
from full coverage. Test a default-on model and an explicit false flag.
Rejection proofs should catch a stale identity or site, a missing action,
a named spec, and lost or reordered requests. A target mutation must catch
a flipped deadlock bit or dropped invariant.
