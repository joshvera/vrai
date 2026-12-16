# Checked atom declarations in inline models (#248)

**For statement review on `fc9a6a5e`.** The [hosted inline census at 8b7578df](https://github.com/vrai-lang/vrai/actions/runs/49860016932/attempts/2)
found 75 of 217 models without a spec reference whose first extra entry was
an atom declaration. Some also need constants or assumptions. For example,
[three_each](../../spock/specs/missionaries_and_cannibals.spock#L60)
binds `Person` and then assigns two constants. It must still stop at constants.

## Source evidence

Add a separate `Whole.Records.FromAtoms ds` frame. Keep the
[inline selection checks](https://github.com/vrai-lang/vrai/blob/8b7578df/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Inline.lean)
on the actual graph and recording state. Require the listed, unique model
in the entry file, no base, unit zero with empty prefix, checked path, name
and declaration span, and exact equality of **all** source and checked entries.

Split that list in source order. Record each `ModelEntry.atoms` with its
position, type identifier, ordered identifiers and spans in a nonempty list
`ds`. Require the other entries to equal `p.entries` exactly. Reinterleaving
must recover the original list. Thus init and next, predicate order and
multiplicity, and default or explicit deadlock stay fixed. Reject every
other entry, including spec references, constants, type pins and symmetry.

For each binding require a unique non-generic `type T;` in the entry file
and bind every such declaration exactly once. Follow
[declareTypes](../../formal/Surface/Surface/Check/Model.lean#L176).
Resolve `st.names[T]` to `.def_ id`, require `st.typeUnits[id]? = some 0`
and `st.types[id]? = some ⟨T, .atoms labels⟩`. Check each label's full
`st.atoms` list of `(id, index)` pairs in declaration traversal order.
Type IDs follow the checker table, independently of model entry order.
Indices start at zero within each binding's label list. A shared spelling
can identify different atoms in different types. Require `st.atomBases = []`
for ordinary translation. Keep the recording check, plain context, action
and predicate sites, record ownership, state slot, field order and coverage
obligations of [Records.Valid](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean).

## Proposed statement

```lean
Sound grammar → Valid (FromAtoms ds) g m p → Covered grammar p →
  ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
    t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t ∧
    AtomDomains p.st ds
```

For every binding, `AtomDomains` gives the checked label-to-index relation,
`Front.lay st Front.layDepth (.def_ id) = some .atom` and the following
[typeDom](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L735) equation
in any context with `cx.st = st`.

```lean
typeDom (k + 2) Φ Γ cx (.def_ id) =
  .ok ⟨.set .atom, setLit .atom ((List.range labels.length).map Tm.atomLit)⟩
```

Prove the corresponding typed
`binderDom` equation at `k + 3` from the recorded pattern type at the use
site. Equal-sized domains have identical numeric literals, so the source
and table checks must independently detect a label permutation.
No translation result is a validity premise.

[entriesIn](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L190)
retains atom entries. The current `FrameSound.expand` equation would
incorrectly require them to disappear. Factor the shared proof in
[Records.Model](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean)
through [Readings](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelSettings.lean#L53)
and an empty ignored list. Derive both internally. Prove expansion to the
full list in unit zero, equality of `settingIn` for every key with the
non-atom subsequence, `stateless = false` and `ignoredOf st true [] = []`.
Reuse the existing assembly and retention proof on the original state,
including generated checks. Keep `FrameSound`, `Records.complete` and the
named and inline interfaces unchanged. No translator changes.

## Acceptance checks

Use two root atom types with overlapping labels and reversed binding order,
plus siblings with different domain sizes. Exercise an init choice over a
typed atom binder and retain the selected value in the checked record.
A fixture-specific corollary must pin the translated choice domain and
field, repeated predicates and deadlock. The generic statement alone
does not identify a particular action body.
Require kernel rejection lemmas and executable controls for a missing binding,
a reordered label list against unchanged tables, a wrong type or index, a
stale binder site and a truncated domain. An extra constant must still fail.

Run `whole-model-refusals` on hosted CI against the same 264 identities.
Reproduce the 47 named and six inline candidates. Partition the 75 by next
refusal and list every new record candidate. Report layout and full body
coverage separately. The 75 are an upper bound on the gain at record checks.
Run the fixtures and axiom audit under `lean-full`. Keep constants in a
subsequent frame.
