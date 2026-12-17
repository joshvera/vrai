# Model-bound constants in inline models (#248)

The [inline census](https://github.com/vrai-lang/vrai/actions/runs/49860016932/attempts/2)
stopped at constants for 64 models. The [atom census](https://github.com/vrai-lang/vrai/actions/runs/49870988657)
found another 55 among the 75 that stopped first at atoms. A frame supporting
both forms can therefore revisit 119 distinct models. The baseline is 61 of
264 reaching record checks (47 named, six inline, eight with atoms). All eight
atom candidates failed record shape. The gain in admissions there was zero.

## Which value belongs to this model?

Add `Whole.Records.FromConstants ds cs`. Keep the root selection and identity
checks of [FromAtoms](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean).
Require membership in `g.models`, a unique entry-file match by name, no base,
unit zero with empty prefix, checked path, name, span and equality of the full source and checked
entry lists. Partition that list by position into optional atom bindings `ds`,
nonempty constant bindings `cs` and exactly `p.entries`. Preserve identifiers,
expressions, spans and order. Reinterleaving must reproduce the list. Keep all
atom declaration, table and label checks. Reject any remaining extra entry.

Match each `ModelEntry.const n v sp` to exactly one uninitialized root
`ConstItem`. Cover every such declaration once, even for unused constants.
Following [declareConsts](../../formal/Surface/Surface/Check/Model.lean#L306),
require distinct keys, `key = n.text`, `item.value = none`,
`st.consts.get? key = some ⟨item, 0, some v, 0, true⟩` and the declared
checker type `c` with `st.constTys.get? key = some c`. Imported and already
initialized declarations cannot discharge these obligations. Keep the recording check, plain context,
action and predicate sites, record ownership, field order and generated checks.

## What a read proves

Proposed statement, with `uses` determined by the source derivation.

```lean
Sound grammar → Valid (FromConstants ds cs) g m p → Covered grammar p →
  ValueCoverage p ds cs uses →
  ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
    t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t ∧
    AtomDomains p.st ds ∧ ConstantReads p.st cs uses
```

`ValueCoverage` checks every bound value and traverses the selected initializer,
step and predicates, including callees and nested constant references. Each
expression path needs the recorded resolution and type at its exact unit, span and
function key. Collect every `.const key` occurrence during traversal. A caller
cannot omit a read or substitute a same-spelled local. Start with Boolean and
integer literals, typed atom labels, finite sets of those labels and references
within this fragment. Require the checked destination type and layout at each
use. A finite derivation tracks the active keys and remaining fuel, rejecting
cycles, uncovered syntax and insufficient fuel. Ordinary checking does not
give the experimental [dependency schedule](../../formal/Surface/Surface/Check/Model.lean#L373).

For each read of type `c` with layout `τ`, derive [trPath](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L490)
at the actual budget `k + 1`. Prove that `trDest k` on the exact bound expression
returns the term `w` built by induction on its value derivation, giving
`trPath (k + 1) Φ Γ cx sp = .ok ⟨τ, w⟩`. Use the recorded
checker type and its layout, switch to `d.valueUnit`, clear locals and `self`,
push the key and preserve the rest of the context. Thus `ConstantReads` pins
the typed term at the use site, including the chosen atom index. Body rules
can invoke this lemma. No translation success is a source premise.

Prove expansion on the original state. Show that skipping the two binding
forms preserves every settings lookup, the model is stateful and the ignored
list is empty. Derive `Readings` and reuse `completeOfReadings` from the
[atom proof](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AtomFrame.lean).
Keep existing frames, the checker and the translator unchanged.

## What still blocks admission?

[Records.Covered](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L17)
requires layout including generated type checks, an initializer witness, a
next-action witness and a test witness for every requested predicate. After
record shape and layout succeed, a constant read solves only a leaf of those
body proofs. For example, [three_each](../../spock/specs/missionaries_and_cannibals.spock#L36)
also needs a map initializer containing the union of two constant sets.

A syntax-directed body rule could cover families. Test it on both
[lost_update models](../../spock/specs/lost_update.spock#L48). They share the
initializer, transitions and invariant and differ in the size of `Proc`.
Parameterize the proof by the checked domain and record layout. Compose
rules for map comprehensions, constructor values, choices, guarded calls,
updates, record spread and quantified predicates. The initializer rule for
`{ rm -> Working for rm: RM }` would also serve [tcommit](../../spock/specs/tcommit.spock#L14)
and [two_phase](../../spock/specs/two_phase.spock#L22). The latter still needs
additional fields, empty sets and message constructors. Count a model only
when all four witnesses compose.

## Acceptance checks

Use sibling models binding the same integer key differently and pin its
effect on the translated initial field. Also read a model-bound atom set
with overlapping label spellings across types. Prove kernel rejections and
run executable controls for missing or duplicated bindings, changed values,
wrong unit or provenance, stale resolution or type, swapped labels, omitted
reads and an extra request. Exercise shadowing and the fuel boundary.
Run hosted `whole-model-refusals` over the same identities. Split both cohorts
by next refusal and report record shape, layout, body coverage and complete
admissions separately. Run the fixtures and axiom audit under `lean-full`.
