# A checked frame for models with inline actions (#248)

[Records.FromInline](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Inline.lean)
adds six candidates at the record check. The named-spec case, including
`lock.two_procs`, is unchanged.

## Effective spec and checked identity

For a model without a base or a spec reference, the effective spec is its
complete source entry list in unit zero. Require exactly one explicit `init`
and one explicit `next`. Preserve all requests, spans, order and repeated
predicate occurrences. Missing `deadlock` means true. An explicit Boolean keeps
its value. Never synthesize a spec or infer actions for an assumption-only model.

Require the graph to list the requested name. Its first file must have the
entry path and exactly one model of that name. Require a successful recording
check, [Whole.Identity](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Selection.lean)
(unit-zero path, model identifier and declaration span), an empty root prefix
and exact equality of source and checked entries. For each action and predicate
check its unit-zero path span in `resAt`, declaration and unit in `fnDefs`, and
source header. Selection uses no translator result or target term.

## Statement

Use `FromInline` as a [Whole.Records frame](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean).
Require `p.unit = 0` and `mo.entries = p.entries`. The latter fixes the order
to `init`, `next`, optional constraints, optional invariants and optional
deadlock. Reject extra entries, even empty fairness. Prove
`fromInline : FrameSound FromInline` by deriving
`entriesIn p.st = .ok (p.entries, p.unit)` and `stateless p.st = false`.
Then specialize [Records.complete](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean).

```lean
Sound grammar → Valid FromInline g m p → Covered grammar p →
  ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
    t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t
```

Keep `NamedLt.Plain`, state type, record ownership and field order, generated
type checks, body coverage and ordered predicate alignment. Leave `Whole.Valid`
and `Whole.complete` intact. Test both deadlock modes. Require rejection proofs
for a stale identity or site, missing actions and dropped or reordered requests.

## Hosted projection

[Main at 13a0872d](https://github.com/vrai-lang/vrai/actions/runs/49845230448/attempts/2)
stopped 217 of 264 at selection, 32 at field layout and 15 at record count.
[The diagnostic at c763f4d8](https://github.com/vrai-lang/vrai/actions/runs/49845765203)
used the same inventory and recording checker in `whole-model-refusals`.

| First check among the 217 | Stopped | Remaining |
|---|---:|---:|
| No inherited base | 50 | 167 |
| Both actions present exactly once | 7 | 160 |
| Checked model identity and entries | 5 | 155 |
| Exact request grammar | 149 | 6 |
| Plain context and recorded declaration sites | 0 | 6 |

Of the 149, the first extra entry was an atom declaration in 75, a constant
in 64 and another request in 10. Dropping those entries would lose model
inputs. The six survivors raise the projected record-check count from 47 to
53. Four use default deadlock checking (`die_hard.die_hard`, `hour_clock.hc`,
`sliding_puzzles.klotski`, `two_phase_handshake.mc`). Two disable it
(`fair_recovery.plant`, `packet_sequence.wrapped`). The projection stops before
layout and body coverage. The existing whole-model filter still admits 0/264.

## Regression gate

[WholeInlineTest](../../formal/Pipeline/scripts/WholeInlineTest.lean) in
`whole-model-refusals` checks the same inventory, all refusal counts, the six
model identities and their deadlock settings. Of 264 rows, 47 named and six
inline reach record checks. `Inline.counterSlot` proves a necessary condition
for the fixture grammar. The checker must identify a record with exactly a
Nat field followed by a Bool field. Zero of the six have that layout. The
test stops for body analysis if any gains it. Other grammars are outside
this count.
