# Closed assumptions in stateful inline models (#248, #249)

**Statement proposal at `72cfa79c`**

Admit the model setting
`assumptions = [f, g, f]` as three ordered calls to closed Boolean functions.
Keep the declarations and sites in the proof and the three expressions in
`Model.assumes`. A false assumption is a valid translation with a failing
global check. It cannot justify a safety verdict.

Of 119 [constant candidates](https://github.com/vrai-lang/vrai/blob/7cd231d8/docs/research/whole-constants-frame.md),
**75 move past the assumptions setting, 23 clear request shape, zero reach
record shape** under the current binding screens. Range bounds block 19 of
the 23. The [recount](#recount) separates this gain from body coverage.

## Request and recording

Use a new frame `FromAssumptions ds cs a` over the existing
[Records.Input](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean).
Keep `p.st` intact. Require a listed name, a unique matching model in the
entry file, no base or spec, unit zero with empty prefix, checked path,
identifier and declaration span, and equality of **all** source and checked
entries. Partition by original index into atom bindings, constant bindings
and settings. Retain the [atom](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
and constant inventories, distinct keys, provenance, slot, type and label
checks, including unused bindings. Allow empty inventories only where the
corresponding declarations require none. Reinterleaving must recover the input.

Require the settings projection to equal

```lean
entriesA p a := p.actions ++ assumptionEntry a ++ p.requests
```

This places the optional setting after `init, next` and before optional
`constraints, invariants, deadlock` in that order. Reject other entries,
duplicate settings and reordered requests. Keep the key, value and setting
spans. Distinguish absent, a single path and a sequence (including `[]`).
Normalize to `roots a` only for traversal, following
[Check.listOf and callable](../../formal/Surface/Surface/Check/Model.lean#L914).
Keep a separate occurrence for each element with its expression, path and
identifier spans. A repeated reference is legal.

For the first rule require a one-segment path to a unique root `.fn f`
selected independently from the entry AST. For every occurrence require

* `st.resAt.get? (0, path.span.lo, path.span.hi) = some (.fn k)` and
  `k = f.name.text = id.text` at that path.
* `st.fnDefs.get? k = some (f, 0)` with the full source declaration,
  `st.callables.get? k = some (.fn [] .bool)`, ordinary function kind,
  no type parameters, receiver or arguments.

Use [lowerModel](../../formal/Surface/Surface/Check/Model.lean#L1185) to recover
the ordered keys including duplicates. Invert the recording check to get
`Check.checkModelInfo g m true false = .ok (info, p.st)` with
`info.assumptions = (roots a).map (·.key)`. Require the recorded site even when
[pathKey](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L25) could
recover the same spelling. Qualified, generic and synthetic declarations need
their own selection proof. Models without actions remain under
[Assumed](../../formal/Pipeline/Pipeline/Verify.lean#L48).

## Shared state-predicate signature

Use [`Records.BodyLimits.BooleanAt` from #440](https://github.com/vrai-lang/vrai/blob/79ef6e5f/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L63)
as the single signature condition for every constraint and invariant in
the assumptions, bodies and temporal frames.
[Check.lowerModel](../../formal/Surface/Surface/Check/Model.lean#L1191)
checks the parameter types but accepts any result.
[Tr.statePredFn](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L271)
translates the block at Bool. Require the following fact at request
selection, before layout or body analysis.

```lean
-- In Records, project each installed Whole2.Ref to the shared root.
def asRoot (r : Whole2.Ref) : BodyLimits.Root :=
  ⟨r.key, r.decl, r.unit, r.pathSpan⟩

-- BooleanAt st state (asRoot r) unfolds to
-- st.callables.get? r.key = some (.fn [state] .bool)
```

Read `state` from `st.stateTy`. For a records input, `Valid.state` identifies
it as `.def_ p.id`. Use the same key and declaration as the unit-zero
resolution and `fnDefs` lookup in `Valid.installed`. Traverse
`p.predicates` (constraints followed by invariants), retaining every
occurrence and its path span, including duplicates.

[Declaration checking](../../formal/Surface/Surface/Check/Model.lean#L480)
counts a receiver as one parameter. Both `fn test(self) -> Bool` with no
other parameters and `fn test(s: State) -> Bool` with no receiver must
satisfy that same signature. In the plain context, `Cx.bindState` binds
the receiver or maps the named local to the target variable `self`.
A signature mismatch gives `.predicateSignature` at the request path.
Keep the separate nullary check for assumptions.

## Proposed completeness statement

The following signatures are schematic. `A` adds a closed-block judgment to
an arbitrary [Records.Grammar](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L11)
`G`. The two soundness proofs are uniform library theorems, discharged once
for a grammar. The model supplies only source and recording evidence.

```lean
abbrev Closed := Tm .empty (fun _ => none) .bool

theorem assumptionsComplete (rules : Sound G) (closed : ClosedSound A)
    (v : Valid (FromAssumptions ds cs a) g m p)
    (signatures : ∀ r ∈ p.predicates,
      BodyLimits.BooleanAt p.st (.def_ p.id) (asRoot r))
    (h : Covered G p)
    (reads : ValueCoverageA A p ds cs a uses) :
    ∃ (t : TFull) (ts : List Closed), Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧
      accept g m = .ok t ∧ t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      RetainsA p a ts t ∧ t.model.M.assumes = ts.map (·.e) ∧
      AtomDomains p.st ds ∧ ConstantReads p.st cs uses
```

`Valid` retains `Check.checkModel g m true = .ok p.st`, plain context,
action and predicate sites, state ownership, field order and checker slots.
Keep `Valid` unchanged. The extra frame premise `signatures` supplies the
proof on each test in [#440's RequestRoots](https://github.com/vrai-lang/vrai/blob/4b075aec/docs/research/whole-bodies.md#L34).
Extend those roots with the assumptions before layout inference. Recover
each checked assumption block at expected Bool with empty locals and no
receiver. Derive coverage or a witnessed limit at the actual key, unit and
span. Use the same checker inversion, scoped child facts, instance overrides,
call stack, type and fuel limits as for other pure blocks. No premise asks for a
translated term, successful lookup by the translator, evaluation to true,
or a successful run of the search.

`ValueCoverageA` traverses all bound values, both actions, **each assumption
body**, then the state tests. Concatenate the resulting read lists in this
order. Descend through calls and nested constant reads in their own units
with the current instance, lexical scope, active keys and actual remaining
fuel. Derive the lists from the syntax, including repeated calls. Reject
uncovered children, cycles, missing records and insufficient budget.
In [simple.five](../../spock/specs/simple.spock#L13), this must include
`N` in `n_assump`, independently of the separate range obligation for `0..N`.

### Fixing the read list independently of the grammar

The [implementation](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionModel.lean)
requires `CheckedBlock A ds cs st r xs` for each occurrence. It conjoins
`sourceSites cs st r = some xs` with `A ds cs st r xs`. The
[source traversal](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionReads.lean)
starts at the selected declaration, follows the checker’s effective resolution
key, and expands the selected model binding at each constant reference.
Each outer read precedes its nested reads. Operands and calls retain their
source order and actual budgets. The walk fails on an unsupported subtree.
An empty list denotes a successful walk with no reads.

Request paths reject conflicting ordinary resolutions. Body paths use
#440’s `BodyLimits.resolution` to check the instance key when present and
the ordinary key on fallback. A conflict on the effective key rejects
the walk even if the final resolution has reverted to the expected value.

The [negative control](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionControls.lean)
proves preservation for a grammar that always reports an empty read list.
`rejectsOneOmission` proves this grammar cannot satisfy the coverage premise
of either whole-model theorem for `one()`. Its comparison reads `N` at
destination fuel 994 on both siblings.

### Assembly

1. `ClosedSound A` proves from each covered root that its exact block
   translates to some `t : Closed`. Instantiate the block induction at
   `trBlockAt 1000 .empty (fun _ => none) cx .bool stmts tail`
   ([999 for trBlock](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L642)).
   Use `cx := { st, unit := u, key := k, fn := f.name.text, stack := [f.name.text] }`
   with the recorded definition unit. Unfold
   [assumption](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L341)
   using the site, table and arity facts. This yields the translation
   equation for each occurrence without binding a state.
2. Derive `Readings p.st q p.unit` for `q := settingIn (entriesA p a)`
   by expansion and lookup across both binding forms. Prove activity,
   `ignoredOf p.st true [] = []`, and
   `refs q "assumptions" = (roots a).map exprA`. The old frame's
   `settingIn p.entries` would lose this key. Induct on the occurrences
   to derive `AlignedA p.st (roots a) ts` pairing each site, resolved
   declaration and body equation with exactly one term, and
   `(refs q "assumptions").mapM (assumption p.st) = .ok ts`.
3. Set `checksA := { checks p gen constraints invs with assumes := ts }`.
   The list equation proves
   [Built.assumes](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelAssembly.lean#L39).
   Use the unchanged layout, action and test rules for the remaining fields,
   then `assemble` and the stateful branch of
   [trFull](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L150).
   `RetainsA` requires `AlignedA` and the original retention witnesses with
   `resultA` built from `checksA`. Keep generated checks, names, flags,
   defaults and every other output field unchanged. `TFull` carries no
   assumption names. The alignment supplies them by index.
4. Prove the empty specialization recovers `checks`, `result` and
   `Retains`. Keep the old theorem for frames with no assumptions.
   Its fixed empty list prevents direct application to a nonempty request.

## Preservation and verdicts

[Preserved](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelExtension.lean#L106)
relates init and step observations. Extend it with an independent closed
observation for each assumption. #440 gives term construction and typing.
Evaluation agreement needs a separate proof for each supported body rule.

Define `sourceResults g m` by selecting the source setting and declarations
from the original graph, evaluating their bodies in the selected model's
constant and atom environment with empty locals and no state. Follow lexical
bindings and calls in declaration scope. Use source values and operations,
as in [Source](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/Source.lean),
extended for the covered constants and blocks. Encode a Boolean as
`.ok (.bool b)` and a runtime fault as `.err`. Give missing selection and
unsupported syntax an outer `none`, distinct from `some []` and from a
runtime fault. Never compute this list from target terms or checker tables.

For the preservation grammar prove a uniform `ClosedPreserves A` by
induction over the covered blocks. Relate local and constant values to their
layouts, discharge reads by the binding proof and preserve short circuiting
and faults. At each root prove the source observation equals evaluation of
the constructed term under `elabCfg` with empty function and value environments.
Concretely, for every covered occurrence in a valid frame the strengthened
block lemma concludes

```lean
∃ t : Closed, assumption p.st (exprA r) = .ok t ∧
  sourceAt g m r = some (evalM elabCfg .empty (fun _ => none) t.e)
```

Here `sourceAt` selects by source position and path. Lift it with `mapM`
over the original occurrences to obtain `sourceResults`. Specialize
`assumptionsComplete` with this proof to strengthen its conclusion
by the following equations for the **same** `M := t.model.M` and source list.

```lean
∃ rs, sourceResults g m = some rs ∧
  rs = M.assumes.map (M.ev (fun _ => none)) ∧
  (SafeC M ↔ rs.all isTrue = true ∧ SafeC { M with assumes := [] })
```

Induct on `AlignedA` for the list equality. It preserves the first non-true
index, source name and outcome, including false versus error. Scanning
stops at that index before initialization, as in
[Spock](../../spock/crates/spock_engine/src/search.rs#L2055). The equality
describes pure observations and makes no claim about Rust execution.
For the equivalence, unfold [Global](../../formal/Pipeline/Pipeline/Model.lean#L104),
[GlobalC and SafeC](../../formal/Pipeline/Pipeline/Constrained.lean#L115).
Only the universal assumption conjunct changes. Configuration, init,
transitions, reachability, constraints and local obligations coincide.
The same factorization applies to `checkGlobalC` and
[Witness.clean](../../formal/Pipeline/Pipeline/Witness.lean#L7).
A false or faulting assumption rules out `SafeC`, a passing cover and a
clean named replay. It neither filters states nor supplies an invariant
counterexample. Do not infer action preservation from this factorization.

For a concrete first preservation rule, take a closed comparison of an
integer constant and a literal. Look up the unique binding in the source
model, evaluate its integer value and compare in source order. Use the slot
and read proofs to identify the emitted integer, then reduce the typed
comparison with the same operands. For a partial operation, prove the
fault case as well. A rule with only a typing proof contributes to
completeness alone.

## Recount

Local Lean 4.37 observation on the 153 graphs from
[whole-model-graphs](../../formal/Pipeline/justfile#L137), matched by path
and model to all 264 [inventory](../../research/translation-gaps/inventory.jsonl)
identities. A temporary probe used the base recording checker and the
`codex/whole-constants-impl` screens. Select unbased inline models with
exactly one init and next whose first extra after atom bindings is a
constant. Among them take the first remaining extra after both binding
forms. It was assumptions for 39 of 64 constants-first models and 36 of
55 after atoms. The other 44 keep their earlier classification.

All 75 had one sequence immediately after the actions in the settings
projection. All 126 occurrences passed the recorded source, site, signature
and definition checks above. The ordered keys matched `info.assumptions`.
Check other unsupported keys in source order first, then request order,
nonempty `boundExprs`, atom tables, declaration and slot
inventory, context and sites, constant value form, then record shape.

| Next refusal | Constants first | After atoms | Total |
| --- | ---: | ---: | ---: |
| properties | 14 | 9 | 23 |
| fairness | 4 | 7 | 11 |
| refines | 1 | 5 | 6 |
| step_properties | 3 | 3 | 6 |
| symmetry | 0 | 2 | 2 |
| inductive | 1 | 0 | 1 |
| invariants before constraints | 2 | 1 | 3 |
| range bounds | 14 | 5 | 19 |
| constant value form | 0 | 4 | 4 |
| **Total** | **39** | **36** | **75** |

The four value refusals are a nested set, two models with capacity maps
and a map comprehension. Looking past the range screen for diagnosis only,
eight more fail the value screen. The other 11 fail the current one-Int-field
record screen. This explains the 11 versus 23 projections in #440.
No new constant candidate reaches layout, body proof or complete admission.

Rechecking the shared signature with #440's `BodyLimits.roots` at
`4b075aec` passed all nine constraint and 148 invariant occurrences in
these 75 models. It also passed one constraint and three invariants in
the separate atom group below. The refusal rows were identical.

Separately, three atom models without constants pass the assumption sites.
`consensus live` and `tcp two_peers` stop at properties. `consensus inductive`
fails the one-atom-field record screen. Thus 78 settings advance overall,
24 clear request shape and one reaches record shape. These are screening
counts. No assumption body was certified by the recount.

### Identities by first refusal

Each group gives a file stem followed by its model names. Paths are under
`spock/specs` unless marked `examples/`. The two range rows split the same
19 models by the diagnostic above.

- **Properties** `aba_asyn_byz four`, `bcast_byz four no_bcast`,
  `bcast_folklore four`, `binary_search five_values`, `cat odd_boxes
  even_boxes`, `chang_roberts three`, `dining_philosophers five`,
  `dining_philosophers_pcal five`, `disruptor_mpmc mpmc_liveliness`,
  `disruptor_spmc spmc`, `elevator liveness_medium liveness_large`, `ewd687a
  mc`, `ewd840 ring_of_3`, `prisoners four`, `queens_pluscal four`, `quicksort
  three_values`, `real_time_hour_clock mc`, `single_lane_bridge two_each_way`,
  `span_tree five_nodes`, `span_tree_test four_nodes`.
- **Fairness** `cf1s_folklore four_procs`, `disruptor_mpmc mpmc`, `elevator
  safety_small safety_medium safety_large`, `ewd998_chan three`, `ewd998_pcal
  three`, `majority three_values`, `par_reach mc`, `token_ring six`,
  `write_through_cache live`.
- **Refinement** `barriers six`, `paxos one_acceptor three_acceptors
  three_ballots`, `vote_proof three_acceptors`, `write_through_cache
  two_procs`.
- **Step properties** `braf braf`, `coffee_can hundred_beans thousand_beans
  three_thousand_beans`, `fast_paxos four_replicas`, `simplified_paxos
  four_replicas`.
- **Symmetry** `multi_paxos small mc`.
- **Inductive** `examples/stock_ledger conserved`.
- **Order** `find_highest mc`, `lamport_mutex three_procs`, `sailfish
  three_nodes`.
- **Range bounds, then value** `paxos_commit two_rms`, `pcon_proof mc`, `slush
  small medium`, `stale_shrink patient tie_break_cascade patient_too_short
  patient_waits_twice`.
- **Range bounds, then record shape** `bakery two_procs`, `bosco four`, `btree
  mc`, `chameneos four`, `dining_philosophers anim`, `ewd840 json`,
  `game_of_life four_by_four`, `nbacc_ray97 two`, `queens four`, `simple
  five`, `simple_regular eight`.
- **Value** `cigarette_smokers three_ingredients`, `die_harder
  three_and_five`, `die_hardest five_three_three`, `echo three_nodes`.

## Acceptance checks for implementation

* Keep a valid closed assumption and put `State::bad` between two valid
  `State::good` occurrences, first in `invariants`, then in `constraints`.
  Use `fn bad(self) -> Int { 0 }` and repeat with
  `fn bad(s: State) -> Int { 0 }`. Require recording success, then
  `.predicateSignature` in unit zero at the middle path with key
  `State::bad`. Change the return type and body to `Bool { true }` and
  require all three occurrences to pass. In a local Lean 4.37 probe the
  old site screen accepted all four Int cases. The shared check rejected
  all four at the expected path and accepted all four Boolean controls.
* Use siblings with the same actions and different bindings for a constant
  read only by an assumption. Demonstrate successful translation for true,
  false and faulting cases. Check the first failing index and outcome with
  false and faulting calls in both orders. Keep a repeated call and compare
  absent, empty, singleton and list forms.
* Reject a dropped, duplicated or swapped occurrence against the original
  request, even with equal target expressions. Mutate the site, definition
  unit, signature, receiver, declaration body, binding provenance and
  transitive read list independently. Exercise shadowing and the fuel boundary.
* Audit the completeness and preservation proofs under `lean-full`. Pin
  the ordered keys, both cohorts, next refusals and complete admissions in
  hosted `whole-model-refusals`. Keep the current empty-assumption cases.
