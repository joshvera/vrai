# One checked model for constants, assumptions and temporal requests

**Completeness design for [#248](https://github.com/vrai-lang/vrai/issues/248)
at `abda14a1`.** [Binary search](../../spock/specs/binary_search.spock)
binds constants, assumes a bound is natural and requests termination under
weak fairness. No existing whole-model theorem retains all these requests
together. **150 of 264 models use at least two frames, including 47 using
all three.** Nine mixed models survive the proposed preliminary screens.

The claim ends at typed translation with exact request retention. It adds
no admissions yet. [#249](https://github.com/vrai-lang/vrai/issues/249)
still needs independent source evaluation, including the
[closed assumption observations](https://github.com/vrai-lang/vrai/blob/2804b178/docs/research/whole-assumptions-frame.md#preservation-and-verdicts),
init and step preservation, constant values, fairness and temporal behavior.
A typed false or faulting assumption stays in the model. This theorem
cannot establish that it holds. [Temporal obligations](https://github.com/vrai-lang/vrai/blob/8b8199ef/docs/research/temporal-obligations.md)
also require fair extensions and trigger witnesses before making those
claims about runs.

## From a recording check to one result

[Records.completeOfReadings](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean)
fixes assumptions and temporal outputs to empty. The
[constant proof](https://github.com/vrai-lang/vrai/blob/52d3b788/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantFrame.lean)
uses it. Even individual [temporal rules](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean#L182)
require `FromTemporal`, which excludes constants and assumptions. Intersecting
the frames would exclude the motivating model. Instead select once, derive
local witnesses and assemble once.

Proposed statements in `Whole.Records.Joint`. Fix the concrete checker
grammar `checked` for selection. Only assembly is parametric in `G`.

```lean
theorem select (hc : Check.checkModel g m true = .ok st) :
    (∃ j p uses, p.st = st ∧ Records.Valid (FromJoint j) g m p ∧
      Covered checked g m p j uses) ∨
    (∃ tag, FrameRefusal g m st tag)

theorem jointSound : Sound checked

theorem complete (rules : Sound G) (v : Records.Valid (FromJoint j) g m p)
    (h : Covered G g m p j uses) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧
      accept g m = .ok t ∧ t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      AtomDomains p.st j.ds ∧ ConstantReads p.st j.cs uses ∧
      RetainsJoint g p j t ∧ t.propErrs = [] ∧ t.ignored = []
```

Start with the original graph and model name. Invert the check to recover
`Check.checkModelInfo g m true false = .ok (info, st)`. Compute the source
inventory `j` and roots directly from the entry AST and the recording.
Check the frame conditions below on these roots before analyzing bodies.
Apply the extended [#440 checkedCases](https://github.com/vrai-lang/vrai/blob/ec6aa119/docs/research/whole-bodies.md)
to those roots, **before** requiring a layout or supplying `p.S`. On
success take the ordered record fields and layout from that derivation,
construct [Records.Input](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean)
and discharge `Valid` and `Covered`. On failure return the first witnessed
refusal below. Then `select` followed by `complete jointSound` yields
either the translated model above with `p.st = st` or a named refusal,
starting from **only** `hc`. Prove disjointness for `checked` and agreement
of the executable selector with both branches. A refusal describes our
proof boundary. A refused model can still translate.

## Source selection and refusal catalog

`FrameRefusal` is an indexed sum. Each constructor carries its offending
source location, the evidence in the middle column and success of all
earlier applicable tests. Use table order, then source position and syntax
preorder within a test. Apply `SiteConflict` before consuming any
resolution, including those reached only during body traversal. A check
rejection keeps its own diagnostic outside `select`.
Test unreachable branches by a contradiction from `hc` and a negative
component test. No default refusal, unsupported-proof tag, target syntax,
translation equation or verdict may appear in the selector.

| Tag | Source witness | Negative control |
| --- | --- | --- |
| Identity | Name unlisted, entry missing, multiple matches or wrong entry path, name, span or unit prefix | Remove the selected name from the graph inventory |
| Base | Selected item has a base | Inherit the fixture's actions |
| Spec | Model names a behavior spec | Take init and next from a spec |
| Context | Effects, handler pins, substitutions outside the plain context or altered checked entries | Select the effect-pinned token ring |
| Behavior | Missing explicit init or next | Use an assumptions-only model |
| Extra | Entry outside the binding and setting vocabulary below | Add `expect` or `refines` |
| Multiplicity | Two entries for one setting or binding key | Duplicate `deadlock`, ordinarily rejected by check |
| Form | Wrong outer form for a key, non-path in a path group or generic reference | Supply a bare weak call instead of a fairness list |
| FreeInit | Single-segment initializer with no declaration owner | Replace `Cell::start` by a free `init` returning Cell |
| State | Checked state lacks a matching owned record with the source field order | Use a variant as state |
| Inventory | Atom or uninitialized constant declarations and bindings fail the bijection, slots or label-index tests | Substitute a sibling's constant slot in the inventory test |
| SiteConflict | Disagreeing writes at an effective resolution key | Give two different recorded paths the same unit and span |
| IdentityAt | Reference outside the supported declaration scope or ambiguous source identity | Use an imported assumption with a qualified owner |
| Signature | Callable parameters or result disagree with the role | Put an Int function between Boolean constraints |
| Header | Callable matches but source receiver or explicit parameter shape differs | Use two explicit state parameters without a receiver |
| BoundRead | A recorded type bound reads a constant directly or through a called body | Use `type Window = 0..N;` with model-bound N |
| Value | A model binding lies outside the initial typed value grammar | Bind a set of integers instead of atom labels |
| Changes | Fairness has a named `changes:` argument | Add a view to weak fairness with no properties |
| Temporal | An occurrence violates the finite syntax, domain or budget rules below | Use `once` or a non-atom fairness binder |
| Body reason | A reached root satisfies a specific [closed #440 limit](https://github.com/vrai-lang/vrai/blob/ec6aa119/docs/research/whole-bodies.md#closed-limits) | Exhaust a body budget and keep the adjacent in-budget control |

`Body reason` embeds the indexed predicate and corresponding boundary
control for each #440 reason. Preserve its root, site and budget. Route
resolution collisions through `SiteConflict` throughout. A missing write
that the checker must produce, an inconsistent checker slot or a broken
lookup must be disproved under `hc`, never hidden as an ordinary refusal.
Negative component mutations test those obligations independently.

### Project each key independently

`j` retains every original entry and index. Its atom and model-constant
projections `ds, cs` preserve binding order, even when interleaved with
settings. Match all [atom declarations and tables](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
and [constant slots](https://github.com/vrai-lang/vrai/blob/52d3b788/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Constants.lean),
including unused ones. Keep distinct keys, type IDs, ordered labels,
uninitialized source items, values, units and checker types.

For **every** key require its entire indexed subsequence to equal the
corresponding required singleton or optional singleton. Require exact
reconstruction at the saved indices, including all spans. There is **no
relative order restriction** between different keys, even init and next.
Swapping settings while preserving each list is a positive control.
Reordering items changes the required output. Repeated items remain legal.

* `init` and `next` are required action paths. Optional `terminal` is
  one state path and `deadlock` a literal Boolean.
* `assumptions`, `constraints`, `invariants`, `step_constraints`,
  `step_properties` and `properties` accept one path or a sequence,
  including empty. Keep the raw form and normalize with `listOf` only
  for traversal. Recover `info.assumptions` as the exact ordered keys.
* Initially require a sequence for `fairness`, since `trFair` consumes the
  original expression and the list rule budgets each clause at 999.
  A bare weak call tests this remaining form limit. Do not silently wrap
  it, since the singleton-list shape also controls stability.

Use `p` for the body references and ordered normalized base groups.
Its sequence encodings are internal. Never assert `p.entries` equals the
source. Let `q k` be the raw value of the unique setting at k or none.
Prove `entriesIn st = .ok (st.model.entries,0)`, `stateless st = false`
and `setting st k = q k` for all keys by
[reverse lookup](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L209).
Derive `Readings`, both `Points`, the normalized reference lists and
absence of every other setting on this state. The frame never rechecks
a filtered model. Agreement under a permutation concerns the projected
lists and keys with the corresponding sites, not equality of spans.

### One context for all roots

Proposed types, with `Roots` indexed by the ordered occurrences in `j`.
Use `c` for the checked state type. Construct the context before layout.

```lean
structure Context (g : Graph) (m : String) (st : Check.St)
    (j : Inventory) (c : Check.Ty) where
  checked : Check.checkModel g m true = .ok st
  source : InlineIdentity g m st j
  plain : NamedLt.Plain st
  state : st.stateTy = some c
  split : IndexedSplit st.model.entries j
  domains : Atoms.Tables st j.ds
  slots : ∀ b ∈ j.cs, Constants.Slot st b
  roots : Roots g st j c
  sites : ∀ r ∈ roots.references, InstalledAt g st r ∧
    SignatureAt st c r.role r ∧ HeaderAt r.role r.decl
```

`FromJoint j` relates this context at `.def_ p.id` to the same `p.st`,
owned record, installed actions and exact base references. Derive lookup
from `split` after selection. Generalize constant `collect` and temporal
`RequestSound` to use these facts instead of demanding another complete
frame. `InstalledAt` checks unit, source header, qualified key, declaration
identity in `fnDefs` and resolution. Require unit zero and check each occurrence,
including steps, terminal and paths under modalities and binders.
Separate the one-segment assumption root from the owner-qualified
`Whole2.Ref` view of the other request paths. Keep the source declaration and path spans in both.
Project the original `Records.Valid` tests from the state roles. Require
the additional step, terminal and temporal roles directly in `FromJoint`.

| Role | HeaderAt | SignatureAt in st.callables |
| --- | --- | --- |
| Init | Action, no receiver or arguments | `.action [] c` |
| Next | Action, receiver or one named state slot | `.action [c] c` |
| State (constraint, invariant, terminal) | Function, receiver or one named state slot | `.fn [c] .bool` |
| Closed assumption | Root function, no receiver, arguments or generics | `.fn [] .bool` |
| Temporal state | Function, receiver only | `.fn [c] .bool` |
| Step (both settings and formulas) | Function, receiver and one explicit state | `.fn [c,c] .bool` |
| Formula | Function, no receiver or arguments | `.formula decl false 0` |
| Fair action | Action, receiver only | `.action [c] c` |
| Nullary helper at result t | Function, no receiver or arguments | `.fn [] t` |

Make [BooleanAt](https://github.com/vrai-lang/vrai/blob/ec6aa119/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L63)
the state instance of `SignatureAt`, shared by temporal state.
The constant walker uses the helper instance plus its recorded call-site
result and fresh-stack check. Closures check their actual binders and
captures. [Ordinary lowering](../../formal/Surface/Surface/Check/Model.lean#L1191)
can accept an Int result. Conversely a two-argument callable can omit
the receiver that [stepPredFn](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L320)
requires. Keep that header limit until translation supports both forms.
Free init is a selection limit of the owned `Ref` representation.

Use one `EffectiveResolution st mode unit span` for **every** observation,
including entry paths, binder and body reads, constants, helpers, bounds,
temporal syntax, fairness and the weak-next test. For ordinary reads the
owner is `none`. For an instance, choose `some key` exactly when the matching
`monoRes` cell exists, otherwise `none`. Require no `resClash` at that
owner, unit and path span before inspecting the corresponding table.
Use [#440's final history API](https://github.com/vrai-lang/vrai/blob/ec6aa119/formal/Surface/Surface/Check/Base.lean#L358)
when settled. Prove agreement with each translator lookup on covered
sites. No direct table lookup may bypass the collision check.
An absent
recording can use [the exact temporal spelling rule](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalSyntax.lean#L59)
only for named properties and their inner paths. Require successful
qualification and the same source and table identity. Test both an
instance override and a clash at the ordinary fallback.

## One induction for open and closed bodies

Proposed owner of `checkedBodySound` is [#440](https://github.com/vrai-lang/vrai/issues/440).
Until that handoff is confirmed, this design tracks the obligation under
#248. The composition lane owns the instances. Land one body induction
before the frame instances.

```lean
theorem checkedBodySound
    (d : CheckedBody st site mode src expected reads)
    (ctx : Realizes st site Φ Γ cx receiver expected τ)
    (fuel : Fits d n)
    (k : ContinuationOK mode Φ Γ cx τ F alg out) :
    ∃ w, BodyResult mode Φ Γ cx τ F alg out n src w ∧
      ReadsAt st d cx n reads
```

Quantify over arbitrary function and local environments, instance, unit,
active calls and constants, receiver binding, expected checker type and
its layout. `Realizes` relates each visible binding to its target variable
and carries freshness. `CheckedBody` is a checked source derivation within
the named limits. `Fits` counts actual costs including probes and nested
calls. For values the continuation condition is trivial. For actions
require the typed algebra and a continuation accepting every result of
type τ under every fresh extension, with a typed result in F there.
Use a mode-indexed witness type. `BodyResult` gives the corresponding
`trAt`, `trDest`, `trBlockAt`, `trA` or `trBlockA` equality at n, plus
the inferred-type case for unannotated expressions. `ReadsAt` proves
the read witnesses obtained from the source trace in that context.

Derive all four interfaces, then package them as `jointSound`.

1. For `Records.Sound` use #440's layout induction with the bound and
   value instances, top action continuations for init and next, and the
   state block instance under self for each test.
2. For `ClosedSound` use empty Γ, no receiver and a Boolean block at 1000.
3. For `RequestsSound` use arbitrary Γ extended by self or self and next,
   and actual captures for closures. Instantiate action continuations
   under fair binders. Build [formula trees](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalTrees.lean)
   and [clause intervals](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean)
   from the local results, including an inner derivation on empty domains.
4. For `ValuesSound` take the destination instance at k in the value unit
   with cleared locals and self and the active key pushed. Derive
   `trPath (k+1)` at the original site with that same typed value. Keep
   the current Boolean, integer, atom, atom-set and binding-reference
   grammar until the general value instance discharges more cases.

`Covered` combines exactly these source derivations on the selected roots.
Use the [temporal syntax](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalSyntax.lean#L99)
at 400 for formulas and 999 per fair clause. Keep simple atom domains,
literal range domains for formulas, the listed modal and Boolean forms,
and weak or strong fair actions or closures. Reject `changes:` even when
there are no properties. `BoundRead` is limited to recorded type bounds
that read constants, including initialized constants and transitive calls.
Literal bounds stay eligible. Derive the actual [trBound](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L648)
term with its defining unit and exclusive flag for supported bounds.

### One deterministic read inventory

Use binding order for the closed check of every binding, followed by
layout in field order, init, next and then all remaining request occurrences
in original entry and list order. Inside each root traverse in syntax
preorder, expanding a callee or constant at the use. Track the model,
entry, item, nested path, instance, binder and actual budget. Visit a
binder body once under its extended environment, separately indexing
its output instances. Preserve repeated calls and requests. Ignore
same-spelled locals. Include terminal, step constraints, domains and
generated checks. Derive earlier per-frame inventories by indexed
projection and their specified traversal order, never by deduplication.

Define the source traversal independently as a partial function `trace`
with deterministic rule priority and fuel. Prove `Covered.trace_eq` by
induction on coverage, including the binder, shadowing and call cases.

```lean
theorem uses_unique (a : Covered checked g m p j xs)
    (b : Covered checked g m p j ys) : xs = ys
```

Both lists equal the successful trace. Require the same property of
selection indices and resolved identities before comparing two selections.
Changing entry order may change this trace even if the per-key terms agree.

## Exact retention and auxiliary filters

Define `RetainsJoint` independently of the grammar. Bind a single set of
typed witnesses and require equality to the entire resulting `TFull`.
Follow [trModel](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L401)
and [trFull](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L150).

* Use [Built and assemble](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelAssembly.lean)
  once for behavior, ordered closed assumptions, `First`, `Later`, generated
  type check, invariants, fairness, constraints, step constraints, step
  properties, terminal and deadlock. Retain the corresponding names,
  state identity, configuration and `assumptionsOnly = false`. Deadlock
  defaults to true. The checker rejects terminal with deadlock off.
* Prepend the generated invariant and `typesName` exactly when present.
  Keep the full user lists. Since inductive and rankings are absent,
  `inductiveInv = some gen.toList` and `rankings = .ok []`.
* Derive `trFair` at 1000 in the behavior unit. Concatenate the ordered
  intervals with their strengths and binder indices, including empty
  intervals. Prove success again for `fairOk`. An empty `fairOf` alone
  could mask failure. Derive [Goals](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalAssembly.lean#L34)
  in occurrence order, `propsOf = (goals,[])` and `ignoredOf = []`.

Prove the following projection lemma with **source-defined** eligibility.
`stableItems` selects direct `eventually(always(q))` with q a state
predicate path. `leadItems` selects direct `leads_to(q,r)` with both
arguments state predicate paths. Index each by its original occurrence.
Keep a path only when its selected header and signature establish the
state role. A nested modality, step path or closure may translate as a
goal without satisfying the direct state-path filter.

```lean
theorem Goals.filters (h : Goals g p refs goals) (v : JointSites g p j refs)
    (f : FairExpansion g p j.fair fs) :
    AlignedStabs p (if stableGate j then stableItems refs else []) (stabsOf p j) ∧
    AlignedLeads p (leadItems refs) (leadsOf p j)
```

Here the right lists are the actual two `trFull` filters. Alignment is
pointwise with equal lengths, names and typed state terms. Prove it by
induction on `Goals`. Invert each direct tree, use its site to discharge
`propBody` and `refName`, and reuse the state leaf equation under empty Γ
for each `statePred`. For excluded shapes invert `callArgs`, `refPath` or
the step header to show the filter misses. Thus no **eligible** occurrence
can disappear through `toOption`. In particular two equal goal references
yield two entries when enabled. The full goal list always remains intact.

`stableGate` requires exactly one weakly fair path resolving to next,
empty constraints, step constraints and step properties, and absent
terminal. Leads requires fairness success, which follows from `f`.
Assumptions, invariants and deadlock alone suppress neither list.
On the domains shared with earlier frames prove agreement by uniqueness
of `trFull` and the indexed projections.

## Census and likely yield

[whole-model-graphs](../../formal/Pipeline/justfile#L141) yielded 153 graphs
matching all 264 [inventory](../../research/translation-gaps/inventory.jsonl)
pairs by entry path and model. C counts a model binding, A the assumptions
key, T any of properties, fairness or step properties. Presence counts
even for an empty list. Atoms and checker-wide bodies are shared facilities.

| Exact combination | Effective | Inline | Original keys, any order | Revised keys, any order |
| --- | ---: | ---: | ---: | ---: |
| None | 36 | 25 | 14 | 15 |
| C | 27 | 20 | 11 | 12 |
| A | 4 | 1 | 1 | 1 |
| T | 47 | 12 | 9 | 11 |
| C + A | 43 | 35 | 26 | 26 |
| C + T | 58 | 25 | 21 | 22 |
| A + T | 2 | 2 | 1 | 2 |
| C + A + T | 47 | 40 | 32 | 32 |
| **At least two** | **150** | **102** | **80** | **82** |
| Total | 264 | 160 | 115 | 121 |

Effective uses checked entries after base overrides and expands a spec
in place. The independent source reconstruction agreed with `Front.run`
and `Check.findSpec` on all 264 sequences after effect pin resolution.
Direct entries alone give 138 overlaps. Including atoms as a fourth bit
gives 194 effective overlaps.

Inline starts from source, excludes bases and specs and requires one
init and one next. Its **120** C rows include
[token_ring.bag](../../spock/examples/effects/token_ring.spock), where a
handler type pin precedes the constant. The [119-row census](https://github.com/vrai-lang/vrai/blob/52d3b788/formal/Pipeline/scripts/WholeConstantsTest.lean#L167)
requires the first extra entry after skipping atoms to be a constant.
That accounts for the single difference. The pin remains outside scope.

Removing the order test recovers **69 → 80** mixed rows on the original
key set. It also restores [crdt.mc](../../spock/specs/crdt.spock) at the
key screen. That model has T alone and still fails temporal syntax at the
nested formula call. Adding terminal and step constraints yields 82 mixed
rows, adding `sequence_window.wrap_safe` and `tcp.two_peers`. The other four
new rows include `snapshot_order.two_views` and `tide_ferry.recurring_windows`.

### What survived the next screens?

| Mixed cohort | After bounds | After values | After temporal syntax |
| --- | ---: | ---: | ---: |
| Original order and blanket bounds check | 21 | 10 | 5 |
| Original keys, any order and constant-reading bounds check | 26 | 14 | 7 |
| Revised keys and bounds check | 28 | 16 | 9 |

I replayed the [typed binding screen](https://github.com/vrai-lang/vrai/blob/52d3b788/formal/Pipeline/scripts/WholeConstantsTest.lean#L44)
on every model binding and the temporal `property`, `edge` and `clause`
screens on the same recording, including step constraints as edges.
For bounds I matched recorded constant paths inside each bound's unit
and span. Of the 82, 54 had such reads, including five with initialized
constants. No bound had a recorded function call requiring expansion in
this screen. Of the 28 left, 27 had no bounds and one had literal bounds.
The proof must follow actual derivations. Span containment is only a
census approximation.

The **five** from the original 21 are `seat_reservations.first_booking_wins`,
`consensus.live`, `majority.three_values`, `span_tree_test.four_nodes` and
`two_phase_btm.three_rms`. The two additional order recoveries are
`history_idioms.clean` and `inner_sequential.mc`. With the two new key
cases that makes nine, including two triples. All nine have record states
and inventory translations with no ignored requests. None fits the
constant fixture's single Int field shape. Treat nine as a planning
estimate pending declaration, header, collision, layout and #440 body
checks. No positive lower bound follows from these observations.

### Do range binders populate boundExprs?

An [expression range](../../formal/Surface/Surface/Check/Expr.lean#L896)
checks both endpoints as integers. A recording probe with
`all i in 0..N` wrote **zero** bounds. A [range type](../../formal/Surface/Surface/Check/Expr.lean#L302)
calls [boundConstAt](../../formal/Surface/Surface/Check/Expr.lean#L550)
for both endpoints, keeping the first entry at a canonical key. A typed
binder over `Window = 0..N` had keys `0` and `(N - 1)`. With `0..3` the
keys were `0` and `2`. These writes belong to type checking, including
alias definition. The first expression still has an ordinary read of N.

## Implementation acceptance tests

A scratch recording check accepted this mixed input and preserved
`[good, other, good]`, both invariant occurrences and the step request.
The following output obligations remain to be proved.

```spock
type Peer;
const N: Int;
fn good() -> Bool { N == 1 }
fn other() -> Bool { N == 2 }
struct Cell { value: Int }
impl Cell {
    action start() -> Cell { Cell { value: N } }
    action keep(self) -> Cell { self }
    fn ok(self) -> Bool { self.value == N }
    fn bad(self) -> Int { self.value }
    fn edge(self, t: Cell) -> Bool { t.value == N }
    fn goal() -> Temporal { eventually(always(Cell::ok)) }
    fn live() -> Temporal { leads_to(Cell::ok, Cell::ok) }
}
model joint {
    type Peer = {a, b};
    init = Cell::start;
    const N = 1;
    next = Cell::keep;
    properties = [Cell::goal, Cell::live, Cell::goal];
    assumptions = [good, other, good];
    constraints = [Cell::ok];
    fairness = [weakly_fair(Cell::keep)];
    invariants = [Cell::ok, Cell::ok];
    deadlock = false;
    step_properties = [Cell::edge];
}
```

* Prove joint coverage and retention with three assumptions, one weak
  action, three goals, one edge, no stability entries, one leads pair and
  deadlock off. In a second checked input change N to 2 and remove
  constraints and step properties. Expect two stability entries and the
  same leads count. Check the changed reads, including inside assumptions.
* Replacing constraints with `[Cell::ok, Cell::bad, Cell::ok]` passed the
  recording check with results Bool, Int, Bool. Require signature refusal
  at index one. Repeat for invariants and a two-state Int predicate.
* A second recording probe accepted a permutation moving invariants
  before next and init after fairness, with singleton constraints, step
  constraints and step properties, plus terminal and default deadlock.
  Prove exact singleton normalization and check each stability gate in
  isolation. The free-init and receiver-free step controls also passed
  ordinary checking. Their frame refusals remain proof obligations.
* Refute a missing mandatory resolution, duplicate key, stale binding,
  dropped item, swapped goals, erased generated invariant on a fixture
  that generates one, and masked fairness failure. Contrast an empty
  successful expansion with a failed one. Swap whole groups as a positive
  control, and exercise a shadowed constant at a repeated request.

## Landing order

1. Settle #440's effective resolution history and shared body theorem.
   Prove the context, signature and header interface against that revision.
2. Prove indexed selection, refusal disjointness and the read trace.
   Reuse [constants](https://github.com/vrai-lang/vrai/tree/52d3b788/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records),
   [assumptions](https://github.com/vrai-lang/vrai/blob/2804b178/docs/research/whole-assumptions-frame.md)
   and [temporal](https://github.com/vrai-lang/vrai/tree/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records)
   local rules on this context. Keep the individual theorems.
3. Derive the four soundness instances, `Goals.filters`, joint assembly
   and `select` with #440's cases. Exercise the mixed fixture, refusal
   controls and absence specializations. Pin the census in the hosted
   whole-model checks and include the new public statements in the
   axiom audit before reporting admissions.
