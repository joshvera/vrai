# One checked model for constants, assumptions and temporal requests

**Completeness design for [#248](https://github.com/vrai-lang/vrai/issues/248)
at `dfa876d3`.** [Majority](../../spock/specs/majority.spock) binds a
constant, assumes a bound is natural and requests fairness. The existing
frames cannot yet retain all three together. **150 of 264 models use at
least two frames, including 47 using all three.** Nine mixed models,
including `majority.three_values`, survive the preliminary screens.

[Binary search](../../spock/specs/binary_search.spock) illustrates the
longer-term goal only. Its integer set `VALUES` fails `Value`. Its
termination property also needs the one-state closure case below.
It is outside the nine.

The claim ends at typed translation with exact request retention. It adds
no admissions yet. [#249](https://github.com/vrai-lang/vrai/issues/249)
still needs independent source evaluation, including the
[closed assumption observations](https://github.com/vrai-lang/vrai/blob/c9346128/docs/research/whole-assumptions-frame.md#preservation-and-verdicts),
init and step preservation, constant values, fairness and temporal behavior.
A typed false or faulting assumption stays in the model. This theorem
cannot establish that it holds. [Temporal obligations](https://github.com/vrai-lang/vrai/blob/8b8199ef/docs/research/temporal-obligations.md)
also require fair extensions and trigger witnesses before making those
claims about runs.

## From a recording check to one result

[Records.completeOfReadings](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean)
fixes assumptions and temporal outputs to empty. The
[constant proof](https://github.com/vrai-lang/vrai/blob/50577a2e/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantFrame.lean)
uses it. Even individual [temporal rules](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean#L182)
require `FromTemporal`, which excludes constants and assumptions. Intersecting
the frames would exclude the motivating model. Instead select once, derive
local witnesses and assemble once.

These are proposed statements in `Whole.Records.Joint`. The checker
grammar `checked` is fixed for selection. Only assembly is parametric
in `G`. **Total selection depends on two open exhaustiveness proofs.**
The [#440 controls](https://github.com/vrai-lang/vrai/blob/f3201fe1/docs/research/whole-bodies.md#L252)
sample limits and cannot discharge either one.

```lean
-- The proof applies base to the projected roots and extra to the added
-- roots. Neither proof indexes the resulting witnesses or refusal.
theorem select (base : BaseCases) (extra : ExtendedCases)
    (hc : Check.checkModel g m true = .ok st) :
    (∃ j p (uses : List Use), p.st = st ∧ Records.Valid (FromJoint j) g m p ∧
      JointCovered checked g m p j uses) ∨
    (∃ tag, FrameRefusal g m st tag)

theorem jointSound (body : OpenBodySound) : JointSound checked

theorem complete (rules : JointSound G) (v : Records.Valid (FromJoint j) g m p)
    (h : JointCovered G g m p j uses) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧
      accept g m = .ok t ∧ t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      AtomDomains p.st j.ds ∧ RealizesUses p.st j.cs uses t ∧
      RetainsJoint g p j t ∧ t.propErrs = [] ∧ t.ignored = []
```

`BaseCases` is [#440's checkedCases](https://github.com/vrai-lang/vrai/blob/f3201fe1/docs/research/whole-bodies.md#L18)
for the projected state, actions and tests, with its root-selection bridge.
`ExtendedCases` gives the same exhaustive, disjoint split for each added
root in the table below. Both quantify over all checked inputs and return
a source derivation or a specific limit with a site. They are uniform
lemmas to prove, never per-model premises supplied by a user.
`OpenBodySound` is the independent translation theorem below, including
the layout instance. It cannot supply missing cases.

Invert `hc` to recover `Check.checkModelInfo g m true false = .ok (info, st)`.
Build the inventory and roots before inferring layout. Derive the base
selection equation for #440 on the same checker state. Extend its root
selector if it currently excludes extra keys. Apply both cases lemmas
to construct [Records.Input](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean)
and the ordered witnesses, or report the first source refusal.
Prove disjointness and agreement with the executable selector. Only
after closing these global obligations may we specialize `select` and
`complete (jointSound body)` to obtain the dichotomy from `hc` alone.
Refusal describes a proof boundary. A refused model can still translate.

## Source selection and refusal catalog

`FrameRefusal` is an indexed sum with an offending location, the middle
column's evidence and success of earlier tests. Use table order, then
source position and syntax preorder. The conflict test uses its own
fixed reachability relation, defined below. Exclude translation results,
target terms, verdicts and catch-all reasons from selection.

**Checker errors stay outside this sum.** Successful checking supplies
an [entry file](../../formal/Surface/Surface/Check/Model.lean#L1344),
a [unique selected model in the resolved file](../../formal/Surface/Surface/Check/Model.lean#L86-L95)
and [distinct keys within each model](../../formal/Surface/Surface/Check/Model.lean#L110-L116).
Prove these by inversion. Missing entry, duplicate resolved model name
and duplicate `deadlock` are checker-negative controls. Repeated references
inside a list are legal. The original AST can differ from the resolved
file and `g.models` is separate metadata, so retain the source checks.

| Tag | Source witness | Negative control |
| --- | --- | --- |
| Identity | Name unlisted or original entry path differs from the graph entry | Remove the selected name from the graph inventory |
| Base | Selected item has a base | Inherit the fixture's actions |
| Spec | Model names a behavior spec | Take init and next from a spec |
| Context | Effects, pins, non-plain substitution or original model identity, prefix or entries differ after resolution | Select the effect-pinned token ring |
| Behavior | Missing explicit init or next | Use an assumptions-only model |
| Extra | Entry outside the binding and setting vocabulary below | Add `expect` or `refines` |
| Form | Wrong outer form for a key, non-path in a path group or generic reference | Supply a bare weak call instead of a fairness list |
| FreeInit | Single-segment initializer with no declaration owner | Replace `Cell::start` by a free `init` returning Cell |
| State | Checked state lacks a matching owned record with the source field order | Use a variant as state |
| Inventory | Atom or uninitialized constant declarations and bindings fail the bijection, slots or label-index tests | Substitute a sibling's constant slot in the inventory test |
| SiteConflict | Disagreeing writes at a reachable effective resolution key | Give two different recorded paths the same unit and span |
| IdentityAt | Reference outside the supported declaration scope or ambiguous source identity | Use an imported assumption with a qualified owner |
| Signature | Callable parameters or result disagree with the role | Put an Int function between Boolean constraints |
| Header | Callable matches but source receiver or explicit parameter shape differs | Use two explicit state parameters without a receiver |
| BoundRead | A recorded type bound reads a constant directly or through a called body | Use `type Window = 0..N;` with model-bound N |
| Value | A model binding lies outside the initial typed value grammar | Bind a set of integers instead of atom labels |
| Changes | Fairness has a named `changes:` argument | Add a view to weak fairness with no properties |
| Temporal | An occurrence violates the finite syntax, domain or budget rules below | Use `once` or a non-atom fairness binder |
| Body origin reason | A reached root satisfies a specific [closed #440 limit](https://github.com/vrai-lang/vrai/blob/f3201fe1/docs/research/whole-bodies.md#closed-limits) | Exhaust a body budget and keep the adjacent in-budget control |

### Which premise can fail?

Each row maps the positive conjuncts to their possible refusals.
A mandatory checker observation missing after the preceding checks is a
proof defect to rule out by inversion. The sibling-slot mutation tests
the inventory predicate in isolation. It cannot substitute for that proof.

| Positive conjunct | Failure partition |
| --- | --- |
| `Valid.checked`, `entry`, `p.st = st` | Supplied by `hc` and construction, no refusal |
| `Valid.frameEvidence` identity, inline selection, `plain` | Identity, Base, Spec, Context, Behavior |
| Frame indexed split, key forms and binding tables | Extra, Form, Inventory, Value |
| `Valid.source`, `owner`, `names`, `state`, `slot`, `home` | FreeInit or State for source shape, checker coherence by inversion |
| `Valid.init`, `next`, `installed` and all frame sites | SiteConflict, IdentityAt, Signature, Header |
| `JointCovered` layout, actions and tests (`Records.Covered`) | BoundRead or Body base reason |
| Bound definitions, nested constants and helpers | BoundRead or Body constantHelper reason |
| Assumption blocks | Body assumption reason |
| Formula trees, step and terminal requests, fairness clauses | Changes, Temporal or Body temporalLeaf, closure or fairness reason |
| Exact ordered trace and root alignment | Construct from successful derivations, no independent refusal |

A reachable conflict takes precedence over all subsequent tests, including
body limits. The body extension adds exactly five origin tags to
`Body base reason`. Each wraps the same [finite reason type](https://github.com/vrai-lang/vrai/blob/f3201fe1/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L10)
except `siteConflict`, which always has its own earlier test.
The new tags distinguish **where** a limit arose. They introduce no
generic unsupported-body case. For each origin prove that every checked
branch either constructs its judgment or exhibits the indexed source
predicate, and prove impossible combinations unreachable. Keep #440's
boundary controls and add the following paired tests.

| Added origin | Derivation to cover at that site | Limit control, with the adjacent supported case |
| --- | --- | --- |
| `assumption` | Closed Boolean function block | `bodyFuel` on a long let chain, shorten by one at the boundary |
| `constantHelper` | Binding expansion or helper in its declaration context | `constantCycle` on re-entry to an active key, then a literal leaf |
| `temporalLeaf` | Named state or step block, including terminal and step constraints | `bodyFuel` inside a state path under a binder, then one fewer let |
| `closure` | Captured one- or two-state expression or fair closure | `bodyFuel` inside the extended environment, then one fewer let |
| `fairness` | Fair domain, receiver action or inline action expansion | `actionCycle` on an active action, then a nonrecursive action |

Use the innermost applicable origin. A fair closure enters `closure`
and a helper call inside it enters `constantHelper`. For cycles, test
the active-key predicate directly if checking rejects the source first.
A new uncovered checker branch blocks exhaustiveness until it has a
rule or a separately reviewed source limit and control.

### Conflict reachability before signature and body tests

Compute `Reach` as a least fixed point over the finite recording and
source graph after the structural split. Seed every raw request and
binding, state field type and recorded bound. Visit all syntactic children
in source order, including both branches and bodies under empty binders.
Include each resolution query **before** following its edge. Follow
unambiguous recorded declaration, constant and instance edges, including
the permitted unrecorded temporal spelling when uniquely qualified.
At a clashing key keep the site and stop that edge. At an unresolved
edge continue with siblings. Memoize by declaration site, unit, instance
and lookup mode. Use a FIFO worklist, keeping the first discovery path.
Seed entries by original index, then fields by declaration order and
bounds by unit, span and canonical key. Break child ties by syntax index.
Never use hash-table iteration order.

This walk never consults signature, header, value, syntax eligibility,
translation fuel, `JointCovered` or which later test would win. Choose the
first clashing query in deterministic discovery order. Prove every lookup
on a successful traversal lies in `Reach`. Test a clash under an Int
predicate and a later invalid temporal operator together, then repair
only the operator. The same conflict must win both times. A clash in
an unrelated declaration with no incoming path must have no effect.

### Project each key independently

`j` retains every original entry and index. Its atom and model-constant
projections `ds, cs` preserve binding order, even when interleaved with
settings. Match all [atom declarations and tables](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
and [constant slots](https://github.com/vrai-lang/vrai/blob/50577a2e/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Constants.lean),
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
* A fairness sequence is a **proof-budget choice**. [trFairIn](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L145)
  can translate a bare weak call at 1000. The sequence consumes one
  unit before each clause, so the current interval proof starts at 999.
  Keep bare calls under Form until the 1000 case has its own proof.
  Wrapping the source would also change the singleton-list stability test.

Use `p` for the body references and ordered normalized base groups.
Its sequence encodings are internal. Never assert `p.entries` equals the
source. Let `q k` be the raw value of the unique setting at k or none.
Prove `entriesIn st = .ok (st.model.entries,0)`, `stateless st = false`
and `setting st k = q k` for all keys by
[reverse lookup](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L209).
Derive `Readings`, both `Points`, the normalized reference lists and
absence of every other setting on this state. The frame never rechecks
a filtered model. Agreement under a permutation concerns the projected
lists and keys at corresponding sites. Their spans may differ.

### One context for all roots

Use the following source objects before computing layout.

* `Inventory` stores the original model entries with zero-based indices,
  `ds : List Atoms.Binding`, `cs : List Constants.Binding` and each
  setting's indexed raw entries. Its `fair : Option Records.FairList`
  records the optional fairness sequence. `IndexedSplit` relates these
  fields to the source, including the exact sequence and its span.
* `Position` stores the entry index, item index within the request
  (zero for a singleton) and a list of child indices from that item.
  All indices start at zero. The item itself has the empty child path.
* `InlineIdentity g m st j` fixes the entry file at `g.entry`, membership
  in `g.models`, unique original unbased item with no spec, unit zero and
  empty prefix, the same checked name and span and equality of the full
  original, indexed and checked entry lists after erasing indices.
* `IndexedSplit es j` equates every projection to the matching subsequence
  of `es.zipIdx`, checks the cardinalities and payloads above and requires
  disjoint positions covering exactly `0 .. es.length`. Sorting the
  union by position and erasing positions recovers `es` with spans.
* `Roots g st j c` is the source record at checked type c, both actions,
  all binding and bound roots, and one root per request occurrence in
  `j`, with children at their syntax paths for clauses, binders, closures
  and formula leaves. Its construction equates each list to the full
  traversal of that projection. No caller may supply a subset.
* `roots.references : List RequestRef` lists the action and predicate
  paths in the settings, assumptions, named properties and named paths
  inside formulas and fairness clauses, in occurrence order. Descend
  under binders. Binders, closures and body calls have no request role.
  `AssumptionRef` stores the lone identifier, path and value spans,
  key, unit and root function declaration.
  It has no owner. Define `decl`, `key` and `unit` by cases.

```lean
inductive OwnedRole
  | init | next | state | temporalState | step | formula | fairAction

inductive Role
  | owned (role : OwnedRole)
  | assumption

inductive RequestRef
  | owned (pos : Position) (role : OwnedRole) (ref : Whole2.Ref)
  | assumption (pos : Position) (ref : AssumptionRef)

def RequestRef.role : RequestRef → Role
  | .owned _ r _ => .owned r
  | .assumption .. => .assumption

structure Context (g : Graph) (m : String) (st : Check.St)
    (j : Inventory) (c : Check.Ty) where
  checked : Check.checkModel g m true = .ok st
  source : InlineIdentity g m st j
  plain : NamedLt.Plain st
  state : st.stateTy = some c
  split : IndexedSplit st.model.entries j
  clear : ∀ q ∈ Reach g st j, NoClash st q
  domains : Atoms.Tables st j.ds
  slots : ∀ b ∈ j.cs, Constants.Slot st b
  roots : Roots g st j c
  sites : ∀ r ∈ roots.references, InstalledAt g st r ∧
    SignatureAt st c r.role r ∧ HeaderAt r.role r.decl
```

`FromJoint j` ties this context at `.def_ p.id` to `p.st`, the owned
record and exactly the normalized actions and predicate lists of p.
Generalize constant `collect` and temporal `RequestSound` to these facts.
`InstalledAt` requires the unit-zero source declaration, effective
resolution and identical `fnDefs` pair. For owned references require
owner and member identity. For assumptions require the unique top-level
function whose name, path identifier and recorded key agree.
Project the `Records.Valid` fields for base actions and predicates.
Require the additional sites directly in the context.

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

Make [BooleanAt](https://github.com/vrai-lang/vrai/blob/f3201fe1/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L63)
the state instance of `SignatureAt`, shared by temporal state.
The constant walker checks each nullary helper at its call site. Require
no receiver or arguments, `.fn [] t` for the recorded result t and a
fresh stack entry. Closures check their actual binders and
captures. [Ordinary lowering](../../formal/Surface/Surface/Check/Model.lean#L1192-L1201)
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
Use [#440's history API](https://github.com/vrai-lang/vrai/blob/f3201fe1/formal/Surface/Surface/Check/Base.lean#L358)
at the pinned revision. Prove agreement with each translator lookup on covered
sites. No direct table lookup may bypass the collision check.
An absent recording can use [the exact temporal spelling rule](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalSyntax.lean#L59)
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

If #440 supplies only closed `Records.Sound`, #248 owns the generalization.
Budget **three proof milestones**. First generalize the environment and
receiver lemmas and derive the value, destination and closed-block cases.
Then generalize the step induction and continuations, including nested
binders, calls and read traces. Finally derive the four interfaces and
rerun the old and mixed controls. Plan for a checker-wide refactor across
[#440's 47 judgments and 37 expression forms](https://github.com/vrai-lang/vrai/blob/f3201fe1/docs/research/whole-body-rules.md#L45).
These counts describe overlapping review scope. Weakening closed terms
alone cannot account for captured variables. First exercise a captured
state predicate and a fair action under a fresh binder. Reuse the same induction to recover
the old closed interface. Keep mixed admission blocked until it works.

`JointSound G` packages four uniform interfaces. Derive them for
`checked` from the shared theorem and layout proof in `jointSound`.

1. For `Records.Sound` use #440's layout induction with the bound and
   value instances, top action continuations for init and next, and the
   state block instance under self for each test.
2. For `ClosedSound` use empty Γ, no receiver and a Boolean block at 1000.
3. For `RequestsSound` use arbitrary Γ extended by self or self and next,
   and actual captures for closures. Instantiate action continuations
   under fair binders. Build [formula trees](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalTrees.lean)
   and [clause intervals](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean)
   from the local results, including an inner derivation on empty domains.
4. For `ValuesSound` take the destination instance at k in the value unit
   with cleared locals and self and the active key pushed. Derive
   `trPath (k+1)` at the original site with that same typed value. Keep
   the current Boolean, integer, atom, atom-set and binding-reference
   grammar until the general value instance discharges more cases.

`JointCovered` combines exactly these source derivations on the selected
roots and fixes their ordered trace. It contains `Records.Covered` for
the base projection.
Use the [temporal syntax](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalSyntax.lean#L101)
at 400 for formulas and 999 per fair clause. Keep simple atom domains,
literal range domains for formulas, the listed modal and Boolean forms,
and weak or strong fair actions or closures. Reject `changes:` even when
there are no properties. `BoundRead` is limited to recorded type bounds
that read constants, including initialized constants and transitive calls.
Literal bounds stay eligible. Derive the actual [trBound](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L648)
term with its defining unit and exclusive flag for supported bounds.

### One deterministic read inventory

`Use` is a source occurrence with model, root position, item index,
nested path, unit, span, effective instance, binder stack, remaining
budget and a tagged payload. Payloads are binding checks, constant reads,
calls, predicate or formula references, binder domains and fair clauses.
Preserve each resolution key and declaration site. A model-bound read
also records the binding index. An initialized constant has no such index.
No target term occurs in this type.

Define `trace g m st j : Except Problem (List Use)` by the following
equations on checked source syntax. Read the indexed original entries
and recording directly. Never take a coverage proof as an argument.

1. Concatenate the closed check for each binding in binding order, layout
   and generated checks in field order, init, next and then every other
   request in entry and list order. Include step constraints and terminal.
   Start each at the budget of its selected rule.
2. At a node emit its event if any, then concatenate child traces in
   syntax order. A local path emits no constant read. A reference emits
   the selected site and descends into its declaration at the use.
   For calls evaluate argument traces before entering the callee.
   Push the active key and actual context on entry and restore on return.
   Recursive references to an already bound pure function emit the call
   without unfolding it again.
3. At a binder trace the domain and visit the body once in the extended
   environment, even for an empty enumeration. Index output instances
   separately. Repeated calls and requests give repeated events.
4. Follow the checked branch priority and child costs in the
   [body rules](https://github.com/vrai-lang/vrai/blob/f3201fe1/docs/research/whole-body-rules.md).
   Decrease the local budget on expansion edges and the syntax or list
   remainder within a budget. Stop at the first concrete problem in this
   walk. Refusal priority is defined by selection, independently of this
   walk. In particular `Reach` never calls `trace`.

`RealizesUses st cs uses t` requires the corresponding typed evidence
for every event and, for the model-bound subsequence, an existential
list of [Constants.Site](https://github.com/vrai-lang/vrai/blob/50577a2e/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantValues.lean#L33)
aligned one-to-one in order by binding, context, span and fuel, satisfying
`ConstantReads st cs sites`. The other events align with the body, site,
domain and clause witnesses from the **same** assembly of t. Derive earlier
frame inventories by indexed projection in their specified order.

```lean
theorem JointCovered.trace_eq (h : JointCovered checked g m p j xs) :
    trace g m p.st j = .ok xs

theorem uses_unique (a : JointCovered checked g m p j xs)
    (b : JointCovered checked g m p j ys) : xs = ys
```

Induct on the derivations for the first lemma and use injectivity of
`.ok` for the second. Prove selection indices and resolved identities
unique before comparing two selections. Permuting settings can change
this trace even when each per-key list agrees.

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
  could mask failure. Derive [Goals](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalAssembly.lean#L33)
  in occurrence order, `propsOf = (goals,[])` and `ignoredOf = []`.

`JointSites g p j refs` means that the context for the selected model
in j has state `p.st`, projects to p, and its ordered property references
are exactly refs. It includes the `InstalledAt`, `SignatureAt` and
`HeaderAt` evidence for every inner path, with each property's original
index. Use the existing [FairExpansion](https://github.com/vrai-lang/vrai/blob/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean#L120-L135).
Absence yields only the empty group. Presence requires one `Clause`
witness at 999 per source clause under `fairCx p` and the self environment.
The result is the ordered flattening of those groups. Keep empty groups
in the interval witnesses.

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

The original census at `abda14a1` still applies at `dfa876d3`. The Spock
tree, Surface checker, Pipeline front end and inventory are unchanged.
The pinned constants revision only adjusted fixture setup in the screen
file. The value predicate and temporal syntax used below are unchanged.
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
handler type pin precedes the constant. The [119-row census](https://github.com/vrai-lang/vrai/blob/50577a2e/formal/Pipeline/scripts/WholeConstantsTest.lean#L174)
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

I replayed the [typed binding screen](https://github.com/vrai-lang/vrai/blob/50577a2e/formal/Pipeline/scripts/WholeConstantsTest.lean#L56)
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
`history_idioms.clean` and `inner_sequential.mc`. Terminal adds
`sequence_window.wrap_safe` and step constraints add `tcp.two_peers`.
That makes nine, including two triples. All nine have record states
and inventory translations with no ignored requests. None fits the
constant fixture's single Int field shape. Treat nine as a planning
estimate pending declaration, header, collision, layout and #440 body
checks. No positive lower bound follows from these observations.

### Do range binders populate boundExprs?

An [expression range](../../formal/Surface/Surface/Check/Expr.lean#L896)
checks both endpoints as integers. A recording probe with
`all i in 0..N` wrote **zero** bounds. A [range type](../../formal/Surface/Surface/Check/Expr.lean#L302)
calls [boundConstAt](../../formal/Surface/Surface/Check/Expr.lean#L509)
for both endpoints, keeping the first entry at a canonical key. A typed
binder over `Window = 0..N` had keys `0` and `(N - 1)`. With `0..3` the
keys were `0` and `2`. These writes belong to type checking, including
alias definition. The first expression still has an ordinary read of N.

### Overlap with existing proofs

[TideFerry.admitRecurring](../../formal/Pipeline/Pipeline/Surface/Tr/TideFerry/Model.lean#L130)
already retains `tide_ferry.recurring_windows` with a terminal predicate,
weak turn, strong sail and one eventuality.
[LiveClock.admitLive](../../formal/Pipeline/Pipeline/Surface/Tr/LiveClock/Model.lean#L127)
already retains `hour_clock.live` with weak next, `always_tick` and
`all_times` under a range binder with a captured variable.
Both use their own recording check and `Reads` facts. Both are T-only
and contribute zero to the nine mixed candidates. On inputs satisfying
both sets of premises, require equality of the retained results by
functionality of `trFull`. Keep the existing proofs and their negative
controls. Count each model once.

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

### Translation-rule mutations

Require [#375](https://github.com/vrai-lang/vrai/issues/375) to **kill**
a non-equivalent mutant of each new executable translation rule. Register
the sites in the [mutation inventory](../../ci/rule_sites.py) and extend
the differential observation if a field is invisible. Cover a wrong
constant slot, dropped or reordered assumption, weak/strong swap, lost
step constraint or terminal, changed captured variable and an incorrect
stability or leads gate. Include the mixed fixture and the two overlapping
models. Require passing clean controls, then a first differing model,
request and output for each mutant in the hosted
[experimental-rule-mutation](../../justfile#L28) reports. Compilation
failure, timeout or an expected survivor cannot count as a kill. Pure
proof changes get the refusal and retention controls above. A proof
failure alone supplies no differential witness.

## Landing order

1. Settle #440's effective resolution history and shared body theorem.
   Prove the context, signature and header interface against that revision.
2. Prove the indexed frame split, conflict reachability and read trace.
   Reuse [constants](https://github.com/vrai-lang/vrai/tree/50577a2e/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records),
   [assumptions](https://github.com/vrai-lang/vrai/blob/c9346128/docs/research/whole-assumptions-frame.md)
   and [temporal](https://github.com/vrai-lang/vrai/tree/401e7b41/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records)
   local rules on this context. Keep the individual theorems.
3. **Gate joint selection on two proof milestones.** These estimates
   cover exhaustiveness separately from the `OpenBodySound` budget.
   * `BaseCases` (#440, checker-wide) covers the 47 judgments and 37
     expression forms above. Budget one additional projection lemma
     in #248 to recover the selected roots for layout, init, next and
     ordered tests on the original recording.
   * `ExtendedCases` (#248, five root families) needs one case lemma
     per added origin and one ordered traversal combining them. Reuse
     the base split for nested bodies. Each lemma must classify all
     applicable body limits or prove them unreachable.

   Both milestones require disjointness and agreement with the executable
   selector. A passing scan cannot open this gate.
4. Require `OpenBodySound` for `jointSound`. Derive all four
   instances, `Goals.filters`, joint assembly and `select`. Exercise the
   mixed fixture, refusal controls, overlap and absence specializations.
   Require the #375 kills, pin the census in the hosted whole-model
   checks and include the new public statements in the
   axiom audit before reporting admissions.
