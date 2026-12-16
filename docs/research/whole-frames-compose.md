# One checked model for constants, assumptions and temporal requests

**Design for [#248](https://github.com/vrai-lang/vrai/issues/248) at `abda14a1`.**
[Binary search](../../spock/specs/binary_search.spock) binds two constants,
assumes a bound is natural, requests three invariants and a termination
property, and asks for weak fairness of the successor. The separate frame
theorems cannot yet prove that one translation keeps all these requests.
**150 of 264 models need at least two of these three frames. Of those,
47 need all three.**

[Records.completeOfReadings](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean)
still reads only `p.entries` and fixes assumptions and temporal outputs to
empty. [Constants](https://github.com/vrai-lang/vrai/blob/52d3b788/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantFrame.lean)
uses that result. [Assumptions](https://github.com/vrai-lang/vrai/blob/2804b178/docs/research/whole-assumptions-frame.md)
proposes adding one group. [Temporal](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean#L182)
requires `Valid (FromTemporal ds r)` even for its individual soundness
rules. That frame excludes constants and assumptions. Conjoining these
premises would make the mixed case impossible. Compose the rules **before**
proving expansion or assembling a model.

## Proposed statement

In `Whole.Records.Joint`, let `j` contain atom bindings `ds`, model constants
`cs`, optional assumptions `a` and temporal requests `r`. Keep one
[Records.Input and Valid](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean).
The following is a specification for review. No new admission is claimed.

```lean
theorem jointSound (b : Records.Sound G.body) (c : ValuesSound G.values)
    (a : ClosedSound G.closed) (r : RequestsSound G.requests) : Sound G

theorem complete (rules : Sound G) (v : Records.Valid (FromJoint j) g m p)
    (h : Covered G g m p j uses) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧
      accept g m = .ok t ∧ t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      AtomDomains p.st j.ds ∧ ConstantReads p.st j.cs uses ∧
      RetainsJoint g p j t ∧ t.propErrs = [] ∧ t.ignored = []
```

* `Grammar` packages four source judgments. `Covered` derives
  `Records.Covered G.body p`, value coverage for every binding, closed
  coverage for every assumption and request coverage for every temporal
  occurrence. All use the same checked sites and contextual body rules.
  Index the derivation by its **exact** read list `uses`, fixed by the
  traversal below. No free choice of roots, reads or expected output.
* `Sound` supplies uniform elimination rules for these judgments. Factor
  selection facts into a common context derived from `v` (checked identity,
  installed sites, signatures, domains, slots and the settings lookup
  below). Parameterize the three new rule families over this context.
  In particular generalize the premise of temporal `RequestSound` and the
  frame argument of constant `collect`. Reuse their local conclusions.
  No rule may demand a second complete frame, a modified checker state or
  a proof of joint translation from the caller. For example, the new fair
  rule takes that context, a selected clause, its syntax check and its
  source derivation. It produces the existing typed `Clause` witness at
  fuel 999. Similarly produce `Property`, `stepPredFn` and closed
  `assumption` witnesses at the corresponding occurrences. Combine them
  by induction on the selected lists, never by a map keyed by name.
* Extend [#440's checkedCases](https://github.com/vrai-lang/vrai/blob/0e84bc4a/docs/research/whole-bodies.md)
  at **root selection**, before inferring layout. Given a recording check
  and selected source roots, derive either a matching input with `Valid`
  and `Covered`, or a witnessed source limit at the offending root and
  site. Separate selection failures (including signature) from body limits.
  This requires the checker-wide body proof and its extension to open
  contexts. A successful scan alone discharges neither obligation.
  Keep translation equations, target terms, `accept` and verdicts out of
  selection, coverage and limits.

## One selection and one order

`FromJoint` requires a listed, uniquely named entry-file model, unit zero
with empty prefix, no base or spec, and exact path, name, span and full
entry equality with the recording state. Keep the plain, effects-free
context, record ownership, ordered fields and installed actions of `Valid`.
Index **every** entry by its original position. Split out the
[atoms](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
and [constants](https://github.com/vrai-lang/vrai/blob/52d3b788/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Constants.lean)
wherever they occur. Require the complete declaration inventories, distinct
keys and atom IDs, label tables, and exact uninitialized declaration, value,
unit and declared type in each constant slot. Include unused bindings.
Allow empty inventories when justified by the declarations.

Let `s` be the remaining sequence and `T` the keys `properties`, `fairness`
and `step_properties`. Require all three conditions together.

1. `s` starts with exactly the two action entries `init, next`.
2. Removing T from `s` gives exactly
   `p.actions ++ assumptionEntry j.a ++ p.requests`. Thus the optional
   groups follow in order `assumptions, constraints, invariants, deadlock`.
3. For each T key the entire subsequence at that key equals its optional
   singleton entry in `j.r`. Temporal groups can interleave anywhere after
   the actions, including before assumptions or after deadlock.

Reinterleaving at the saved indices must recover the original entries with
spans. Reject all other entries and duplicate settings. Keep absence distinct
from an explicit empty sequence. Preserve singleton assumption paths and
sequence form, repeated items and their positions. Require sequences for
constraints, invariants and the T groups, and a literal Boolean for deadlock.
Index a use by model, unit, entry index, item index and nested syntax path,
including binder sites.
For assumptions recover `info.assumptions` in that order, including duplicates,
from `Check.checkModelInfo g m true false = .ok (info,p.st)`.

Prove `entriesIn p.st = .ok (p.st.model.entries,0)` and `stateless p.st = false`.
Define one lookup `q` by dispatch to the assumption entry, the matching T
projection or `settingIn p.entries` for every other key. Induct on the
indexed split to prove `setting p.st k = q k` for **all** keys, respecting
[reverse lookup](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L209).
Derive `Readings`, the two `Points` and absence lemmas once. Filtering
proves a lookup equality. It never changes the state used for a body.

## Shared signature and body obligations

For every requested path match the source declaration and header, qualified key,
unit, recording site and `fnDefs` entry. Use the same declaration in
`callables`. Require recorded resolutions for installed base references,
assumptions, fairness actions and step requests. Keep the
[temporal site rule](https://github.com/vrai-lang/vrai/blob/7ce82a10/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalSyntax.lean#L59)
for named formulas and their inner paths where recording is absent. It
requires exact qualified spelling and excludes a conflicting recording.

Write `s₀ = .def_ p.id` for the checked state. Check each occurrence before
body analysis, recursively under modalities and binders.

| Role | Source header | Checked callable |
| --- | --- | --- |
| Constraint or invariant | Receiver or one named state slot | `.fn [s₀] .bool` |
| Closed assumption | One-segment root function, no receiver, parameters or generics | `.fn [] .bool` |
| State path in formula | Receiver only | `.fn [s₀] .bool` |
| Step property or step path in formula | Receiver and one explicit state | `.fn [s₀,s₀] .bool` |
| Named property | Parameterless, receiver-free temporal function | `.formula decl false 0` |
| Fair action path | Receiver only | `.action [s₀] s₀` |

Make [BooleanAt](https://github.com/vrai-lang/vrai/blob/0e84bc4a/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean)
a field of `FromJoint` for **each** installed constraint and invariant.
For `r ∈ p.predicates` require
`BodyLimits.BooleanAt p.st s₀ ⟨r.key, r.decl, r.unit, r.pathSpan⟩`.
Reuse the same result check for temporal state paths. The
[ordinary predicate check](../../formal/Surface/Surface/Check/Model.lean#L1191)
checks arguments only. Conversely the callable alone loses the distinction
between a receiver and an explicit parameter. Check closures in their
actual extended environment, including captures and the expected result.

Collect reads first from all bound values in binding order, then from layout
and actions, then from request occurrences in source order. Descend in
syntax order through each body, callee, assumption, fair action, domain,
closure, formula and step predicate. Keep repeated paths, lexical shadowing,
instance keys and the actual remaining fuel. Reject conflicting records
at the effective resolution key. For a model-bound read at fuel `k+1`,
switch to the value unit, clear locals and self and push the active key.
Prove `trDest k` there and `trPath (k+1)` in the original caller with the
same typed value. Follow initialized constants through the body rules
without adding model slots. Extend the traversal
beyond the current constant `Walk` via #440's contextual judgments. For
the first implementation retain the constant frame's `boundExprs = {}`
restriction when `cs` is nonempty. Lifting it requires tracing `trBound`
through layout and generated checks. Refuse cycles and uncovered values.

## What RetainsJoint fixes

Define the relation independently of `G`. Existentially bind one set of
typed witnesses and require equality to the **entire** resulting `TFull`.
Source order fixes the occurrence lists. Evaluation follows
[trModel](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L421) and
[trFull](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L163).

1. Derive layout, behavior, ordered closed Boolean terms for assumptions
   (empty environment, block fuel 1000), `First`, `Later`, generated type
   check, aligned invariants, fairness, aligned constraints, step properties
   and deadlock. Use one [Built and assemble](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelAssembly.lean).
   Keep false or faulting assumptions as terms. Their evaluation is a
   separate question. Deadlock defaults to true and preserves an explicit
   Boolean. Step constraints and terminal are absent.
2. Preserve state identity, generated invariant and `typesName` first when
   present, then all user invariants and names. Preserve constraint and
   step names with multiplicity. With no inductive request,
   `inductiveInv = some gen.toList`. Rankings are `.ok []`.
3. For each present fairness list derive `trFair` at 1000 in the behavior
   unit. Concatenate one ordered interval per clause, retaining strength,
   binder enumeration order and empty intervals. Derive a typed formula
   tree at 400 and a named goal per property, and one typed edge per step
   occurrence. Preserve duplicates. Prove `fairOk = true` for the second
   fairness read, the successful `propsOf` fold and empty `ignoredOf`.
   The fallback `fairOf = []` alone could hide failure.
4. Compute auxiliary lists separately. Stability selects direct
   `eventually(always(q))` only under exactly one weakly fair path resolving
   to next, empty constraint, step-constraint and step-property lists and
   absent terminal. Direct `leads_to` uses the fairness-success gate even
   when stability is disabled. Both filters require successful state
   predicate extraction. Assumptions and deadlock change neither gate.
   Neither filter shortens the full goal list.

Absent assumptions and T groups contribute empty lists. Prove agreement with each
single-frame result on the common inputs by uniqueness of `trFull` and
the corresponding list projections. Keep the existing theorems available.

## Census

Use [whole-model-graphs](../../formal/Pipeline/justfile#L141) and match
the [inventory](../../research/translation-gaps/inventory.jsonl) exactly
by entry path and model name. The 153 graphs give 264 distinct pairs.
Count a model once per combination of **C** (model constant binding),
**A** (assumptions setting) and **T** (any of the three temporal keys).
Presence counts even for empty lists. Declarations alone do not count.
Atoms are an existing binding facility and #440 applies across all groups.

| Exact combination | Effective | Inline | Allowed keys | Ordered |
| --- | ---: | ---: | ---: | ---: |
| None | 36 | 25 | 14 | 14 |
| C | 27 | 20 | 11 | 10 |
| A | 4 | 1 | 1 | 1 |
| T | 47 | 12 | 9 | 8 |
| C + A | 43 | 35 | 26 | 23 |
| C + T | 58 | 25 | 21 | 17 |
| A + T | 2 | 2 | 1 | 1 |
| C + A + T | 47 | 40 | 32 | 28 |
| **At least two** | **150** | **102** | **80** | **69** |
| Total | 264 | 160 | 115 | 102 |

* Effective uses checked entries after base overrides and expands the selected
  spec in place. Counting only entries written directly gives 138 overlaps.
  Counting atom bindings as a fourth bit instead gives 194 effective overlaps.
* Inline starts from source, excludes bases and spec entries and requires
  one init and one next. Allowed keys removes rows containing other entries
  after binding projection. Ordered applies the three ordering tests above.
  Of the 69 overlaps left, 48 have recorded bounds and model constants.
  The initial bounds restriction leaves 21, including six triples.
  These screens precede value, signature, record and body checks.
* Cross-check the source reconstruction against `Front.run` and
  `Check.findSpec` for every model. All 264 sequences agreed after accounting
  for effect type pins consumed during effect resolution. Keep such pins in
  the source exclusion screen. These counts measure simultaneous demand,
  whereas a first-refusal census assigns each row just one blocker.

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
* Reject a missing mandatory resolution, a receiver swap, a stale sibling
  binding, an extra setting, a duplicate key and a reordered base projection.
  Distinguish a local shadow from a constant read. In the output relation
  refute dropping a repeated occurrence, swapping goals, erasing a generated
  invariant on a fixture that generates one, or masking failed fairness.
  Check an empty fair expansion and a failing one separately.
