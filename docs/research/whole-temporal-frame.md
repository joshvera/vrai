# Checked fairness and temporal requests in whole models

**Statement for [#248](https://github.com/vrai-lang/vrai/issues/248).**
For a checked inline model in the grammar below, prove that translation
retains every requested fairness condition, temporal formula and step
property in order. The conclusion is a typed translation with exact
components. [Source-to-target behavior preservation](temporal-layer.md),
existence of fair runs, reachable triggers and property verdicts each
require separate evidence.

## Implementation and evidence

[temporalComplete](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalAssembly.lean)
is conditional on the existing body grammar and a sound
[request grammar](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/TemporalRequests.lean).
The graph parameter keeps the selected declaration in scope for both
coverage and retention. The frame proves the ordered expansions, formula
translation and full assembly. Instantiating the grammar still requires
proofs for the chosen open bodies, domains and captures. The theorem
does not supply a checker-wide body grammar or a proof for each model.

The Pipeline `whole-model-refusals` recipe checks the four pairs below
and the non-Boolean step case through the recording checker. It also
checks a mixed model with both strengths, distinct steps and repeated
requests. The [recount](../../formal/Pipeline/scripts/WholeTemporalTest.lean)
filters the full inventory by source entries, checker identities and
request shapes before comparing the six names and counts. It reaches
67 of 264 at record checks. It awards no credit for layout, body coverage
or complete model proofs. The kernel audit includes the rejection of
binder capture and swapped atom enumeration alongside the positive theorem.

## Recount on the 264 model identities

At `72cfa79c`, the Pipeline `whole-model-graphs` recipe reproduced all
264 [inventory](../../research/translation-gaps/inventory.jsonl) identities,
excluding the 29 additions in Spock 0.18. Use the [#439 recording
census](https://github.com/vrai-lang/vrai/actions/runs/49870988657/job/153680831604)
at `a3fdc165` as the comparison. It reaches record checks for 47 named,
six inline and eight atom models. Of 75 atom-first rows, 55 next hit
constants, eight reach record shape and 12 stop at the entries below.

Recount by model, in source order. On the inline cohort with matching
identity and both actions, skip only checked atom declarations. Take the
first key outside `init next [constraints] [invariants] [deadlock]` for
the left column. Then inspect **all** remaining entries, including the
order of the old keys. Follow property paths to the source bodies and
count each fair clause once per combination of bound atom labels. The last
column is a source projection. It gives no credit for layout, bodies or
theorem instantiation.

| First stop | Model in `spock/specs` | After adding the three keys |
| --- | --- | --- |
| fairness | [acp_nb_wrong.two_participants](../../spock/specs/acp_nb_wrong.spock#L380) | Candidate. Two weak clauses expand to three actions. Deadlock stays off. |
| fairness | [dijkstra_mutex.four](../../spock/specs/dijkstra_mutex.spock#L246) | Candidate. Four weak actions, zero properties. |
| fairness | [allocator_implementation.three_clients](../../spock/specs/allocator_implementation.spock#L262) | Named fairness helper and refinement. |
| properties | [dijkstra_mutex.three](../../spock/specs/dijkstra_mutex.spock#L232) | Candidate. Three weak actions and one quantified `leads_to`. |
| properties | [flash_with_mutex.live](../../spock/specs/flash_with_mutex.spock#L1176) | Candidate. Six weak clauses expand to nine actions. Eight properties. |
| properties | [crdt.mc](../../spock/specs/crdt.spock#L132) | Invariants precede constraints. Also, `convergence` calls a temporal helper. |
| assumptions | [consensus.inductive and live](../../spock/specs/consensus.spock#L54) | Both need assumptions. Only `live` also requests fairness and properties. |
| assumptions | [tcp.two_peers](../../spock/specs/tcp.spock#L429) | Also needs step constraints and a different base order. |
| symmetry | [flash_with_mutex.mc](../../spock/specs/flash_with_mutex.spock#L1155), [key_value_store.medium](../../spock/specs/key_value_store.spock) | Symmetry remains outside the frame. |
| refines | [german_data.two_nodes](../../spock/specs/german_data.spock) | Refinement and symmetry. |

Thus eight of the 12 mention at least one new key, six encounter one
first, five have no other extra key, and **four** also keep the base
order. None requests `step_properties`. Among the ten other inline
stops in the [inline census](whole-inline-frame.md), six mention a new
key. Two also require `terminal` (snapshot_order and tide_ferry). Two
need unsupported operators (`within` in lease_deadline and branching time
in recovery_routes). [hour_clock.hc2 and live](../../spock/specs/hour_clock.spock#L50)
add one step property and, separately, one weak action and two temporal
properties. The six candidates together have **11 source fairness clauses,
20 weak instances, 11 temporal requests and one step property**.
The receiver check below leaves all six candidates in the projection.
Two fairness paths name receiver-only actions and nine clauses use
one-state closures. All 11 named formulas take no arguments. The step
property has a receiver and one explicit state parameter.
The projected ceiling is 61 + 4 + 2 = 67 at record checks, with zero new
whole-model proofs claimed. The 119 constant rows (64 first, 55 after
atoms) are separate. Of these, 65 mention a new key, 21 need no further
key after removing bindings and 17 of those preserve base order. Count
none here.

## Statement for review

[Records.complete](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean)
is parametric in the **body** grammar. Its `Sound` supplies layout, init,
next and state predicates. Its `FrameSound.expand`, `checks` and `Retains`
still fix the request list and empty temporal components. Extending only
`Grammar.test` would leave those equations false. Keep the old theorem
and give the richer frame its own assembly and retention theorem.

Signature in `Whole.Records`, with `p : Input`, ordered atom
bindings `ds` and source request occurrences `r`.

```lean
theorem temporalComplete
    (b : Sound bodies) (u : RequestSound requests)
    (v : Valid (FromTemporal ds r) g m p)
    (h : Covered bodies p) (k : RequestCovered requests g p r) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧
      accept g m = .ok t ∧ t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧
      AtomDomains p.st ds ∧ RetainsTemporal g p r t ∧
      t.propErrs = [] ∧ t.ignored = []
```

* `FromTemporal` keeps [inline selection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Inline.lean)
  and [Valid](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean).
  Require the unique listed model in the entry file, no base or spec,
  unit zero, empty prefix, matching checked identity and complete source
  entries. Keep the recording check, plain context, state ownership,
  ordered fields and installed base references. Require [#439's atom
  inventory and tables](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
  including empty atom bases. Allow empty `ds` when there are no such
  declarations or bindings.
* Split the actual list into positioned atom bindings, the base entries
  and at most one setting each of `fairness`, `properties` and
  `step_properties`. Require at least one of the three. They may occur
  in any order among the other requests after the two actions.
  The base projection must equal `p.entries` exactly. Reinterleaving must
  recover every original entry with its spans. Reject duplicates of a
  setting and all other entries, including assumptions, model constants,
  step constraints, terminal, symmetry and refinement. Preserve duplicate
  **items**. Keep absence distinct from an explicit empty list in `r`.
* `RequestCovered` traverses this very inventory. Identify each occurrence
  by model, unit, setting position, list index and syntax path with spans.
  Include the resolved key and declaration site for references, and binder
  positions for expansions. No caller-supplied subset. Extend [#440's
  checked roots](https://github.com/vrai-lang/vrai/blob/ee263c82/docs/research/whole-bodies.md)
  with every fair action, predicate, closure and domain, including their
  reachable callees and constant reads. Use its contextual typing and
  limit rules. The four base witnesses alone cannot type an open closure.
* `RequestSound` is proved once for the grammar by induction on checked
  source derivations. Its projections **produce** the typed terms and
  translation equations described below, for the actual environments and
  fuel. Require a covering case split from checked roots into the grammar
  or a witnessed source limit. Give the first failing occurrence and
  reason (entry or signature, resolution, syntax, domain, body or budget).
  Neither coverage nor a limit may inspect `tr*`, `accept`, an expected
  target or a verdict. A successful safety translation can have ignored
  requests.

Fix the output relations independently of the grammar parameter. Write
`F`, `P` and `E` for the three ordered source groups and `Γ₀` for the
empty environment. The three projections of `RequestSound` must give,
under their corresponding checked derivations, the following postconditions.

| Input | Required output on the same `st` and `S` |
| --- | --- |
| Present fairness expression `F` | `∃ fs, FairExpansion F fs ∧ trFair S 1000 (Model.selfTy S) fairCx F = .ok fs` |
| Each property occurrence `rᵢ` in `P` | `∃ φ : TT S Γ₀, FormulaTree rᵢ φ ∧ trProp st S rᵢ.expr = .ok (rᵢ.decl.name.text, φ)` |
| Each step occurrence `rᵢ` in `E` | `∃ e : Edge S, stepPredFn st S Γ₀ rᵢ.resolved = .ok e` |

Index the first two relations also by the source sites and recording
state. Their rules below fix the output constructors and all child
positions. Use graph and site evidence from `v` to connect a resolved
step to its actual reference. Absence yields an empty output for that
group only. With all three absent the construction must specialize to
the old result on its original inputs.

## What each occurrence contributes

### Check the declaration before admitting a path

[The checker](../../formal/Surface/Surface/Check/Model.lean#L479)
prepends the receiver type to the explicit parameter types in `callables`.
Thus `advance(self)` and `advance(s: State)` can have the same checked
signature. For every path below, `RequestCovered` must also inspect
`selfParam` and `params` on the exact source declaration matched in
`fnDefs`. Require both columns, with `State` the selected checker type.

| Use | Required source header | Checked callable |
| --- | --- | --- |
| Weak or strong fairness action path | `action a(self) -> State`, no explicit parameters | `.action [State] State` |
| Named temporal request | `fn p() -> Temporal`, no receiver or explicit parameters | `.formula p false 0` |
| State predicate path inside a formula | `fn q(self) -> Bool`, no explicit parameters | `.fn [State] .bool` |
| Step predicate path inside a formula or in `step_properties` | `fn e(self, t: State) -> Bool`, exactly one explicit parameter | `.fn [State, State] .bool` |

Here `self` requires `selfParam.isSome` on the selected state's method.
The explicit parameter's spelling is immaterial. A mismatch gives a
source-side signature refusal with the occurrence, declaration site,
role, expected shape and actual receiver, parameter list and result.
Apply this check recursively under binders and modalities, before deriving
any translation equation. Closures use their own parameter rules. Keep
the existing [named state slot](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L268)
for ordinary next actions and base state predicates.

### Translate the checked requests

**Fairness.** Start with lists of `weakly_fair(A)` and
`strongly_fair(A)`, including `all` over checked finite atom domains
with simple names and statement-free quantifier bodies. Each call has
one positional argument. Require a recorded action path at the behavior
unit with matching source, `fnDefs` and state-to-state `callables`
signature, or a one-state action closure with the checked captures.
Prove [trFair](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L145)
at 1000 under `Model.selfTy S` and the actual `fair` context. For paths
derive `inlineA 1000` with the synthetic receiver at the call span. For
closures bind the parameter to `self` and derive `trA 1000`. Even a path
to `next` needs its own call proof, as in [LiveClock](../../formal/Pipeline/Pipeline/Surface/Tr/LiveClock/Fairness.lean).

At each binder derive `binderDom` and `bindPat` at 1000, the recorded
type, fresh `quantScope` and no destructuring lets. Prove the ordered
zero-based atom enumeration agrees with `closedElems` from the domain
proof. Translate the inner body under the extended environment even for
an empty enumeration. Each outer element wraps each inner action with
`letAct` in enumeration order. Concatenate in source order, retaining
strength and the exact action for each assignment. Record each source
clause's output interval, including zero length. In `acp_nb_wrong` the
inner `any j` stays a choice inside one action per `i`. Splitting it
into separate fairness demands would change the model.

**Temporal properties.** Require a list of unit-zero `Owner::member`
references to parameterless, receiver-free `Temporal` declarations with
statement-free bodies. [The checker](../../formal/Surface/Surface/Check/Model.lean#L1228)
uses `qualify` and `callables` here without recording a function hit.
Derive the same key in the original scope, match `.formula item false 0`,
the source declaration and `fnDefs`. For [refFn](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L228)
require either that exact recorded key or an absent site with the literal
joined path equal to the checked key. Reject conflicts and ambiguous
fallbacks. Use the same discipline for predicate paths inside formulas.
[LiveClock.Reads](../../formal/Pipeline/Pipeline/Surface/Tr/LiveClock/Reads.lean)
exhibits two absent property sites and a recorded helper inside a closure.

Derive [trProp](../../formal/Pipeline/Pipeline/Surface/Tr/Props.lean)
via `trTemp 400` at the declaration's unit, key and stack with empty
binder environment. Preserve the formula tree for Boolean connectives,
`always`, `eventually`, `leads_to`, empty-statement blocks and
`all`/`exists` with simple names over atom types or finite literal
integer ranges. Keep domains and fresh bound variables in the formula.
Use state and step predicate paths or one- and two-state Boolean closures
with checked captures. Derive the body under the binders plus `self` and,
for a step, `next`. Preserve the checker's modal placement rule for
steps. Charge each recursive descent, including the remaining binder list,
and the separate 1000-unit domain and body calls. Refuse inline property
entries, temporal helper calls, fairness used as a goal, bounded, past,
branching and probabilistic forms. Never turn a goal into an assumption.

**Step properties.** Require a list of installed predicate paths with
receiver, one further state parameter and Boolean result. Check the result
explicitly, since the [setting check](../../formal/Surface/Surface/Check/Model.lean#L1193)
tests parameter types. Prove `stepPredFn` via `trBlockAt 1000` with the
formal bound to `next`. Align each name and term under `Model.stepTy S`.
These are safety checks on changing successors, including ones excluded
by constraints ([StepOk](../../formal/Pipeline/Pipeline/Constrained.lean#L103)).
An edge inside `always_tick` instead stays in `Temp`, where stuttering
depends on modal polarity.

## Exact assembly

1. Prove expansion to the full original list and `stateless = false`.
   Derive `Readings` for its winning settings. Skipping atoms preserves
   every lookup. Projecting away the three settings preserves only the
   other lookups. Use the original state throughout.
2. Reuse `aligned` for constraints and invariants. Extend the base
   [Checks](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ModelAssembly.lean)
   with `fair` and `stepProps`. Derive `Built.fair` from actual success
   on the whole setting when present. `fairOf = []` also occurs on
   failure. Derive `Built.stepProps` by ordered traversal. Apply
   `assemble` with the original actions and generated type checks.
3. Temporal formulas live in [TFull.props](../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean),
   outside `Checks`. By induction on the `propsOf` fold with arbitrary
   accumulator, append exactly the aligned pairs of declaration name and
   typed formula, with no new errors. Derive `fairOk`, empty `ignoredOf`
   and the actual `trFull` equation. Finish `accept` by plain discipline.
4. Define `RetainsTemporal` like `Retains`, with the original layout,
   action and alignment witnesses and equality to the **entire** extended
   result. Require the source-indexed expansions and typed formula and
   edge alignments above. Pin `Checks.model` erasure, generated invariant
   first, names including `stepPropNames`, deadlock and unchanged defaults.
   Derive `stabs` only for the exact singleton weak-next syntax with matching
   resolved key, plain settings and direct `eventually(always(path))`.
   Derive `leads` for direct `leads_to` with two state predicate references
   under successful fairness. Preserve order and duplicates in both
   projections. Neither replaces the full formula list.

**Follow-up obligation.** Direct composition with the constants and
assumptions frames remains unproved. Their entry projections cannot
independently consume this same mixed list. A joint frame must partition
and reconstruct the full list once, prove the winning settings on the
same recording state, cover constant reads through assumptions, fair
actions, domains and predicate bodies, and retain the ordered
`Checks.assumes` alongside the temporal results. Require a joint
retention theorem and recount mixed models before crediting them.

## Independent obligations and discriminating controls

* **Translation ([#255](https://github.com/vrai-lang/vrai/issues/255)).**
  Reject `changes:` even with zero properties. Until [view support](fairness-views.md)
  exists, no full-state substitution is sound in general. A counting
  step must satisfy the action and change the selected view. Enabledness
  needs some such successor. Occurrence needs the actual pair. For the
  [current full-state case](../../formal/TypedTLA/TypedTLA/Temporal.lean#L86),
  weak fairness requires infinitely many takes if continuously enabled
  from some point, strong fairness if enabled infinitely often. An
  evaluation error cannot count as disabled. Exercise hidden-only moves,
  hidden moves with a visible alternative and intermittent enabledness
  under both strengths.
* **Machine closure ([#163](https://github.com/vrai-lang/vrai/issues/163)).**
  Show an admitted initial state separately. Closure requires a fair
  extension of **every** legal finite prefix, including stutters.
  [MachineClosedC](../../formal/Pipeline/Pipeline/Constrained.lean#L526)
  uses `InitC`, `NextC` and `FairnessC`, with constrained enabledness.
  The engine's unconstrained enabledness needs a separate comparison.
  Keep [propsBlocker](../../formal/Pipeline/Pipeline/Surface/Verify.lean#L526)
  and its constraint refusal. The idle-only model with a fair toggle in
  [unclosed](../../formal/Pipeline/scripts/temporal.spock) translates yet
  has no fair run. Also test a fork with one fair branch and one trapped
  prefix. Failure to prove closure alone does not establish impossibility.
* **Antecedent reachability (#163).** For each trigger occurrence and
  binder assignment, report a witness at an applicable position on a
  fair run, proved absence, or unknown. For top-level `leads_to` with a
  state trigger, a reachable witness suffices given matching closure. A top-level
  implication needs its antecedent at time zero. Future-dependent triggers
  require a suffix witness with the right [Sat](../../formal/Pipeline/Pipeline/Props.lean#L57)
  polarity. Keep unsupported contexts unknown and empty domains explicit.
  A closed idle model starting off satisfies `on leads_to off` vacuously.
  Add a reachable on-state and a fair return as the positive control.
  Neither result follows from translation or discharges the property.

### Paired signature controls

Use separate inline models with a Boolean field `b`, initially false,
and a fixed `next` that flips it. For each pair change only the receiver
to an ordinary first parameter and rename its uses from `self` to `s`.
Require successful recording checks and identical flattened argument
and result types on both sides. Require exact retention on the left and
a signature refusal at the indicated path on the right.

| Request | Admit | Refuse |
| --- | --- | --- |
| `weakly_fair(State::advance)`, no properties | `action advance(self)` flips the bit | `action advance(s: State)` |
| Named property with `always(State::ok)` | `fn ok(self)` reads the bit | `fn ok(s: State)` |
| Named property with `always(State::edge)` | `fn edge(self, t: State)` compares the bits | `fn edge(s: State, t: State)` |
| `step_properties = [State::edge]` | Same receiver edge, retained in `stepProps` | Same two named parameters |

As a separate diagnostic, exercise the translator on the right-hand
cases. [Fairness supplies a receiver](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L157)
that [inlineA](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1464)
rejects. [trTemp](../../formal/Pipeline/Pipeline/Surface/Tr/Props.lean#L62)
dispatches one explicit parameter to [stepPredFn](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L320),
which requires a receiver. Two explicit parameters exceed both paths'
arity. Check the failing component directly. Safety acceptance can
survive an ignored fairness setting or a property error.

For implementation, run `whole-model-refusals` with separate counts for
source fit, checked sites, layout, body coverage and complete retention.
Use inline equivalents of inherited controls. Require rejection of stale
units, swapped sibling keys, capture and one unsupported sibling among good
properties. Against fixed source, reject a permuted domain, flipped strength,
dropped duplicate or swapped step. Translate a genuine strong source clause
successfully. Test missing, empty and failed fairness separately. Mutate
the fuel boundary by one and require a source limit. Audit the positive
and rejection theorems under `lean-full`. This proposal changes no checker,
verdict, proof scope or review signature.
