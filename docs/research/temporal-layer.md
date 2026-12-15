# Temporal properties across the Spock pipeline

**Recommendation.** Use stuttering-invariant linear temporal logic (LTL)
over the intermediate representation (IR). Prove preservation once. Check
ranks for response claims and replay lassos for violations on the same
labeled transition system. Keep search untrusted.

At `ff9f3f96`, the [scope ledger][ledger] counts 151 temporal requests across
106 models. Of 110 [translated requests][inventory], 105 occur under
declared fairness.

| Model settings | Translated | Refused | Total |
|---|---:|---:|---:|
| Declared fairness | 105 | 8 | 113 |
| No declared fairness | 5 | 33 | 38 |
| Total | 110 | 41 | 151 |

Only 55 requests are established in the [CLI census][census].
[Alternating bit][ab] quantifies a response over data values
under two weak and two strong conditions. Its constraint currently blocks
the general [property checker][verify].

## 1. What should be shared?

| Approach | What it buys | What remains to prove |
|---|---|---|
| LTL without next | [TypedTLA][tla] gives infinite behaviors. Leslie-style [fair refinement][obs] relates different step counts. | Match observations and prove progress for each condition. Safety simulation alone permits stalls. |
| Lexicographic ranks | [`Goal.exit` and `exitB_sound`][props] handle response and stabilization. Cert proves [ranking existence for graph progress][rank]. [PR #24][pr24] adds chunked checks. | Validate labels and reduce each goal to progress. Strong fairness uses [nested classes][progress]. |
| Generalized Büchi product | Pair states with a monitor for the negated property, as in the [engine][engine]. A reachable fair loop visiting every acceptance set witnesses failure. | Prove monitor equivalence including stutters. Success requires full product coverage and exclusion of all fair accepting cycles. |

Use the grammar of [`Temp`][temp] for Boolean connectives, finite quantifiers,
`always`, `eventually` and `leads_to`. Interpret atoms per representation.
Keep formula IDs and fairness instances separate from the safety state.
Add a product checker when goal decomposition runs out. Refuse bounded,
past, branching and probability requests explicitly in this profile.
History monitors would have to distinguish paths reaching the same state.

## 2. From requests to fair behaviors (#248)

Extend the independent [source judgment][fragment], which currently requires
a constraint and excludes extra entries, with a temporal profile.
Check names, types, binder domains, step placement and structural bounds on
the parsed graph. Derive sufficient fuel from those bounds. Prove the actual
[translator][full] returns [typed formulas][tr] for every valid input in
scope, with no ignored fairness or properties and no property errors.
Index each effective request by model, declaration and occurrence. Preserve
order, duplicates and the link from each split goal to its request. Account
for every sibling on refusal too.

Expand [fairness settings][fair] into one condition per binder assignment.
Retain strength, action, arguments and optional `changes:` view. A fairness
formula requested as a **property** stays a goal. Moving it into assumptions
could make its own failure invisible.

For each instance, let `v` default to the full state. A step counts when
`A(s,t) ∧ v(s) ≠ v(t)`. Enabled means some such successor exists, including
off the observed path. Taken means the actual pair counts. Weak fairness
requires infinitely many takes if continuously enabled from some point.
Strong fairness requires them if enabled infinitely often. Conjoin all
instances, with no implicit fairness of `next`.

Start unconstrained, with identity views. Keep [projected fairness][views]
blocked until both tests honor the view, even with no properties. For
constraints, target [`EngineBehavior`][constraints]. It restricts legal edges
but tests enabledness before pruning. Restricting both can admit additional
fair counterexamples.

## 3. What must cross each boundary (#249)?

Define satisfaction over the independent [source evaluator][source]. Consider
all infinite fair paths from admitted starts, allowing stutters anywhere.
`leads_to(P,Q)` requires a current or later `Q` at every occurrence of `P`.
Preserve [step polarity][rfd] through negation and implication.
A stutter satisfies a step atom under `always` and cannot witness one under
`eventually`. Reject unguarded step atoms.

Have safety proofs expose local facts at both boundaries, source to typed
and typed to IR. Match starts and steps both ways. Retain ordered outcomes,
duplicates, constraints, deadlocks and errors before projecting to a relation.
Prove agreement of state and step predicates, binder values, state equality,
enabledness and taken labels. Lift to paths and prove equivalent satisfaction
at corresponding suffixes by induction on the formula.

- **Success** needs every fair source path represented in IR, so a universal
  IR proof covers it.
- **Violation** needs a legal fair source path lifting the reported IR path
  and falsifying the same request. Check full-state loop closure or prove
  an infinite lift.

Start with lockstep encoding. For reductions, require an unbounded matching
of observations up to stuttering and a separate fairness transfer.
[`Temp.sat_stutterRefines`][stutter] applies to guarded formulas.
[`FairObsSim.refines`][obs] needs progress hypotheses and its actions must
already exclude non-counting steps.

## 4. Evidence for one invocation (#273)

Bind the [invocation evidence][capture] to source and imports, exported graph,
settings, bounds, binaries, actual IR, request identities, cache inputs and
raw verdict through JSON and exit status. Separate expected outcomes.
Parsing, export and release provenance remain trust assumptions.

The [existing cover][cover] excludes temporal requests and fairness.
[`checkLowering_sound`][lower] transfers safety. For captured IR, strictly
decode and reconcile [property JSON and fairness][json]. Malformed fairness
can decode to an empty list. Reject a missing instance even with fresh hashes.
[`IR.view_fair`][ir] requires a lowering proof for that exact context.
The [generated IR][generated] uses predicate functions and null property
JSON. Its proof cannot identify the requests in a Rust export.

Recompute labels with checked arithmetic. Require total evaluations,
including [off-path action successors and views][instances]. Preserve an
error beside a successful branch. Never use an error as false or disabled.

- **Positive.** Require an admitted start and a finite cover containing
  every start. Check safety, successor closure and [machine closure][mc]
  (every legal prefix has a fair continuation). Verify each requested goal.
  For a response, check the submitted region, depth bound and per-state rank
  vectors against recomputed transitions, accounting for stutters. Report
  antecedent reachability separately.
- **Negative.** Replay the reported stem and nonempty cycle from an admitted
  start, including the closing edge. If a condition is never taken on the
  cycle, it must be disabled somewhere (weak) or everywhere (strong).
  For response, check `P` at a witness index and `¬Q` there, throughout
  the remaining stem and on the entire cycle. Use [`fairLassoB_iff`][lasso].
  `refuteLeads` also requires `WF(next)` and can miss indefinite stuttering
  despite an available move when no fairness was requested.

Keep invalid input, unsupported requests, evaluation failures and incomplete
checks distinct. A failed rank check leaves the claim open. Withhold aggregate
success on any missing request, ignored fairness or exhausted budget.

### First milestone and extensibility test

Prove both #249 transfers for `leads_to(P,Q)` from the local facts above,
for arbitrary total state predicates and finite lists of weak or strong
conditions on unreduced finite models. Instantiate a new #248 profile with
one integer field, guarded literal updates, constant comparisons and named
fair actions. Count requests within the [256-node and depth-16 bounds][bounds].
For #273, seed a checked cover's `¬Q` region at every `P ∧ ¬Q` state and
close it under steps staying in `¬Q`. A rank excludes an infinite fair stay.
Retain enabledness from the full graph, including exits.

Start at 0 with edges `0 → 1 → 0`, `0 → 2` and `2 → 2`. Request that 0
leads to 2. With weak fairness of `1 → 0` and `0 → 2`, the alternating loop
is a fair violation. Strengthen only `0 → 2` to strong fairness. Avoiding 2
now requires infinitely many visits to 0 or permanent stuttering at 1,
both unfair. Drop the return condition and stuttering at 1 becomes fair.

Then add `eventually(Q)`. Seed only initial states lacking `Q` and require
the violation to start there. Compare new obligations with a standalone
proof. Require fewer by reusing path lifting, fairness, ranks and replay
without editing existing code or proofs. On `0 → 1 → 1` with `Q` true only
at 0, eventuality holds but `leads_to(true,Q)` fails. Seeding every reachable
`¬Q` state must fail this test.

[ledger]: scope-ledger.md
[inventory]: ../../research/translation-gaps/inventory.jsonl
[census]: ../../research/translation-gaps/README.md
[ab]: ../../spock/specs/alternating_bit.spock#L95
[verify]: ../../formal/Pipeline/Pipeline/Surface/Verify.lean#L518
[tla]: ../../formal/TypedTLA/TypedTLA/Temporal.lean
[props]: ../../formal/Pipeline/Pipeline/Props.lean
[progress]: ../../formal/Pipeline/Pipeline/Fair.lean
[temp]: ../../formal/Pipeline/Pipeline/Temp.lean
[obs]: ../../formal/Cert/Cert/ObsFair.lean#L252
[rank]: ../../formal/Cert/Cert/Live.lean#L938
[pr24]: https://github.com/joshvera/vrai/pull/24
[engine]: ../../spock/crates/spock_engine/src/live.rs
[fragment]: ../../formal/Pipeline/Pipeline/Surface/Tr/Fragment.lean#L277
[bounds]: ../../formal/Pipeline/Pipeline/Surface/Tr/Fragment.lean#L351
[full]: ../../formal/Pipeline/Pipeline/Surface/Tr/Full.lean
[tr]: ../../formal/Pipeline/Pipeline/Surface/Tr/Props.lean
[fair]: ../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L143
[views]: fairness-views.md
[constraints]: ../../formal/Pipeline/Pipeline/Constrained.lean#L623
[source]: ../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/Source.lean
[rfd]: ../../spock/docs/rfds/RFD0006-liveness.md#L102
[stutter]: ../../formal/Pipeline/Pipeline/FxLive.lean#L236
[capture]: ../../formal/experimental/scalar/README.md
[cover]: ../../formal/experimental/invocation/Proof.lean#L120
[lower]: ../../formal/Pipeline/Pipeline/Lowering/Check.lean#L60
[json]: ../../formal/SpockIR/SpockIR/Json.lean#L274
[ir]: ../../formal/Pipeline/Pipeline/IR/Refine.lean#L27
[generated]: ../../formal/Pipeline/Pipeline/IR/Model.lean#L106
[instances]: ../../formal/Cert/Cert/Spock.lean#L193
[mc]: ../../formal/Pipeline/Pipeline/MachineClosure.lean#L43
[lasso]: ../../formal/Pipeline/Pipeline/LiveRefute.lean#L78
