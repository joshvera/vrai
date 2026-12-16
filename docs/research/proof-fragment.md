# First source fragment and evidence for one answer

Design for #248, #249 and #273 on #271 at `b6941261834f606c7b8f46737684cdbeb38e430a`.
Follow the [roadmap at d000385](https://github.com/vrai-lang/vrai/blob/d00038520acc6aeeb841ef00df2d4eb602e2ac5d/docs/research/proof-roadmap.md).
The rules below propose proof obligations. They add no theorem, axiom, release
support or change to a reviewed claim.

## Two first targets

The [inventory](../../research/translation-gaps/README.md) ranks diagnostic
groups by distinct models, with overlap. All 264 transition systems translated.
Only 188 passed proved lowering. Of the other 76, 68 failed to lift and eight
failed comparison. The spike's six next differences are a separate diagnostic.
The following reductions are provisional pending review at their cited revisions.

### #249, eliminate a right-hand action alias

[Lowering fixtures at ca95ba6](https://github.com/vrai-lang/vrai/blob/ca95ba67fe783e51610bedd2f2626a9914153cfb/research/lowering-six/README.md)
isolate six of the eight comparison failures where exploratory normalization
matched. Five init and three next pairs across those six models share an alias.
Right-only renaming and alias elimination sufficed on all eight originals,
but that pass also changes expressions. Measure full-pair recovery separately.
The broad next and init lift refusals (28 and 20) need different evidence.

For every configuration `c`, environment `ρ`, variables `x,z`, value `v` and
action `a`, if `ρ z = some v` and substitution replaces only free uses of
`x`, renaming intervening binders to avoid capture, prove

    evalActionM c ρ (let x = z; a) = evalActionM c ρ (a[x ↦ z])

Equality includes candidate order, multiplicity and the error bit. Require
definedness even for an unused binding. Under an empty environment the spike
matches `ret 0` against `let unused = missing; ret 0`. Evaluation changes from
`([0], false)` to `([], true)`. Reject that pair. With outer `z = 0`,
`let x = z; let z = 1; ret x` must return 0. Reject a comparison with 1.

Start with `evalActionM_letAct` in SymEval and mirror `Agree.left` in
[AEq](../../formal/Pipeline/Pipeline/Lowering/AEq.lean). Prove right-side
agreement under shadowing using `Agree.both`, `oneOf_congr` and FreeVars'
`evalAction_congr` and `eval_congr`. Extend `aeqA_sound`. Require all eight
reduced matches and rejection of their changed-result controls.
[F0020](../F0020-lowering-validation.md) still requires a passing check and
IR safety for `checkLowering_sound`. This law alone transfers no verdict.

### #248, expand named nullary Temporal calls experimentally

Of 151 temporal requests, 41 failed translation across 33 models.
[Temporal fixtures at 34ed68a](https://github.com/vrai-lang/vrai/blob/34ed68ae7c8cea79c7e9c2fa371143325d45b8b1/research/temporal-gaps/README.md)
classify first refusals. 29 name unsupported operators. The generic group
splits into six `within`, five helper calls and one Fairness value requested
as a property. Four bounds hide another refusal. The leading specific
temporal gap, `once`, affects five models. Connecting Surface and product
exploration to `once_recurrence`, `pastMonitor_sound` and
`pastMonitor_stutter_idempotent` still requires preserving distinct histories
at merged states. Calls can reuse existing formula constructors immediately.

For a qualified call with no arguments, resolve the unique callable in the
checked graph. Require no receiver or parameters, result Temporal, an empty
statement list and a closed tail built from supported linear operators,
state and step predicates, simple finite quantifiers and such calls.
Require an acyclic call graph. Count each call edge as a descent within
`trProp`'s 400 levels, including formula descent and each binder, with
predicate and domain expressions within their own bounds. Reject cycles,
exhaustion, ambiguous references, arguments and Fairness results explicitly.

In [temporalAt](../../formal/Surface/Surface/Check/Model.lean), extend
`Front.run`'s recording to temporal references. After checking the
unit-qualified key from `qualify p` against `callables`, run
`noteRes p.span (.fn key)` in the referencing unit before entering a callee.
Cover every helper call and state or step predicate path, including nested
bodies. Equal spans in different units must select their own definitions.

For both calls and predicates, require [trTemp](../../formal/Pipeline/Pipeline/Surface/Tr/Props.lean)
to read `some (.fn key)` from `cx.resAtRec cx.unit p.span` and find that key
in `st.fnDefs`. Reject missing entries without textual fallback. Translate
the body in the callee's unit, key and lexical scope. Retain the caller's
typed environment without capturing its names. Return one typed formula
per outer request under its original identity with unchanged model fairness.
Require equality up to binder renaming with hygienic definition expansion
for all five requests (three reduced bodies). Compare actual fairness clauses
and domains. A caller binding with the same spelling must not redirect a
callee reference. On each behavior, define a source call by evaluating the
definition in its own scope. Prove agreement by induction on expansion,
including predicate errors. A constantly false body under `always` must
fail on a constant behavior where a true replacement holds.

Rust expands these calls. Surface refuses them at the pin. Even the reduced
inline controls report `not a checked shape`. Use `TT`'s typing proof and
`alphaTemp` for comparison. `Temp.shape_sound` and `Temp.goals_sound` apply
only downstream on successful decomposition. They supply no expansion lemma
or verdict for these controls.

## A candidate independent safety fragment

Define validity on a parsed source graph before calling any checker or
translator. This first proposal uses one unit, one explicit specification,
one nonempty state record, one init, one next, one state constraint and one
named invariant. Deadlock checking is on with no terminal exemption.
Reject extra requests, fairness, imports, recursion, views, symmetry and
other syntax at this boundary. The temporal experiment above is separate.

* Fields have type Bool, signed 64-bit Int or a declared finite enumeration
  of distinct nullary constructors. Use unique declarations and lexical
  nearest-binder lookup. Every reference must resolve uniquely in scope.
* Expressions are typed literals, variables, field reads, strict local lets,
  same-scalar equality, integer less-than, checked integer addition and
  subtraction, Boolean negation and short-circuit conjunction. Require
  representable literals and operands of the indicated types. A record
  result supplies every field exactly once at its declared type.
* Actions are record returns, strict local lets, Boolean require followed
  by an action, finite nonempty ordered alternatives and exhaustive enum
  matches with constructor arms and a final wildcard. Allow overlap with
  the wildcard. Init is closed. Next and both Boolean predicates bind only
  the current record at entry. Local bindings scope over their bodies.
* For a concrete first bound, allow up to eight fields, eight enum types,
  eight tags per type, 32 ASCII bytes per identifier, 256 syntax nodes
  including declarations and patterns, depth 16 counting the root as one,
  and eight alternatives per choice. Count each occurrence, including
  repeated subtrees. These proposed caps imply at most 2^512 states and
  at most 256 return leaves per action. They give no practical search
  budget. Derive translation fuel and generated-name bounds from syntax.
  Exhaustion inside the caps is a completeness counterexample.

Evaluate left to right in the lexical environment. Compute arithmetic over
integers and signal error outside signed 64-bit range at each operation.
Skip the right conjunct on false. A false require yields no candidates
and no error. An erroneous guard signals error. Only the first matching
arm runs, even if disabled. Concatenate alternatives in order and OR their
error bits. Any error invalidates the whole expansion for exploration.

For error-free init, evaluate the constraint on every candidate. Undefined
constraints are errors. Check the invariant even on excluded candidates.
Require at least one admitted initial state. Explore the least set containing
admitted initials and closed under admitted successors. At each reached
state check the invariant and evaluate next. An error-free empty raw list
is deadlock. Apply the same constraint and invariant checks to successors,
including the invariant on excluded successors. Never expand excluded
states. Predicate error and Boolean false are distinct observations.
Safety requires all these obligations. Preserve individual failures even
when several occur, without specifying which diagnostic prints first.

Expected discriminators use integer field n, initially zero, true constraint,
invariant n < 2 and a self-loop unless changed.

| Change | Required observation |
|---|---|
| Add a false-guarded alternative returning 2 | Only the self-loop remains |
| From 0, return 1 alongside a guard MAX + 1 < 0 (MAX is the largest Int) | Typed `([1], true)` and `NextC 0 1`, no source step, IR error |
| Constrain n < 0 | Invalid initialization, no admitted start |
| Add enum field initially A, match A with disabled arm then wildcard self-loop | Deadlock, no fallback |
| Return 1 and constrain n < 1 | Excluded successor, no deadlock |
| Return 2 | Genuine violation on 0 to 2, also checked if 2 is excluded |

### Theorem obligations

For every independently valid bounded graph, construct a successful typed
translation with exactly its init, next, constraint, deadlock setting and
identified invariant, with no dropped or unsupported requests. Prove the
actual translator returns it. [F0019](../F0019-surface-semantics.md)'s
`accept_iff` already assumes translation success.

Relate records fieldwise to typed values and decoded IR. Prove expression
value or error agreement. For init and next, prove source and `evalActionM`
agree on the ordered raw list and error bit even on mixed results. For the
bound export, prove `SpockIR.collect` signals an evaluation error iff that
bit is set, with no list on error. Prove limits absent under sufficient
resources and compare decoded lists only on success.

Transfer paths both ways only through error-free init and steps. Require
this alongside `InitC` and `NextC`, which ignore the bit. Preserve exclusions,
deadlock and predicate outcomes. Derive source safety iff typed `SafeC`
by path induction. Use `GlobalC` at init and `LocalC` at reachable states
to rule out expansion errors in the typed safety direction.
Prove IR safety equivalence separately. Lift violations by reconstructing
the error-free prefix and matching the final failure, including an expansion
error at its origin. Comparing translator outputs cannot supply these proofs.

## #273, evidence for one released invocation

Keep validation external to ordinary search. Start with exact explicit
exploration. An independent collector must bind an authenticated release
and an expected request to one run. Record a fresh run identifier, release
and executable SHA-256, build and backend identity, resolved source graph
(entry, logical paths, import edges and file bytes), selected declaration,
effective defaults, overrides, limits, arithmetic and optimization settings,
qualified property identity and body, exact exported IR, certificate or
trace, raw report bytes, schema version and exit status. Hash each artifact
with SHA-256 and seal a versioned, length-delimited manifest. Recompute from
independent inputs and captured outputs. A self-reported digest alone cannot
authenticate execution. Require one complete matching result, no unchecked
request, and explicit completion for a positive answer.

* For a violation, use [witness replay](../witness-replay.md). Decode full
  states. Require error-free raw initialization and each raw transition,
  defined constraints and the exact named failure. Require admission up to
  and including the endpoint except for a false invariant on an excluded
  raw successor or a singleton trace of an excluded raw initial state.
  Deadlock requires enabled checking, no terminal exemption and complete
  raw expansion yielding `([], false)`. Refusal or rejection proves no violation.
* For holds, independently evaluate the exact IR against a supplied finite
  state set. Check initialization without error, nonempty admitted starts,
  coverage of every admitted start, and every global obligation. For every
  member verify type, admission, invariant, complete raw expansion without
  error, deadlock policy and membership of every admitted successor. Check
  constraints and excluded candidates as above. A closed safe superset
  suffices by induction. Search counts cannot establish closure.
* Accept clean controls for each outcome. Then alter an imported byte,
  setting, property or executable, reuse stale IR or a prior run's report,
  truncate a path, drop a required initial or successor, cancel exploration,
  or flip the verdict or failure name. Require each to fail validation.
  Also reseal malformed semantic evidence in tests to exercise replay and
  closure past digest checks. Missing evidence or resource limits leave
  the answer unvalidated.

### What still needs trust

| Boundary | Residual assumption until discharged |
|---|---|
| Parsing | Bytes, imports and name resolution yield the intended graph |
| Export | Graph, settings, predicates and IR correspond to the actual run |
| Compilation | Release provenance and validator builds preserve reviewed code |
| Execution | Collector, runtime, hardware and validator execute faithfully |
| Optimization | Disable reductions initially or validate their correspondence separately |
| Reporting | Capture, decoding and display preserve identity, status and outcome |

Record the proof kernel, audited axiom dependencies and manifest integrity
assumptions too. External checking can remove reliance on search correctness
for the validated result. Without the source bridge it establishes at most
an IR result. It cannot certify every invocation of a binary.

## Decisions reserved for Josh

* Decided 2026-12-13: adopt this bounded first fragment. Widen it one construct
  at a time, with proof cases for each. Resolve any incompatible source
  semantics before claiming agreement.
* Decided 2026-12-13: for #273, record the residual trust explicitly for each
  invocation and discharge the trusted links one by one.
* Decided 2026-12-13: fold the 0.16 release scope into the 0.17 integration
  ([#282](https://github.com/vrai-lang/vrai/pull/282)), using freeze-and-exclude.
* Decided 2026-12-13: keep redb step 5 deferred.

No wording changes proposed now. Separately, Josh could later consider a
bounded C4 addition after both proofs, a C5 extension after reverse transfer,
or invocation-specific C1 wording after #273. Leave C2, C3 and C8 unchanged.
Follow [human review](../../REVIEW.md) for any change.

Stop on hidden errors, dropped obligations, weaker assertions, unexplained
corpus losses, new axioms or search slowdown. Publish the smallest unresolved
lemma and counterexample if a proof overruns. Keep checks experimental until
a breaking case and clean full-corpus CI are recorded.
