# F0029. Evidence-producing elaboration and compositional verification

Architecture decision and experiments for [#543](https://github.com/vrai-lang/vrai/issues/543).
Investigation base `fe7348d00`.

## Decision

**Adopt B as the frontend architecture.** Josh decided on 19 December
2026 to concentrate implementation on the replacement checker. The
whole-body, expression, statement, quantified and record recovery
lanes stay parked. The hard cutover governs where work goes now.
The currently reviewed entry point remains authoritative until M5.
Do not run a second campaign to finish recovery, or use it as a
fallback inside B.

Lean takes the raw Surface AST and checks it into structurally indexed
representations. Indices tie a result to the original occurrence,
lexical and declaration environment, expectation and result. Keep
resolved identities, specializations, ordered children, inference
schedule and conversions, including absence, where lowering can use
them directly. Carry proofs of correspondence and scope with those
decisions. Do not reconstruct them by looking backwards through the
final state. Plan for parameterized declarations and substitutions
from the start ([#517](https://github.com/vrai-lang/vrai/issues/517)).
Defer the separate certificate implementation
([#540](https://github.com/vrai-lang/vrai/issues/540)).

The production Rust checker and ordinary execution stay unchanged.
Certification is opt-in. Use pinned Lean core, no Mathlib or SMT.
Source semantics must be defined independently of evidence and
lowering. Keep the [F0028 obligations and controls](#obligations-that-cannot-move-into-hypotheses)
in full. In particular, derive a successful result for every in-scope
plain input, give the independent first reason for refusing any other
plain success, retain indexed requests and prove agreement in both
directions including faults and order. Failure to produce evidence is
never a new source limit. Keep unsupported verdicts visible and withhold
dependent claims. [F0020](F0020-lowering-validation.md) remains a
separate downstream obligation.

Use the frozen #440 and [#538](https://github.com/vrai-lang/vrai/issues/538)
work as semantic requirements, reusable results, regressions and a
reference implementation. Preserve `Reached` and its interface in that
reference. Retire recovery-specific proofs only when their last consumer
and the read or replay that necessitated them have gone, with evidence
that their observable guarantee survives. No change to a reviewed
claim or sign-off is made by this decision.

### Review and compatibility register

The [manifest](review/items.toml) and [reading packet](review/headline-claims.md)
govern. [REVIEW.md](../REVIEW.md) has human signatures for C1 and C4 at
this revision. This register names every signed item. Replace means
supply the new statement or definition and a crosswalk to the old
behavior. Compatibility means retain the statement and exhibit its
premises at the new boundary, or review its replacement if it changes.

| Claim and manifest items | Required evidence at cutover |
|---|---|
| C4 · `Frontend.tr`, `accept`, `accept_iff`, `accept_typed`, `tr_meaning_of_accept` | Replace the frontend link. Account for model enumeration, bindings and effect meaning. Require successful checking, lowering and applicable handle discipline. Prove accepted typing and connect the very same model to the verdict frontend. |
| C4 · `trFull`, `trModel`, `trModel_typed`, `trRefine` | Replace the lowering roots and typing bridge. Relate full results, ordered requests, refinement entries, failures and limits to the reference. |
| C4 · `entriesOf`, `ignoredKeys`, `ignoredOf`, `propsOf`, `fairOf`, `trFair` | Prove compatibility of extraction, order, unsupported entries, errors and fairness including fallback. An empty expansion cannot silently erase a request. |
| C4 · `ElabProps`, `checkElabProps_sound`, `propsBlocker`, `propsOn`, `checkElabProps` | Reconnect coverage, machine closure, constraints, safety and per-property verdicts, including unsupported siblings and refusals. |
| C1 · `OfElab`, `ElabSafe`, `ElabUnsafe`, `ElabSafeC` | Re-establish the application to B's meaning. Prove transfer for the same selected inputs, including constrained admission and negative outcomes. |
| C1 · `model`, `model.Init`, `model.Next`, `model.Holds`, `model.NotDead`, `model.Global`, `model.Local`, `model.Safe`, `safe_default`, `tt.reachable`, `tt.evalAction` | Retain the core definitions and results. Show that the new model supplies the same initial states, transitions, deadlock policy, predicates and default interpretation. |
| C1 · `InitC`, `InitOk`, `GlobalC`, `SafeC`, `LocalC`, `Quiet`, `Rep`, `rep_sound`, `refuteB_sound` | Retain the constrained, representation and refutation results. Recheck initial admission, constrained states and replay against B's output. |

**Obtain human review before changing C4.** A previous signature
does not transfer to a redefined meaning under the same name. Recheck the
packet, declarations, transitive meaning and manifest hashes. Only a
human can renew an affected signature, including C1 if changed. Audit
unsigned C2, C3, C5 and C6 for frontend applications, fairness, refinement,
validation and effect transfer. Keep C7 and the external pinned C8–C10
separate unless a dependency changes.

### Implementation plan

**Product acceptance.** A user writes a previously unseen distributed
protocol in Spock, supplies its invariants and requests certification.
They get a kernel-checked answer without anyone editing Vrai or writing
Lean. An unsupported or inconclusive response identifies a gap and
does not pass this test.

**Graduation order.** The M numbers below identify technical gates.
Use the following order for the remaining work.

| Stage | Required result |
|---|---|
| [Parametric pilot](https://github.com/vrai-lang/vrai/issues/517) | Prove one real corpus safety property for every admissible positive N with one generated proof. Refute a failing inductive obligation on the mutant. Keep fair liveness and ranking proofs as separate M7 work. |
| G0 · [Migration inventory](research/f0029-migration-inventory.md) ([#568](https://github.com/vrai-lang/vrai/issues/568)) | Review three lists. Identify experimental modules ready to move, those needing generalization with each missing piece named, and retiring legacy modules and proofs with the claim or gate that still depends on each. |
| G1 · [Unified certification driver](https://github.com/vrai-lang/vrai/issues/569) | Build on [strict certification and typed evidence reports](https://github.com/vrai-lang/vrai/issues/566). One opt-in interface chooses or accepts replay, finite certification, induction or parametric induction. Return a certified result, a certified counterexample, a specific unsupported reason or an inconclusive result naming the open obligation. Preserve ordinary Rust performance. |
| G2 · [M4c](https://github.com/vrai-lang/vrai/issues/548) | Expand to 42 with the unified driver first. Classify every failure and count manual fallbacks separately. |
| G3 · [M4.5](https://github.com/vrai-lang/vrai/issues/556) | Pass the blind ten-model finite challenge below. Also test generalization on fresh inductive and parametric inputs with user invariants, including failing obligations. Report these separately from the ten. |
| G4 · [M5 production replacement](https://github.com/vrai-lang/vrai/issues/549) | Close the replacement and compatibility gates below, including [SI-05](https://github.com/vrai-lang/vrai/issues/551), F0028 completeness and preservation, production differential and human review. |
| G5 · Per-capability graduation | Keep each capability experimental until its own supported scope, breaking control, clean full-corpus CI and applicable review gates are satisfied. Record what graduates and what remains opt-in. |

The [G0 cost comparison](research/f0029-migration-inventory.md#cost-and-decision)
estimates work through the first production graduation, a second
parametric safety family and a first fair leads-to proof. The inventory
also identifies the strict CLI dependency for G1. These estimates leave
the technical and review gates unchanged.

**G1 checkpoint 1.** The [approved proof-only policy and report boundary](research/f0029-unified-driver.md#checkpoint-1-fixed-instance-report-boundary)
allow an opt-in kernel proof without a Rust search. Keep #566 strict
unchanged. The report distinguishes finite closure from replay, gives
the semantic scope and records that Rust search did not run. The tests
at that checkpoint exercised process observations.

**G1 checkpoints 2 to 4.** The [experimental CLI and kernel adapter](research/f0029-unified-driver.md#checkpoint-2-cli-request-and-process-boundary)
now bind the independent request and select finite closure, replay,
fixed induction or positive-size parametric induction. The linked
measurements are guarded component checks.
The legacy strict path and the frozen M4b driver are unchanged.

**G1 checkpoints 5 and 6.** [Family replay and wider checks](research/f0029-unified-driver.md#checkpoint-5-family-replay)
cover the mutant at N = 2, rejection of the same edge on the original,
the finite and induction regression groups, process failures and a
108-run ordinary Rust comparison. The [installed G1 acceptance run](research/f0029-unified-driver.md#g1-installed-acceptance-and-product-test)
passed 43 cases at `9e22140b5` and 47 at `418800dd6`. Auto certified
the independent chain register in 35 states and replayed the early
acknowledgement violation. Forced induction initially refused direct
Boolean tests and integer ordering. The [fixed induction extension](research/f0029-unified-driver.md#fixed-induction-on-the-product-input)
proved the unchanged safe selection in the stock kernel at `ee8a163eb`
with all three user invariants and no search. The broken selection
left preservation open and retained its four-state replay.

**G2 baseline.** The [source list](research/f0029-g2-cohort.tsv) and
[driver-first protocol](research/f0029-g2.md) fix 26 prior and 16 new
selections. The source audit found all 42 among the 264 historical and
294 current identities. Each selection set has 70 invariant occurrences and
140 mandatory checks. A refusal-only rehearsal validated all 42 current
bindings and the accounting with no certification credit. The [rescored
host runs](research/f0029-g2.md#rescored-host-runs) agree on 14 automated
verdicts per snapshot, eight safe and six violations. Eleven reached
the state cap and 17 were unsupported. One of 16 new selections earned
credit. The [ranked frontend work](research/f0029-g2.md#ranked-frontend-work)
separates shared blockers from the raw refusal categories.

The [frontend rerun](research/f0029-g2.md#filtered-requests-and-17-row-rerun)
covered all 17 former refusals without changing the cohort. Guarded
components verified two closures and one replay. Fourteen reached the cap.
Use a fresh installed run for automated credit. Keep the bounded
follow-up on fixed induction separate from automatic strategy selection.

### Technical gates and measurements

| Milestone | Acceptance criterion | Measurement specific to this milestone |
|---|---|---|
| M0 · [Inventory](research/f0029-proof-inventory.md) | Classify the five parked families as retain, generalize, extract or retire. Identify external contracts, decisive counterexamples and the first producer target. | Pinned heads, mapped families, unclassified dependencies and regression cases. |
| M1 · Foundational elaborator | From arbitrary raw inputs in the covered grammar, derive structural evidence, correspondence to the original source and lexical scope agreement. Prove production from independent source premises and inversion of successful checks. No supplied matching source tree, checker-success premise for completeness, or client-provided scope proof. Reject bad dead arms and wrong bindings. | Covered rules, producer premises discharged, erased and retained decisions, actual successes and discriminating refusals. Review the missing producer theorem at 30–40 proof checkpoints. If inadequate, revise B before widening. |
| M2 · Compositional lowering | Use one provider for a callable body and a constant assignment. Derive child order, conversion presence and absence, scope, layout and fuel. Prove typed output and preservation. Hold out one specialization or probe and add it without weakening earlier results. | New obligations for the held-out case, existing proofs disturbed, remaining legacy reads and exact boundary failures. |
| M3 · First complete model | Derive both `lost_update` outcomes from general frontend proofs, including the one-process safety case and two-process violation with replay. Keep model-specific facts separate from reusable proofs. | Origins and order of retained requests, reachable behavior, failing trace and mutants killed, including swapped actions and dropped duplicate. |
| M4a · [First 26](https://github.com/vrai-lang/vrai/issues/548) | Expand from eight to 26. Close the B-tree frontend gap. Rebuild every cohort module and certificate at one revision before the pilot. | Give the revision, checked modules, verdicts, partials, first refusals, memory, time and trust. Keep initial safety separate from full safety. |
| M4b · [Finite certification pilot](https://github.com/vrai-lang/vrai/issues/558) | A generic driver using the stock kernel certifies five existing safe models and replays three existing violations at the correct property and fault classification. It also handles changed constants and domain sizes without generator changes, and certifies one unseen supported model supplied by an independent author. No model-specific Lean, frontend edits or imports of existing model-specific proof modules. Reject corrupted certificates and traces. | Report identities, expected and observed outcomes, changes to the inputs, provenance of the holdout, transitive imports, checked evidence, rejection controls, resources and automation counts. |
| M4c · [Expansion to 42](https://github.com/vrai-lang/vrai/issues/548) | Try the driver first on **every** new selection, then cover the remaining language under the F0028 stages. Record each driver failure as unsupported syntax, resource limit, missing generic machinery or model-specific reasoning. A hand-written fallback never counts as automated. | Count identities once and distinguish driver results, failures by class, manual results and open obligations. Report the pinned 264 and current corpus separately, including refusals, missing requests, unproved results and coverage per family. |
| M4.5 · [Automated certification](https://github.com/vrai-lang/vrai/issues/556) | After the 42-model cohort and before M5, pass the blind ten-model challenge below with the opt-in driver. | Per round report certification coverage, models requiring zero model-specific Lean, peak RSS, wall time, artifact size and trusted assumptions. |
| M5 · Production replacement | Establish compatibility or explicitly reviewed changes for the register. Prove general specialization independence as **SI-05** ([#551](https://github.com/vrai-lang/vrai/issues/551)). Adding an unrelated well-formed specialization while leaving the original declaration and its dependencies unchanged must preserve the original specialization’s translation semantics. Account for values, faults, refusals and model verdicts at the original requests. Tests for isolated, combined, reordered and repeated instances and the three #551 corruptions supplement the general theorem. SI-05 remains open. Repeat the full corpus and seeded fuzz verdict differential against production with no unresolved differences. Complete the F0028 gates for the exposed scope, obtain human review and remove obsolete dependencies before deleting recovery code. Require breaking controls and clean full-corpus CI before public exposure. | Item-by-item disposition, remaining call sites, signature status, independence theorem and #551 mutation results, per-family comparison totals and differences, end-to-end costs and disabled-path Rust comparison. |
| M6 · [User-supplied inductive invariants](https://github.com/vrai-lang/vrai/issues/557) | Fix supported invariant and expression families before implementation. Generate initialization, step preservation and safety obligations from surface invariants. Discharge them with checked proofs and report each unresolved obligation. Invariant discovery is outside scope. | Count generated, discharged and open obligations by family. Exercise failing obligations. Use the hand proofs for Bakery, Bosco, Chameneos and the snapshot store as references. |
| M7 · [Parametric verification](https://github.com/vrai-lang/vrai/issues/517) | Link user-supplied invariants and rankings to the source and prove safety and fair liveness for every N in a documented family, one family at a time, in Lean without SMT. Prove one corpus model and reject a noninductive mutant with the failing obligation. | Report quantified parameters, domain restrictions, fairness assumptions, ranking and invariant obligations, counterexamples and trust per family. Count finite instances separately. |

M4a and M4b precede the G2 expansion. Each input gets a proved
result or a justified account of the first refusal or unresolved
obligation. Repeat the production differential below on all previous
families as each family widens. The pilot holdout is separate from the
blind ten-model challenge. Commit the challenge protocol before writing
the shared driver. M4.5 establishes automated **finite** certification
before [M5 production replacement](https://github.com/vrai-lang/vrai/issues/549).
The pilot and G3 generalization tests exercise M6 and M7. Further
fixed-size expansion and the rest of M7, including fair liveness, are
independent of production replacement. All earlier completeness,
preservation, review and compatibility requirements remain in force.

**Stopping rule.** When repeated attempts yield no new evidence, stop that
line of work. Record the limitation, revision, minimal reproducer, observed
failure or open obligation and resource measurements. Escalate for a
decision before spending more effort on it. Keep the input in the counts
and continue independent work.

**M4b pilot.** Use the same opt-in finite path on every input. Start
from the raw Surface export and selected model, without a model-name
dispatch table. Search and quotation can propose evidence. Require the
stock kernel to check the selected input, typing, loading, preservation
and actual closure or trace. Check initial nonemptiness, all generated
and declared predicates, ordered occurrence indices, enabled deadlock
policy and faults. Keep false predicates distinct from errors and
deadlocks. Check earlier observations and fault freedom when claiming
an invariant violation. Bind the result to the input and refuse mismatched
evidence. Inspect transitive imports. Use separate inputs for the changed
constants, changed domain and independent holdout, outside the five and
three counts. Report failures and exact checks even if the pilot misses
its target. Keep the F0028 gates and human review for production.

**Blind protocol for [#556](https://github.com/vrai-lang/vrai/issues/556).**
This is a separate round after M4c. Before authoring, record the frontend
and driver commits, accepted source grammar, command, toolchain, evidence
format and fixed resource limits. Freeze both commits for the round.
An independent author records a manifest of ten fresh in-scope inputs
with hashes, expected verdicts and properties or faults before the
implementer sees the suite. Cover each required feature below, with both
positive and negative outcomes. Exclude pilot and development examples.
No tuning after reveal. Run every input in a clean directory with the
same driver, save artifacts and resource logs, and record failures even
when the expected property is proved by other means. A separate reviewer
rechecks the artifacts against the frozen sources and corrupts at least
one valid safety certificate and one trace. Verify that the corruptions
fail for the intended semantic reason. Failure of the independent check
also fails the round.

The set exercises concurrency, collections, generic functions, multiple
starts, conversions, generated predicates and deliberate violations. Fix
the expected outcomes before the run. Keep every model in the denominator
and forbid substitutions after seeing results. Passing requires all ten
expected verdicts with zero model-specific Lean and zero model-specific
frontend changes. Independently check the artifacts and verify rejection
of corrupted certificates and traces. Minimize each failure into a
regression, repair the general abstraction and repeat on a fresh holdout.

**M4.5 driver.** An experimental flag selects a driver that chooses a strategy, generates
the certificate or trace and checks it with stock Lean, reusing the
integrated frontend, [chunked checking](https://github.com/vrai-lang/vrai/issues/553)
and replay. Ordinary Rust checking stays unchanged. Return one of four
outcomes, counting each separately.

* Certified safe.
* Certified violation with a replayable trace.
* Unsupported, identifying the first specific reason.
* Inconclusive, naming the exhausted resource or remaining obligation.

For every batch from M4 onward, report how many models required zero
model-specific Lean. Count even a hand-written application theorem as
model-specific Lean. At `c6b223e16`, **0 of 23** full verdicts meet that
automation test. User-supplied inductive obligations belong to M6.

At **every** milestone report the semantic guarantees and residual
premises, formerly necessary obligations eliminated, new obligations
per added construct, existing proof declarations modified, corpus
coverage and negative controls, compilation time, peak memory and
remaining trusted assumptions. Give the exact revision, checks and
skips. Separate theorem evidence, observed executions and estimates.
An unmeasured cost stays unmeasured. Review proof milestones independently.

**How to establish verdict compatibility.** B replaces the Lean checker.
Its correspondence theorem relates raw source rules to its own checked
trees. That theorem alone says nothing about equivalence to today's
production verdicts. Keep the unmodified implementation at an identified
revision as a test oracle. For each family as it widens, and again at M5,

1. Run both frontends on identical exported inputs, choices of model,
   options and limits. Record revisions, input identities, toolchain,
   generator revisions and seeds. Include the pinned and current corpora,
   general fuzz inputs and directed generators for the new rules. Include
   known successes, failures, and mutants that must change a verdict.
   Count actual exercises of the family, skips and unsupported inputs.
   An always-refusing implementation must fail the comparison.
2. Compare plain and recording outcomes separately. Check first diagnostic
   or refusal, resolved owner and specialization, result and recorded
   types, conversions including absence, probe and visit order, and both
   sides of resource bounds. Compare path resolution spans separately
   from expression spans, with the exact unit and instance keys. Require
   a refusal on conflicting recordings even if plain checking succeeds.
3. Where applicable compare ordered requests including duplicates,
   unsupported entries, constraints, safety, liveness and refinement
   verdicts, faults and replayed counterexamples. Retain the differential
   against unchanged Rust on their shared behavior. A matching aggregate
   pass count cannot establish agreement per request.
4. Minimize every difference, keep a regression, and record the cause,
   affected guarantee and disposition. Fix it or obtain explicit review
   of the change before cutover. Report untested behavior separately.
   Finite tests establish observed agreement only. Keep the independent
   F0028 proofs and the signed-statement obligations above, including
   human review for any C4 change.

### M1. Production from raw expressions

**The two client obligations in 3b are discharged for this grammar.**
[Raw](../formal/experimental/f0029/Raw.lean) defines the independent
`Reads Γ w e t i` relation on actual `Surface.Expr` trees. It gives a
source interpretation `i` at exact Surface fragment type `t` under
lexical scope `Γ` and optional expectation `w`. Source evaluation uses
`Input.eval` without calling checking, evidence projections or lowering.
The scalar compatibility and sibling-type rules are shared definitions.
The source characterization of subtrees needing context is inductive.

[Producer](../formal/experimental/f0029/Producer.lean) checks raw nodes
directly. `Checked Γ w e t` indexes children by the actual occurrence,
expectation and scope. It retains the distinction between literal retyping,
dynamic checking and no conversion, both mixed join directions, and which
arm supplied context. Lookup equations and compatibility proofs erase.
`lower` projects the tree to 3b's `Plan` and emits TypedTLA directly.
There is no source comparison or lookup in a final span table. The old
checker is used only by tests. The experimental entry point `compile`
computes a structural depth before checking. This costs another traversal.

[Production](../formal/experimental/f0029/Production.lean) proves the following
for arbitrary expressions, expectations and open lexical environments.

* `Reads.complete` constructs evidence at every depth at least `depth e`.
  `produce_iff` gives both directions at that bound with the same source
  interpretation. `Reads.unique` fixes both type and interpretation.
  `compile_iff` equates executable success at a type with existence of
  a derivation. No success, evidence match or fuel proof from the caller.
* `Checked.origin` and `Checked.scoped` supply the original raw derivation
  and lexical lookup agreement. `compiled` turns success into an actual
  source witness, core typing and an iff on evaluation results for every
  runtime environment, faults included. It uses `Plan.typed` and
  `Plan.preserves` unchanged. Integer agreement here concerns checked
  64-bit literals, including the bounded unary spelling, with no general
  arithmetic result.

| Added form | New obligations |
|---|---|
| Int, Nat and Bool | Separate signed literals from unary magnitudes below 2⁶³. Reject both spellings of a negative Nat even in a dead arm. Distinguish retyping zero and dynamically checking negated zero. |
| Single-name paths, empty blocks and single unannotated scalar lets, recursively nested | Resolve the nearest lexical binding, check the RHS before extending, commute type erasure with extension and restore the incoming scope for siblings. |
| Value conditionals with empty then statement lists and a mandatory else | Check both arms and Boolean guard, join Nat with Int in either orientation, retain absence and narrowing, and justify the child maximum plus one. |
| Empty and singleton integer-literal sequences | Establish context from a later arm or final else and preserve lexical emission order. The first implementation missed wrapped and nested empty subtrees. Both failing controls now pass with `needs_iff` and `delayed_iff` and changes to two new proof bodies, `Order.hints` and `arms_complete`. |

**Observed controls.** [ProducerControls](../formal/experimental/f0029/ProducerControls.lean)
has 28 executable guards, including 14 evaluation outcomes, a bound of
three versus two for shadowing, unbound and mistyped dead arms, and a
strict unused binding that faults. Two theorems exclude dropping the
required Int-to-Nat check and inserting a spurious one on a Nat read.

For 28 focused inputs (16 successes, 12 rejections), acceptance and
result type agree with the unpatched reference in both modes with
distinct expression keys and in plain mode with identical keys. With
identical keys and recording enabled, 10 of 28 differ. Each is a plain
success where recording diagnoses two types at one span. These are
recording refusals. The tests assert those exact cases and diagnostics.
Separating expression keys did not separate all path resolution keys
or establish absence of resolution conflicts. Two additional controls
deliberately expose plain successes outside M1. The reference accepts
an empty sequence expected at Bool and unary negation of the magnitude
2⁶³ expected at no particular type. M1 refuses both.

**Boundary.** This is a new B producer for a fragment. The old checker
copy and its 3b premises are unchanged. The local environment is input,
not derived from graph declarations. M1 uses recursive suffixes, checks
the guard before scheduling arms and does not reproduce the flat
checker's complete visit order or diagnostics. It proves neither full
reference equivalence nor `SiteConflict`. There is no model refusal
classification in an expression returning `none`. M2 must derive owner,
specialization, provider scope, layout and production fuel, test an unseen
probe or specialization and share the result across both callers.
No whole-model, corpus or fuzz coverage is added. No Rust execution
change or runtime speed claim.

**Review.** scalar35 requested changes at `f75e0cb5f` and found the
representation adequate to widen to M2. The sole blocker was the M0
exclusive endpoint example. [The correction](research/f0029-proof-inventory.md)
at `933034f8f` distinguishes overflow at 2⁶³ from fuel exhaustion and
success with the upper bound one lower. The suffix, scheduling and
resolution controls below address the follow-up observations.

**Measurement and reproduction.** Use
[`experimental-foundation`](../formal/experimental/f0029/justfile) with
the absolute delivery-v2 lane runner and an empty absolute scratch
directory. I syntax-checked the dry run and ran its 26 module checks
individually through `lane_lean.py` on stock Lean 4.37.0, one thread,
16 GiB cap, in a fresh directory. The final six compiled with warnings
as errors. The unmodified reference Expr emitted unused-variable warnings.
Guard receipts total 37.68 s wall time with a largest process peak of
588.2 MiB. For the four new modules alone the corresponding numbers are
3.82 s and 332.4 MiB. These are compilation measurements.

The four modules add 666 Lean lines including controls, 12 proof
declarations and two negative theorems. Zero earlier proof edits.
All 14 axiom reports use only `propext`, `Classical.choice` and
`Quot.sound` or a subset. Trust remains in the Lean kernel, the choice
of source rules and, for executions, the compiler and runtime. Parsing
and export precede the theorem. No SMT, Mathlib, full Pipeline build,
hosted differential, Rust checks or benchmark in M1.

### M1 follow-up. Shared declaration provider

[Provider](../formal/experimental/f0029/Provider.lean) reads a declaration
by a source selector and request. It derives fresh locals, checks duplicate
parameters and decodes scalar types before calling M1's unchanged
`compile`. Neither checking nor lowering takes a row callback. The
source claim is relative to the same raw selection and scalar decoding
rules. It does not assert equivalence with production name resolution.

**Six shared obligations** took 154 lines including definitions and proofs.
`scope_iff` relates rebuilding locals to the declarative parameter list.
`prepare_iff` binds the selected source, locals and declared type together.
`provide_iff` gives both directions of acceptance. `fits_shape` and
`declared_shape` justify the declared core layout even where a Nat is
returned as Int. The latter adds one induction over source rules.
`provided` derives provenance, a source witness, declared typing and
bidirectional evaluation agreement, including faults. It reuses the
M1 structural bound, source and scope proofs.

**Callable first.** [Callable](../formal/experimental/f0029/Callable.lean)
adds an eight-line selector for a concrete inherent associated function
and one proof, `callable_origin`. It traces the result to the file, item,
impl owner, member position and name, actual formals, result syntax and
body tail. The raw graph index is a source file position. The owner
selects the declaration and hence the signature. The producer does not
need a callable-specific conditional adapter. No self parameter, trait,
generic, outer statement list, whole-graph validation or dispatch proof
is covered. [Controls](../formal/experimental/f0029/CallableControls.lean)
use positional values for testing. The theorem is for all runtime
environments, without a theorem about argument evaluation.

At M1 base `f75e0cb5f`, this adds 47 callable lines and 75 test lines
beyond the shared module. Fifteen guards passed. Two owners share
the same name, body, spans and arguments. Returning a selected negative
Int through Nat faults under A and returns −1 through Int under B.
The other paths return 5. Wrong owner, item, name, file, unit, member,
duplicate, missing or mistyped parameter, wrong return and action
all fail. Seven new theorems, zero previous proof edits, zero new
conditional translation proofs. The three additional guarded Lean
checks took 0.71 s summed wall time and peaked at 273.0 MiB.

### M2. Constant assignment and production row controls

**Second consumer.** [Constant](../formal/experimental/f0029/Constant.lean)
selects a direct initializer by file, item and name, with no parameters.
`assignment_origin` recovers that exact declaration and proves its
lexical scope empty. `assigned` specializes `provided` to closed typing
and evaluation in the empty runtime environment. These are the only
two new obligations for the second consumer. No changes to the shared
provider, callable, M1 proofs or translation. [Eleven guards](../formal/experimental/f0029/ConstantControls.lean)
reuse the callable conditional under four local bindings. The same
tree without the bindings fails. A selected negative Int faults at Nat
and succeeds at Int. Missing, mistyped and misidentified declarations
and a negative literal assigned to Nat fail.

**Flattening and scheduling.** [RowAccount](../formal/experimental/f0029/RowAccount.lean)
projects a reference schedule, conversion sites and depth costs from
`Checked`. The comparison driver invokes the same producer separately
to inspect its evidence. The normal `provide` path still lowers directly.
The reference [collects the chain](../formal/Surface/Surface/Check/Expr.lean#L2095-L2143),
can check a later seed before the first guard and stamps every suffix
with the outer type. M1 checks the guard first and recursively types
each suffix. For `if p { x } else if q { n } else { n }` with `x : Int`
and `n : Nat`, M1's suffix is Nat. The reference stamp is Int. The
projection keeps both, with no conversion anywhere in that example.

Four new proof declarations cover the projection. `stamp_layout` shows
that the two types of each projected row have equal core layouts.
`moveSeed`, `seeded_perm` and `Chain.order_perm` prove that rescheduling
preserves all visits with multiplicity. This does not prove the projected
order equal to the reference implementation. The tests compare the
reference's actual typed visits, stamps and conversion table, including
absence. They separate expression, binder and path spans. Aliasing just
the paths of `x` and `n` leaves the expression types intact and sets
`resClash` at `(none,0,99,100)`. A successful local check with this
conflict requires refusal at the recording boundary. Neither a last
writer nor a successful structural check resolves it.

**Observed reference bounds.** [RowControls](../formal/experimental/f0029/RowControls.lean)
and [ProbeControls](../formal/experimental/f0029/ProbeControls.lean) run
the unmodified reference with the corresponding local scopes. The
callable uses `blockAt` and `trBlockAt`, the constant uses `exprAt`
and `trDest`, and the probes use `exprAt` and `tr`. Each pair succeeds
at the projected budgets and fails one below with the depth and fuel
errors respectively. Translation also succeeds at 1,000.

| Case | Checker depth | Translator fuel | Distinguishing observation |
|---|---:|---:|---|
| Reversed callable join above | 10 | 9 | Visits 2,3,5,6,7,1. Both row stamps Int. |
| Callable returning Nat with `x` in the second then arm | 10 | 10 | Only site 6 narrows. [Re-entering translation](../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L257-L274) costs one. |
| Closed constant returning Nat | 25 | 22 | Both integer locals inferred Int. Exactly 3,6,7 narrow. Both row stamps Nat. |
| Empty, singleton, empty | 12 | 9 | Visits 8,6,2,3,5,7,1. The singleton is checked once. |
| Held-out empty, empty, block around singleton | 11 | 10 | Visits 8,7,2,3,5,6,1. Checking strips wrapper 9, lowering still pays for it. |

The held-out probe added three guards and zero proof or producer edits.
It exercises expression scheduling only. Two guards keep the current
failure to bind a sequence-valued RHS explicit in both consumers.
The proved producer bound remains M1's structural depth. Reference
costs above are observations under ordinary nonconflicting keys, fresh
translation contexts and small chains. No general theorem covers the
reference recursion or loop limits, diagnostic order, or `SiteConflict`.

**Measurements.** From `f75e0cb5f` through `c77d87c58`, the eight added Lean modules total
714 lines, 37 guards (15 callable, 11 constant, 8 row and 3 probe)
and 13 proof declarations (6 shared, 1 callable, 2 constant and
4 projection). Zero edits to earlier proofs. All 13 axiom reports
use only `propext`, `Classical.choice`, `Quot.sound` or a subset.
Use [`experimental-row-controls`](../formal/experimental/f0029/justfile)
with the same arguments as M1. I syntax-checked the dry run and checked
the module order. I ran the individual guarded module checks under the
M1 settings, warnings as errors for all eight. They took 1.94 s summed
wall time, largest process peak 347.5 MiB. The 73 additional unmodified
reference dependencies through `Pipeline.Surface.Tr.Expr` took 55.70 s
and 1,109.4 MiB. No full Pipeline build, corpus or fuzz run, runtime
benchmark, Rust change or reviewed-statement change.

### M2. Held-out specialization and an order-dependent reference failure

[Specialization](../formal/experimental/f0029/Specialization.lean)
adds one selector for an inherent `impl<T> Box<T>` with an associated
function returning `T`. The request supplies a raw type argument.
Substitute it at bare occurrences of the binder in the formals and
result. Use the existing `provide`, `provide_iff` and `provided` for
checking, lowering, acceptance, typing and preservation. The one new
obligation, `specialization_origin`, relates the owner, binder, member,
instantiated scope, destination and exact body to the source. The second
case below required generalizing that new proof from concrete formals
to substituted formals. Zero edits to any proof or producer at
`c77d87c58`. No adapter for conditionals.

[SpecializationControls](../formal/experimental/f0029/SpecializationControls.lean)
give the unmodified reference the same raw struct and impl items. Starting
with two units and explicit requests, `declareTypes`, `declareCallables`,
`instGeneric`, `ensureMono` and `drainPending` build the instance identities,
signatures, substitutions and checked bodies. For Nat and Int versions of
the deeper conditional, the reference keys the root types, path resolutions
and conversion by instance. Only the Nat instance converts site 6.
The minimum observed block translation budgets are 10 and 9 respectively.
The selected −1 faults for Nat and survives for Int, in either queue order.
Moving the one conversion to the other key flips both outcomes.

**A shared suffix can break translation.** The [flattening loop](../formal/Surface/Surface/Check/Expr.lean#L2133-L2143)
writes the suffix to ordinary `tyAt` even inside an instance. Neither
instance has that suffix in `monoTy`. The [translator lookup](../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L85-L93)
therefore sees the last writer. Nat and Int share a layout, masking the
difference in the first case. [LayoutControls](../formal/experimental/f0029/LayoutControls.lean)
use `if p { x } else if q { y } else { z }` with all three values of type
`T`. Bool and Int need different layouts. Plain and recording checks
succeed in both orders, with neither `monoClash` nor `resClash` set.
At fuel 1,000 the first instance fails with
`translator: a block has the wrong type`.

| Queue | Ordinary suffix at unit 1, span [4,5) | Bool result | Int result |
|---|---|---|---|
| Bool then Int | Int | Translation error | −1 |
| Int then Bool | Bool | true | Translation error |

In each run inserting **only** the missing keyed suffix of the first
instance into a copy of the state restores both results. Corrupting a
root type breaks translation. Inserting a spurious fallback narrowing
changes −1 to a fault. B keeps the two suffixes separate and produces
true and −1 directly, without repairs or a historical table.

This is a declaration-level compatibility difference to resolve before
M5. Keep it as a regression. A translation error on its own cannot
justify an F0028 refusal. Establish reachability and the applicable
source classification before claiming an end-to-end verdict difference.
These tests supply the units, requested instances and translator locals.
They do not establish parsing, graph loading, call-site inference,
general substitution, dispatch, whole-model acceptance or Rust behavior.
Production and the reviewed claims remain unchanged.

**Increment.** Three more modules, 249 Lean lines, 18 guards, one new
proof. The guarded checks with warnings as errors took 0.90 s summed
wall time and peaked at 350.8 MiB. The new axiom report lists only
`propext`, `Classical.choice` and `Quot.sound`. The same
`experimental-row-controls` recipe now includes these cases. M2 including
the shared provider totals 11 modules, 963 lines, 55 guards, 14 new
proof declarations, zero edits to earlier proofs and 2.85 s of module
checks excluding dependencies.

**Review.** scalar35 marked `c11ec548f` READY to widen to M3. Three
follow-up guards in [ProbeControls](../formal/experimental/f0029/ProbeControls.lean)
retain a known order difference. With a local `None : Int`, the raw
`let z = if p { None } else { 7 }; z` succeeds at Int in both reference
modes. The path resolves to the local. M1 returns 19 or 7 for the two
guard values with `None` bound to 19. The [reference context probe](../formal/Surface/Surface/Check/Expr.lean#L168-L189)
uses the spelling before lexical lookup, so its visits are 4,2,3,1,5,6.
M1's projection gives 2,3,4,1,5,6. Requiring agreement failed. The
test now checks both exact orders and the mismatch. The schedule
permutation theorem cannot justify using this projection for production
order or diagnostics. M3 does not depend on that projection.

### M3. Raw model selection checkpoint

For [#548](https://github.com/vrai-lang/vrai/issues/548), start at
[the exported graph](../formal/Pipeline/Pipeline/Surface/GenG/LostUpdate.lean).
[Frame](../formal/experimental/f0029/Frame.lean) accepts a single entry
file containing a unique model of the requested name, without inheritance,
with an atom binding, init, next, an invariant sequence and an explicit
deadlock policy in that order. It ignores exporter verdicts. Six new
proofs cover references, lists, reconstruction of every entry and span,
selection, production and retention at each original request index.
`produce_iff` characterizes exactly this frame syntax. It says nothing
yet about declarations, atom validity or body semantics. The unsupported
branch is not a proved F0028 refusal.

[Three controls](../formal/experimental/f0029/FrameControls.lean)
cover both raw models, duplicates, missing and extra entries, absent
and ambiguous model names, wrong entry path, false metadata and the
swapped actions. The latter reports `next` at index 1 with its original
span. No prior proof edits. The two new modules compiled through the
guard in 0.72 s combined with a peak of 286.3 MiB. All six axiom reports
use only the three standard axioms or a subset. The
[`experimental-frame` recipe](../formal/experimental/f0029/justfile)
uses the M1 arguments. Its dry run passed syntax checking. I checked
the modules individually against stock Lean 4.37.0.

**Continuation.** From `Frame.Checked`, derive signatures and layouts
from the source declarations, check every action and predicate, and
lower those same bodies. Prove agreement with independent source
semantics. Apply the general safety and replay results to the produced
model. Require a fault-free trace where both processes read zero and
the retained invariant is false. Neither existing hand-built core
models nor verdicts from the old checker establish this connection.
No end-to-end verdict is claimed at this checkpoint.

### M3. Expression and action preservation

[Source rules](../formal/experimental/f0029/ModelSource.lean) interpret
resolved field positions, three nullary constructors, atom quantification,
map comprehension, lookup, update and length, checked addition, equality,
implication, requirements, strict calls and ordered choices. They share
values, environments and finite collection operations with the core.
[Checking](../formal/experimental/f0029/ModelEvidence.lean) returns trees
indexed by source term, scope and type. Two completeness proofs build
evidence for every derivation. [Lowering](../formal/experimental/f0029/ModelLower.lean)
consumes it. Two typing and two preservation theorems hold for arbitrary
contexts, environments and domain sizes. They preserve faults as well as
candidate order and multiplicity. Nine supporting proofs include
idempotence of set canonicalization for map length.

This adds 15 proofs and 22 controls in 460 lines, with no edits to earlier
proofs. The six new modules passed individually under the lane guard in
2.61 s combined, peak 298.5 MiB. Seven axiom reports contain only standard
Lean axioms or none. The `experimental-machine` recipe uses the M1 arguments.
Controls include overflow, short circuiting, disabled guards, rejection of
a mistyped dead branch and a choice that both succeeds and faults. These
proofs start after name resolution. Raw declaration resolution, whole-model
typing and both verdicts remain separate obligations.

### M3. Raw declarations and whole-model meaning

[Resolution](../formal/experimental/f0029/ModelResolve.lean) takes the
selected frame and file. The source fragment has one atom family with
nonempty distinct labels, three nullary constructors, one record with
scalar or atom-map fields and an inherent implementation. Its initializer
constructs a full record. Its dispatcher ranges over the atom domain
and chooses between two unary action calls. Helpers have one guard and
a record update. Predicates return Bool. Names, arity, types, binders,
field positions, arguments, alternatives and the ordered nonempty
invariant requests come from the graph. Only a closed set of shapes
resolves. A failed match is an experimental gap, never an F0028 reason
to refuse an otherwise supported input.

[Checking](../formal/experimental/f0029/ModelCheck.lean) checks every
helper and predicate, including unrequested declarations. Six proofs
connect each source index to its declaration and establish production
for every derivation of a resolved source. Resolution itself is the
shared definition of source binding and layout. Its agreement with
production name and layout rules is still open. Inline calls recheck
the resolved helper under the caller extension. This costs duplicate
work, but free names are rejected in the callee before insertion.

[Eleven more proofs](../formal/experimental/f0029/ModelMeaning.lean)
cover whole-model typing, observations by index, initial and successor
outcomes, reachability relations and `Safe ↔ Source.safe`. The proofs
consume the indexed derivation directly, with no recovery from recordings
and no user-supplied correspondence premise. They preserve the policy
even when deadlock detection is off. No prior proofs edited. The five
modules add 552 lines and 20 guards, passed in 1.57 s combined, peak
301.8 MiB. All nine axiom reports use only standard Lean axioms. A
reject-all resolver failed the positive raw graph control. Mutants cover
duplicate fields, missing methods, accidental capture, a malformed
unused predicate, wrong owners, reordered fields, empty domains and a
request repeated around a different predicate. Both exported models
produce typed models. Concrete verdicts are the next check.

### M3. Both lost-update verdicts and replay

**Kernel results.** [The two application theorems](../formal/experimental/f0029/LostUpdate.lean)
start at a [quoted Surface graph](../formal/experimental/f0029/LostUpdateInput.lean).
They fix the selected model, labels, both action keys, deadlock policy
and the entire invariant list to the single `State::no_lost_update`
request. They exhibit successful production and typing. All closed
decisions use `decide +kernel`. The general
[verdict proofs](../formal/experimental/f0029/ModelVerdicts.lean)
apply `verifyK_sound`, `checkTree_reach`, `isTraceB_sound`,
`replay_violation` and `replay_refutes` to that same model. Search
fuel is 32. A failed safety check alone establishes no violation.

| Scenario | What is proved |
|---|---|
| M3-1 · `one_proc` | Core and source safety. Exactly three reachable states, Read with x = 0, Write with x = 0, Done with x = 1. Register zero throughout. The checked tree bounds the set from above and the concrete trace visits every member. The source invariant is true in each. |
| M3-2 · `two_procs` | `findBad` returns the specified five states. In time order b reads zero, a reads zero, b writes one, a writes one. Both end Done with x = 1. Replay at index zero gives a reachable violation of that occurrence in source and core, refuting both safety claims. The initial action and every step evaluation are fault-free, all predicates return Booleans and every earlier observation is true. |
| M3-3 · Discrimination | [Controls](../formal/experimental/f0029/LostUpdateControls.lean) distinguish omission of a middle state, a forged final value, the wrong model or index, a dropped duplicate, swapped entry order, swapped action references, arithmetic overflow, too little search fuel, an altered increment, constant predicates and reversed field layout. Dropping one of two requests still refutes safety and fails the retention test. |

**Boundary.** The Rust parser, export, JSON decoding and quotation identify
the raw input outside the theorem. The checked-in graph matches the current
export in all fields except the root directory. Source and core share
values and primitive collection operations. M3 adds a resolved first-order
language for this family. It does not yet integrate the separate M1/M2
conditional and specialization producers. No legacy checker or translation
is called in the verdict path. General compatibility, the full F0028
refusal catalog, production fuel and C4 replacement remain open.

**Observed differential.** [The oracle](../formal/experimental/f0029/LostUpdateDifferential.lean)
uses unmodified `Surface.Check.checkModel` in both modes and recorded
`Tr.trModel` at the branch base of this step (`fbaa92414`). Both modes
must accept, both translations must succeed and state types must agree.
It compares initial outcomes, the search state lists, ordered successors
and faults, ordered invariant results at every listed state, policy,
safety verification, failing trace and replay classifications. The two
searches listed 3 and 13 states. Zero differences on 140 directed
selections, comprising both originals, five mutations of both models,
and 64 generated initial-value and increment pairs (seeds 0–63) for both.
Separately, both reordered-entry cases are accepted by production and
refused by M3 with `Order`, as anticipated in F0028. This is a coverage
gap. No claim of identical diagnostics, type recordings or schedules.

| [Census](../formal/experimental/f0029/ModelCensus.lean) input | Plain / recording successes | Compared | Outside M3 |
|---|---:|---:|---:|
| Current 294 | 274 / 274 | 2 | 292 |
| Pinned 264 using today's checker | 186 / 186 | 2 | 262 |
| Existing fuzz 200 | 113 / 113 | 0 | 200 |
| Existing focused 64 | 48 / 48 | 0 | 64 |

The same two identities matched in both corpora. Never add those counts.
No admission credit for skips. The empty fuzz intersection is why the
directed family is necessary.

**Cost and reproduction.** Six new general proofs and two applications,
zero edits to earlier proofs. The entire M3 model path adds 46 theorems,
68 guards and 1,662 lines in 19 Lean modules, including inputs and tests.
The final guarded rerun took 9.10 s summed module time, peak 621.2 MiB
with dependencies prebuilt. All 26 axiom reports use at most `propext`,
`Classical.choice` and `Quot.sound`. The separate scan took 4.94 s,
peak 580.4 MiB. [Recipes](../formal/experimental/f0029/justfile)
`experimental-machine` and `experimental-machine-census` take the lane
runner and module directory. The census also takes the earlier study
and suffix directories. I checked the recipes with dry runs and shell
syntax checks and invoked Lean modules directly through the lane runner
on 4.37.0, one job, 16 GiB cap, warnings fatal for the experiment.
The additional production dependency `Tr.Model` reports an existing
unused variable warning at line 47. No Rust changes, full Pipeline build,
CI, public exposure or reviewed statement changes.

An internal check of the stock audit and bounded M3 proofs at
`90c10548b` flagged the separate #550 recipe below. A second guarded
run was blocked before Lean started. Only fleet reviews count toward
independent milestone acceptance.

### Corpus reachability of [#550](https://github.com/vrai-lang/vrai/issues/550)

**No observed hit.** At `6dba394d6` I traced every write in the
flattened suffix loop, including attempts before a later refusal.
Neither run reached the write in an instance or synthetic body.
The two-instance positive control recorded both writes to unit 1,
span [4,5) and reproduced the wrong-block error and single-stamp repair.

| Input sources | Files | Models | Plain and recording accepted, each | Refused, each | Suffix writes | Models writing | Instance or synthetic |
|---|---:|---:|---:|---:|---:|---:|---:|
| Current specs and examples | 166 | 294 | 274 | 20 | 49 | 32 | 0 |
| Archived at `8fa28feb6` | 153 | 264 | 186 | 78 | 35 | 25 | 0 |

The archive matches all 264 [inventory](../research/translation-gaps/README.md)
identities. Both runs use today's exporter and Lean checker. Historical
acceptance counts need not recur. The current corpus also contains every
pinned identity. Its exported bytes matched the 3b input. For each corpus,
the unmodified and traced checker snapshots matched byte for byte in both
modes, including diagnostics and all tables compared in 3b. This checks
reachability in these executions only. It cannot exclude a latent hit
past a refusal or in other inputs. No full translator or verdict rerun
was needed to exclude the prerequisite write.

[`experimental-suffix`](../formal/experimental/f0029/justfile) takes the
lane runner, a completed `experimental-row-controls` directory, the
`surface_ast_dump` binary from `experimental-study` and a fresh scratch
path. I ran its checks individually through the guarded runner, checked
the dry-run shell syntax, reproduced the exact source instrumentation
from the recipe and ran the summary on both logs. No production edits.

**Evidence correction after review.** At `90c10548b` the summary could
accept an empty log under `PYTHONOPTIMIZE=2` or a log stripped of all
writes under ordinary Python. I reproduced both failures. The recipe now
requires the exact visits, both summaries and actual writes in each
known-positive corpus, with explicit failures and built-in negative
controls. I ran the revised summary over the original logs and nine
corruptions per corpus under optimization levels 0 and 2. All four intact
runs reproduced the table, all 36 damaged runs failed. The dry-run shell
syntax passed. No new Lean run was needed for this parser change. An internal
check at `885328ef1` reproduced the counts, failures and detection of an
injected specialized write.

### M4. First widening, transaction commit

The [eight candidates](https://github.com/vrai-lang/vrai/blob/f7fce1bb/docs/research/whole-bodies.md#projected-census)
include the two M3 selections. On `885328ef1` only one of the other six
passed frame selection. Its positive check failed at production of
evidence. [`Commit.three_rms`](../formal/experimental/f0029/TCommit.lean)
now proves typed production and source and core safety for that graph,
retaining `State::consistent`, the three resource managers and disabled
deadlock detection. Kernel verification uses fuel 64. Search observed
34 states. No exact-cardinality theorem is claimed for this model.

The old three-tag primitive has been removed from general checking.
The concrete M3 trace still names its three expected values independently.
Eight new indexed cases cover left and right injection, negation, both
short-circuit connectives, empty sets, insertion and membership. The
resolver constructs nested sums in declaration order, checks sets of
nullary constructors, nests universal binders and resolves calls to
self-only predicates in guards. Guarded alternatives use the existing
ordered choice. Predicate recursion stays outside this fragment.
Of the earlier proofs, only `Value.typed` (eight branches in place of the
tag case) and `Value.preserves` (removed the tag case) changed.
Completeness, action, model, request and verdict proofs applied without
edits. One new application proof. The same source resolution and
quotation boundaries apply as in M3.

[Controls](../formal/experimental/f0029/TCommitControls.lean) include
a weakened commit guard. It produces a fault-free named violation,
confirmed by production and replay. They also exercise missing binders,
conflicting declarations, ill-typed operands and short circuiting. Both
the original and weakened models matched the production comparison at
fuel 32. Fourteen new guards including the raw positive. All previous
directed comparisons reran. Coverage is now **3/8**, matching 3/294
current and 3/264 pinned, with 291 and 261 skips. The existing 200 fuzz
and 64 focused selections still have zero intersections. Neither a skip
nor a mismatch in frame grammar is an independently justified refusal.

The guarded rerun passed all 22 experiment modules in 12.31 s combined,
peak 1,292.0 MiB, including 2.29 s for the two new case modules. All
27 axiom reports used only standard axioms or none. The census took
5.00 s. Use `experimental-machine`, then `experimental-atom` with the
same lane runner and module directory plus the study directory. The
latter extracts the raw input from the corpus in scratch. I checked
the dry runs and ran the individual guarded invocations. No full CI or
Rust runs. Remaining candidates are the two handshake models with
generated range checks, `two_phase` with payloads and sets and both
key-value stores with multiple atom domains.

### M4. Generated checks in both asynchronous handshakes

Internal checks of the first widening passed at `f41fa5850`.
I strengthened its conflicting declaration control here. Appending a
second definition now leaves every original method available, isolating
duplicate detection from missing names.

Both new positive guards failed on the preceding fragment.
[The application theorems](../formal/experimental/f0029/Handshake.lean)
now prove typed production, core and source safety for `three_data` in
`asynch_interface` and `channel`. They fix the labels, default deadlock
check, absence of named requests and the precise conjunction checking
both ready and acknowledgement bits against 0 through 1. Each model
has one predicate. The second graph nests the fields inside a one-field
wrapper. The proofs use kernel reduction at fuel 32. Search observed
12 states in each. The M3 boundary for quotation, independent evaluation
of resolved terms and shared collection primitives still applies.

The frame distinguishes omitted entries from explicit settings, with
round trips preserving spans. Resolution accepts receiver-only helpers,
punned fields, choices in initializers and guards, and ordered dispatch
with local binders. It derives one conjunction from the inclusive literal
range fields in declaration order. With neither a generated predicate nor
a named request this fragment still refuses. This is a coverage boundary.
Full production type-invariant generation remains open.

| Proof changes since `f41fa5850` | Obligations |
|---|---|
| Three general additions | `Frame.tail_iff` for omitted and explicit settings, `Source.position` for the request offset, `Checked.generated` for evaluation at zero. |
| Eight general edits | `Frame.read_iff` and `Frame.Checked.request` cover optional entries. `Body.complete` and `Body.typed` cover choice over a computed set. `Value.typed` covers checked subtraction and ranges. `derive_complete` uses each helper's scope. `Checked.request` and `Checked.violation` use the offset after the optional generated check. |
| Applications | Two new proofs. The two lost-update proofs and transaction commit now also prove that their sole user request remains at core index zero. The exact M3 reachable set and replay still hold. |
| Reused | Both expression and action preservation proofs, expression completeness, model typing, observation equality, safety equivalence and reachability needed no proof edits. |

[Controls](../formal/experimental/f0029/HandshakeControls.lean) narrow
each field separately. The resulting violation replays at zero and
disappears if the generated predicate is dropped. Off-trace states
distinguish swapped projections. Two copies of a false user request
replay at 1 and 2, with the generated predicate still true at 0.
Disabling the sender instead replays as a deadlock. Malformed wrapper,
missing receiver action and missing formal are rejected. Both originals,
all four narrowings, both duplicate and both deadlock mutants matched
the production differential used for M3. The same comparison passed for
seeds 0 through 15 on each graph, varying the two declared ranges
independently. Of 32 generated selections, 30 failed safety as expected.
These groups overlap. No full equivalence or diagnostic claim follows.

**5/8** candidates now have verdict proofs. Both corpora matched on
all five, with 289/294 current and 259/264 pinned skipped. Both production
modes accepted 274 current and 186 pinned selections. No
overlap with the 200 general fuzz or 64 focused inputs. The three open
candidates are `two_phase` and the two key-value stores. They have no
proved refusal. The next structural gap is support for multiple variant
types with payloads and sets.

The guarded rerun covered 24 modules, 52 theorems, 95 guards and 32
axiom reports, all standard or empty. Combined module time was 15.40 s
with peak 1,302.0 MiB. The handshake pair took 1.76 s. The census took
5.18 s. I ran the individual guarded steps of `experimental-machine`,
`experimental-atom` and `experimental-machine-census` with existing
dependencies, checked the changed recipe's shell syntax and reproduced
all three scratch input definitions byte for byte. No Rust or full CI run.

### M4. Two-phase commit

Internal checks at `dd8478721` counted 12 states and 24 edges per graph,
six initial deadlocks per blocked graph and 30 unsafe range selections.
The census wording above now distinguishes the two corpora from the two
checker modes.

[TwoPhase.three_rms](../formal/experimental/f0029/TwoPhase.lean) proves
typed production plus source and core safety from the exported graph
at search fuel 32, with the three manager labels, default deadlock
detection and the single `State::consistent` at zero. The positive guards
failed on `dd8478721`. Search now observes 288 states. One new application
proof. No model-specific resolver or hand-written core terms.

* Multiple variant declarations use right-nested sums with single-field
  named payloads (atom or Boolean) and nullary alternatives. Empty set
  annotations come from the destination field. Nonempty sets infer the
  element type from a singleton. Multi-arm dispatch uses ordered binary
  choices. Explicit structural recursion over arms was necessary here.
  An initial traversal with `mapM` evaluated but blocked kernel reduction
  of production, including on lost-update. Both lost-update proofs pass
  unchanged with the structural traversal.
* Three new evidence constructors cover payload type ascription,
  singleton and union. Two existing proofs edited, three branches in
  `Value.typed` and one in `Value.preserves` for singleton evaluation.
  The same completeness proof, action and model proofs and all previous
  applications apply. The M3 source boundary remains in force.
* [Controls](../formal/experimental/f0029/TwoPhaseControls.lean) remove
  the preparation requirement. The `consistent` violation replays without
  faults with two or three managers. One manager remains safe. Flipping
  the commit payload keeps the model safe but changes the states, which
  the differential detects. The original, weakened and flipped inputs
  matched production for each domain size 1 through 3. Further controls
  reject a wrong field, a wrong payload type, two identically mistyped
  operands and a heterogeneous set union.
* A negative control caught a false acceptance during this widening.
  Adding a second variant with the same sum layout as `TMState`, then
  using its constructor for the original field, passed a structural
  check that production rejects. Resolution now declines coincident
  variant layouts. The test covers both the invalid substitution and
  production's **valid** unused declaration. The latter is a known
  coverage loss. Nominal evidence is still required before generalizing
  to equal layouts. This guard supplies no F0028 first-refusal proof.

**6/8** verdicts. Both production modes accepted 274 current and 186
pinned selections. All six common cases matched per corpus, with 288
current and 258 pinned skips. The general fuzz and focused sets still
had 200 and 64 skips. Both key-value stores need multiple atom domains.

The same three guarded recipe paths passed with 26 modules, 53 theorems,
111 guards and 33 standard or empty axiom reports. The changed
`experimental-atom` recipe generated all four graph strings in scratch
and passed the dry-run syntax check. Module time was 33.85 s combined,
18.04 s for the two additions, including 14.31 s and **8,146.9 MiB** peak
for the kernel application module. The census took 6.00 s. These are
compilation costs including proof checking. No Rust or full CI run.

**Review correction.** At `ef53d21ed` the two-manager check established
replay alone. Only the three-manager mutant explicitly checked that
execution was fault-free. I reproduced the distinction by adding an
overflow to the abort guard just when consistency fails. On the same
two-manager trace both violation and error replay succeed, and the
clean-trace check fails. The domain loop now requires a clean replay
on both failing sizes. The guarded `TwoPhaseControls` rerun passed all
15 guards, including the simultaneous-fault control. This closed the
sole finding from scalar35 on M3 and six cohort verdicts, accepted
at `5dc99118f`. No proof or production change.

### M4. Nominal checking and multiple domains

Scalar35 accepted M3 and the first six verdicts at `5dc99118f` after
the clean replay correction. The shared resolution, values and
collection primitives and open production equivalence remain explicit
boundaries for [integration before 26](https://github.com/vrai-lang/vrai/issues/552).

[Shape](../formal/experimental/f0029/ModelSource.lean) keeps variant
names in the evidence index, including in maps, sets and binder
contexts. Injection records the declaring variant. Only lowering to the
core type erases the name. The collision refusal is gone. The formerly
failing control with an unrelated same-layout declaration now agrees
with production, while substituting its constructor still fails.
This tests nominal separation, not the general SI-05 theorem.

[Frames](../formal/experimental/f0029/Frame.lean) now reconstruct any
nonempty leading group of atom bindings including spans. Later entry
indices account for that group. Both [store graphs](../formal/experimental/f0029/Stores.lean)
select with the expected domains, labels, request list and policy.
Their bodies are still outside this checkpoint. Four new proofs cover
domain splitting and context erasure. Three frame proofs changed for
offsets, four general typing proofs for erasure, and the state type in
application statements and the oracle now names its core projection.
No evaluation preservation proof edits. The same guarded checks passed
27 modules with 57 theorems, 114 guards and 37 standard axiom reports.
Module time was 36.08 s, peak 8,134.9 MiB. The 6.08 s census retained
all six matches per corpus and the same skips. No new Rust or CI run.

### M4. Eight translations and six kernel verdicts

Both store production guards failed on `d603e4010`. On the original
full inputs, [Stores](../formal/experimental/f0029/Stores.lean) now
proves production, typing, exact domain labels, requests, deadlock
policy, global safety conditions including existence of an initial
state, and local safety at every initial state. The same proofs give
equality of initial and successor results including faults, equality of
observations, reachability equivalence and **equivalence** of the two
safety claims. Each of the eight now has a proved translation result.
**Two full safety verdicts are still unproved.** No new first-refusal
claim. The source remains the M3 interpretation after shared resolution,
with shared values and collection primitives. Production compatibility
remains a differential observation.

* Nine new value cases cover the primary and additional domains,
  difference, intersection, cardinality, conditional selection, removal
  of a checked nominal tag, sum elimination and local binding. Generalize
  three map rules, quantification, tabulation and action arguments.
  Check a file function in its own empty base environment. Stage action
  actuals before binding formals. The resolver handles positional
  payloads, refutable bindings, option matches, nested choices and calls.
  The branch without a named or generated invariant requires a plain
  tail and active deadlock checking.
* Three new theorems (one initial frontier lemma and two applications).
  Three general proofs changed. `Value.typed` adds nine cases and updates
  both binders, `Value.preserves` adjusts one pattern and
  `derive_complete` checks the file function. The existing induction
  closes the new evaluation cases. No new action preservation or evidence
  recovery lemmas. Three existing applications needed explicit reduction
  of positions or generated checks. Their statements are unchanged.
* [Controls](../formal/experimental/f0029/StoreControls.lean) disable
  get responses to produce a clean deadlock in `kvstore.three_keys`
  (no named invariants), and retain writes after rollback to replay a
  clean `State::tx_lifecycle` failure at zero in
  `key_value_store.small`. Substituting a transaction ID for a key
  fails despite identical core representations. A separate malformed
  span case makes the field and receiver coincide. Both plain checking
  and the replacement succeed, production recording refuses. Using the
  original field subtree removes this conflict in the rollback test.
  Both one-element reductions pass executable closure checks.
* [Runtime search](../formal/experimental/f0029/StoreSearch.lean)
  closed the request store at **2,641** states. Every successor list,
  error bit and observation matched production there. Snapshot search
  exceeded **150,000** states (combined exploratory run 104.42 s,
  633.4 MiB). The repeatable control checks the specific 10,000-state
  exhaustion result. Neither a search limit nor agreement on a prefix
  certifies safety. The census uses depth four for both stores (454
  and 202 states respectively), depth 32 for the previous six.
* Both production modes accepted 274/294 current and 186/264 pinned.
  Eight matches per corpus, 286 and 256 skips respectively. The
  general fuzz and focused inputs had 200 and 64 skips. No unexercised
  model counts as agreement. The two clean mutants and both one-element
  reductions match the reference.

The guarded module commands from `experimental-machine` and
`experimental-atom` passed with the existing generated inputs, 29
modules, 60 theorems including two private lemmas, 124 guards and 39
axiom reports limited to the standard three. Combined time 51.52 s,
peak 8,494.3 MiB for two-phase commit. The changed atom recipe also
passed a dry run. The guarded `experimental-machine-census` driver
took 8.20 s. No Rust, full Pipeline or CI run. The next checkpoint is
[certification cost](https://github.com/vrai-lang/vrai/issues/552)
before expression integration or further widening.

### #552. Certification cost before integration

Internal checks of `02cb9d5e1` enumerated the two depth-four store
prefixes and the full request graph and confirmed the snapshot limit.
A follow-up guard now checks the exact index and span of a misplaced `next` after three atom declarations.

**Decision requested.** I recommend external search with chunked
kernel checking (P5) for larger certificates. Retain the current P2
kernel proof as the two-phase baseline and P4 as an opt-in
comparison with a separately reported trust boundary. The measured
benefit comes from splitting the local checks. Moving search alone
leaves most of the peak intact. This checkpoint leaves the certification
default and the frontend unchanged.

All paths use the same exported `two_phase.three_rms` graph, manager
order, single `State::consistent` request at index zero, initial action,
step and enabled deadlock policy. [P1](../formal/experimental/f0029/TwoPhaseInput.lean)
constructs the checked input and proves production, typing, labels and
request retention. The guard checks the lowered model's policy and
request count without running search. The other processes import that
module. Every verdict establishes
`Safe checked.model ∧ checked.source.safe` using the same correspondence
theorem. [P2](../formal/experimental/f0029/TwoPhaseKernel.lean) retains the
full `three_rms` statement. No verdict relies on the production oracle,
a state's position in a tree, an expected state count or an assertion
that the generator found every state.

**Measurements.** Three sequential passes of the direct guarded module
commands in `experimental-certification` after `experimental-atom` at
`70ed4cc92`. The #553 recipes below separate the comparison leaves.
Pinned Lean 4.37.0, one job, 16 GiB guard, warnings as errors. Fresh
process and output per module, warm dependencies and filesystem caches.
Wall seconds include imports, elaboration and writing the module.
RSS is the guard's per-process `peak_bytes` in MiB. Each row gives the
median and range for that process. Separate controls are excluded from
the positive rows. P3 and P5 share the tree producer. Count it once in
each standalone path. Do not add RSS across sequential processes.

| Process | States | Wall (s) | Peak RSS (MiB) |
|---|---:|---:|---:|
| P1 · evidence, lowering and typing | 0 | 1.72 (1.67–1.84) | 651.1 (651.0–652.6) |
| P2 · kernel search and verification | 288 | 14.51 (13.94–14.63) | 8468.3 (8467.4–8468.4) |
| P3/P5 · external search and quotation | 288 | 0.42 (0.41–0.43) | 512.7 (512.4–512.9) |
| P3 · kernel checking | 288 | 11.91 (11.88–12.18) | 7762.1 (7761.6–7762.6) |
| P5 · kernel checking, 8 chunks | 288 | 14.07 (13.72–14.24) | 1706.6 (1706.3–1708.3) |
| Existing two-phase controls | varies | 4.44 (4.34–4.47) | 557.2 (557.0–557.3) |
| Certificate controls | varies | 3.11 (2.86–3.11) | 1582.8 (1582.1–1583.3) |
| P4 · compiled verification | 288 | 0.34 (0.32–0.42) | 484.8 (484.7–485.2) |
| P4 · compiled control | mutant | 0.42 (0.42–0.44) | 528.4 (528.2–528.6) |

Including P1 and any tree generation, end-to-end wall seconds
(median and range of paired totals) were 16.35 (15.62–16.35) for P2,
14.16 (13.97–14.33) for P3, 2.09 (2.06–2.16) for P4 and
16.16 (15.97–16.38) for P5. The tree module occupied 1,509,336 bytes
including generator code. The P5 peak was about one fifth of P2.
Chunking trades repeated reductions for a lower peak. It still retains
the full tree. These figures do not establish a bound for either store
or a scaling law for the next cohort.

**Checks and trust.**

* P1 explores zero states. The malformed Boolean payload resolves but
  fails evidence production. P2 uses `verifyK` at depth 32 and
  `verifyK_sound`. Depth zero fails closure. Observed search lists are
  identical, with one initial state, 288 distinct states and 1,145
  generated successor occurrences. These counts are measurements.
* The [external producer](../formal/experimental/f0029/TwoPhaseTree.lean)
  runs `searchSorted` at elaboration time in a separate guarded Lean
  process. It exports a literal balanced `VTree` as an ordinary module.
  The [P3 consumer](../formal/experimental/f0029/TwoPhaseExternal.lean)
  checks the whole tree by kernel reduction and applies
  `checkTree_sound`. No search proof, compiler axiom, sortedness or
  generator correctness premise is needed. The certificate itself has
  no axioms. Removing the start fails the global check. Removing an
  immediate successor preserves the global check but fails closure.
* [P5](../formal/experimental/f0029/CertificateChunks.lean) uses two
  traversal lemmas. The first transfers the list traversal to the tree.
  The second splits an exhaustive list check into a prefix and its
  remainder. Seven blocks of 36 and the entire remainder are checked
  separately. Each `checkAt` searches the **whole** tree, including
  cross-block edges. The global check and all local checks reassemble
  the original `checkTree` premise of `checkTree_sound`. Appending an
  invalid 289th state leaves the first 288 checks true. The kernel proves
  that the resulting tree cannot pass. The final block has no fixed cap.
* [P4](../formal/experimental/f0029/TwoPhaseCompiled.lean) uses
  `verifyN` (sorted search and the same closure check),
  `native_decide` and `verifyN_sound`. It adds
  `compiled._native.native_decide.ax_1_1` to the standard
  `propext`, `Classical.choice`, `Quot.sound` reports of P1, P2, P3
  and P5. Its computed result depends on the Lean compiler and runtime.
  The [negative native leaf](../formal/experimental/f0029/TwoPhaseCompiledControl.lean)
  has its own corresponding compiler axiom. Neither leaf is imported
  by a kernel verdict. These timings measure compile-time decisions,
  with no standalone executable benchmark.
* [Controls](../formal/experimental/f0029/TwoPhaseCertControls.lean)
  reuse the premature-commit graph. Both verifiers reject it,
  the original tree fails on the changed transition relation and the
  consistency violation replays cleanly. The simultaneous-fault control
  and all earlier two-phase checks still pass. As before the raw export
  and its decoding into the quoted graph are outside the guarantee.
  Shared resolution, values and collection primitives remain. No
  broader production equivalence or F0028 completeness follows.

All 27 measured invocations exited successfully. The nine modules
contain 21 guards, two additional kernel examples and nine axiom
reports per pass. Both changed recipes passed dry-run and shell syntax
checks. The three-domain position control and the existing #551
specialization controls passed separately. No Rust, full Pipeline,
CI or human claim review in this experiment. Integration and widening
to 26 await the certification decision.

### #552. Model checking with expression evidence

**Certification decision.** P5 is approved for larger experimental
certificates. The cost checkpoint at `70ed4cc92` has 27 successful
receipts. At `4181a5e19` scalar35 independently counted 288 states,
1,145 successor occurrences and 509 edges across the eight original
blocks. The first scaling target is
the 2,641-state request store with bounded memory under
[#553](https://github.com/vrai-lang/vrai/issues/553). Leap and slean
benchmarks are backlog under [#554](https://github.com/vrai-lang/vrai/issues/554).
Keep the 16 GiB guard and full `checkTree_sound` conclusion.

**Integration at `0ad3775c7`, corrected through `4a06494f2`.**
[Resolution](../formal/experimental/f0029/ModelResolve.lean) selects the
actual file, implementation item, owner, member index, method and raw
type argument. The M2 provider instantiates the signature and carries
its `Origin` witness. Arguments evaluate in caller scope before any
formal is bound. The method body sees only the instantiated parameters.
The [model derivation](../formal/experimental/f0029/ModelPiece.lean)
holds the M1 `Raw.Checked` trees for scalar leaves, shared subexpressions,
scalar arguments and specialized bodies. `Piece.emit` consumes those
trees. `Piece.provided` proves exact agreement of the emitted expression
with standalone M2 at the same request.

* [Completeness](../formal/experimental/f0029/Production.lean) factors
  through `Reads.witness` and `Checked.reproduce`. Each source derivation
  has evidence, and the producer reconstructs each evidence tree exactly
  at any sufficient depth. `piece_iff` connects this to the model.
  The derivation has no premise requiring that the producer succeeded.
* [Preservation](../formal/experimental/f0029/ModelScalar.lean) uses
  direct evaluation of raw expressions in an arbitrary model value
  environment. It handles missing and wrongly shaped values, shadowing,
  short circuiting and failed narrowing. `Plan.typedM` extends typing
  from the scalar scope to the model context. The old expression results
  still apply in their own typed environments.
* [Lowering](../formal/experimental/f0029/ModelLower.lean) erases the
  distinction between Nat and Int after checking the conversion sites.
  Variant names and additional atom domains remain distinct through
  checking even with identical core layouts. The earlier fix at
  `d603e4010` still admits the unused same-layout declaration and refuses
  the mixed constructor. Model-only selections remain structural.
  The duplicate scalar literal and lookup rules, private copy of the
  arithmetic configuration, redundant literal lemma and special
  primary-domain action binder are gone. The latter uses `over`.

**Closed applications.** The [program](../formal/experimental/f0029/Integrated.spock)
was accepted by production and refused by the pre-integration model
frontend. The [kernel proofs](../formal/experimental/f0029/Integrated.lean)
now start from its quoted graph. They fix the initializer, dispatcher,
default deadlock checking and the sole `State::consistent` occurrence at
index zero. The actual next-action evidence records item 2, member 0,
two rows starting at offsets 120 and 136, and a narrowing at `[143,144)`
only for `Pick<Nat>::select_value`. The same `x` in the Int specialization
has no conversion. Both calls execute at each step.

| Initial count | Kernel result, tuples in execution order |
|---|---|
| 2 | Source and core safe. Exactly (2,0,false), (2,−1,true), (7,7,true) reachable. |
| 3 | Both safety claims refuted. Exact clean replay from (3,0,false) to (3,−1,true) with the requested predicate false and no error. |
| −1 | The initial predicate holds. The next action faults with no successors. Error replay succeeds, invariant replay fails and both safety claims are refuted. |

**Held-out comparison at `e5e0f1d25`.** Replace the predicate with
`Pick::<Nat>::select_value(false, true, self.count) < Pick::<Int>::select_value(false, true, limit)`.
Production accepted both limits. On `0ad3775c7` both frames resolved,
both model productions failed and both positive guards failed.
[After adding strict numeric comparison](../formal/experimental/f0029/IntegratedOrder.lean)
the kernel proves the same exact reachable set and safety for limit 8.
At limit 7 it proves clean replay of the three-state path and refutes
both safety claims at equality. Substitution of a Boolean operand fails
checking. This adds a model operator over specialized calls. The
standalone M1 grammar is unchanged.

| Change | New obligations | Existing proof bodies edited |
|---|---|---|
| Integration | 4 production lemmas, 9 for scalar meaning and typing, 10 for scope and model pieces, 4 application theorems | 7. `arms_complete`, `Reads.complete`, `Value.complete`, `Value.typed`, `Value.preserves`, `Body.typed`, `Body.preserves`. Removed `number_eq` in favor of `Raw.literal_correct`. |
| Strict comparison | Three induction cases for completeness, typing and preservation. Two new application theorems and no new supporting theorem. | One line in `Value.typed`. Existing tactics discharge the other two cases. 13 added lines in four general modules. |
| Review correction | Three cases for the new argument site, no new theorem | `Site.includes`, `Site.core_result`, `Piece.preserves`. No change to the verdict proofs. |

**Internal checks.** A regression lost a process-valued conditional
in `lost_update` at `e5e0f1d25`. A separate
probe found the same regression for a quantified manager in transaction
commit. Name membership alone sent both to the scalar checker. Both
[process](../formal/experimental/f0029/LostUpdateDifferential.lean) and
[manager](../formal/experimental/f0029/TCommitControls.lean) controls
failed before the correction. Routing now uses declared scalar parameters
and removes shadowed names. Both production modes, both lost-update
verdicts, the original replay and the manager comparison pass.
Specialized arguments were also missing hints.
An exported variant with formal `x: T` reproduced refusal of a literal
2 at a Nat call. The destination now reaches the caller's expression
producer. A negative literal is rejected and the already-natural
formal requires no body conversion. Field puns and explicit range
endpoints retain their intervals. Generated invariant terms keep
synthetic spans to preserve the exact handshake requirement.

Further checks at `9ba36d1af` found an overcorrection. Restricting
whole conditionals to formal names lost a Nat from an action `let`.
The exported program with `let n = Pick::<Nat>::select_value(...)` and
`if true { n } else { 0 }` reproduced that refusal. `4a06494f2` uses
the scalar destination or a result arm to identify a shared join.
The safe path and both nominal regressions pass together. A separate
test evaluates both outcomes of an empty-sequence arm whose later
sibling supplies the type, with a model-local Boolean guard.

**Evidence and limits.** The [integration controls](../formal/experimental/f0029/IntegratedControls.lean)
compare nine exported programs, a swap of the two specializations and
66 signed-value and branch variants against production. They also
exercise caller capture, argument order and arity, wrong owner and member,
negative literals, a wrong comparison type and a fault in an unselected
arm. The original #551 controls pass. SI-05 remains an M5 requirement.
The [census](../formal/experimental/f0029/ModelCensus.lean) again found
eight matches among 294 current and eight among 264 pinned selections,
with no disagreements. It skipped 286 and 256 respectively, plus all
200 general fuzz and 64 focused selections. The two stores use depth
four for the census, the other six use 32. All six verdicts and both
store translation theorems hold. Full request-store closure and
agreement on 2,641 states remain executable observations.

The fragment admits one generic struct with a single inherent associated
function returning its type parameter. It handles scalar arguments with
known caller formals and structurally composes richer model operations.
Choices of unclassified names with no scalar destination stay structural.
The evidence checker never retries a failed scalar check as a model
selection. General dispatch, arbitrary conversions at model boundaries
and production equivalence remain open. Raw parsing, export and quotation
are outside the kernel claim. Source and target share resolution, value
representations and collection primitives. Rust execution, opt-in
certification, the reviewed claims and the frozen interface are unchanged.

**Verification at `4a06494f2`.** Use the
[experimental recipes](../formal/experimental/f0029/justfile).
`experimental-integration` takes the lane runner, modules from
`experimental-machine` and the exporter from `experimental-study`.
I ran the exporter block and individual module commands with pinned
Lean 4.37.0 through `delivery-v2/lane_lean.py`, one thread, 16 GiB
guard and warnings as errors. I reused built dependencies and the
original cohort export. Both changed recipes passed dry-run and shell
syntax checks.

* The 56 tracked modules from M1/M2, model checking, the cohort,
  integration and kernel certificate paths passed. They contain 242
  guards, 126 named theorems including three private ones, two examples
  and 89 axiom reports. All reports use only the three standard axioms
  above or a subset. Latest successful receipts total 99.94 s with a
  peak of 8,468.1 MiB for P2. The three integration modules took
  7.99 s combined and peaked at 644.6 MiB. These are module checks,
  including proofs and controls, with generated inputs timed separately.
* The `experimental-machine-census` driver passed in 8.17 s. The two
  isolated P4 comparison leaves also passed with their existing extra
  compiler axioms. No Rust build or full Pipeline build was run.
  GitHub's [review workflow](https://github.com/vrai-lang/vrai/actions/runs/50454435513)
  passed. It supplies no human claim signature.
* Relative to `70ed4cc92`, the integration code and fixtures add 1,160
  lines and remove 203 across 23 files. Internal checks at `4a06494f2`
  covered the code and focused receipts after both corrections.
  **Fleet review.** scalar35 marked #552 and P1–P5 READY at
  `4181a5e19` with no blocking findings. Production equivalence,
  general specialization independence and both store verdicts were
  open at that revision.

### [#553](https://github.com/vrai-lang/vrai/issues/553). Chunked kernel checks and paged storage

**Seven of the eight models now have kernel verdicts.**
[StoreChunks](../formal/experimental/f0029/StoreChunks.lean) proves
`three_keys_safe` for the original exported `kvstore.three_keys` graph
with keys A, B, C and values X, Y, Z. It combines the existing
[translation theorem](../formal/experimental/f0029/Stores.lean) with
`Safe requests.model` and `requests.source.safe`. The request has no
user invariants. Safety requires a nonempty, error-free start and
error-free, deadlock-free steps at **every reachable state**.
The theorem has no depth bound. `cover_size` proves that the certificate
contains 2,641 entries. Closure needs a cover. It does not imply that
every entry is reachable. The search and production differential give
the observed count of distinct reachable states.

**Default for the larger certificates.** `experimental-atom` now uses
P5 for both the request store and two-phase commit. Small proofs retain
their structural searches. [Quotation](../formal/experimental/f0029/CertificateTree.lean)
turns untrusted search results into a literal tree. The
[scheduler](../formal/experimental/f0029/CertificateChunks.lean) walks
the actual tree in order, charging eight units per state plus one per
successor occurrence from the model's next action. Each block fits
640 units unless a single state costs more, in which case it stands
alone. This heuristic balances state evaluation and membership work.
It gives no universal RSS bound. The 16 GiB guard stays in force.

The tactic proves the global conditions once and splits the exhaustive
list check at computed offsets. `checkParts` proves that each prefix
and the remainder cover exactly the previous suffix. The last goal
checks **all** remaining states, even with a short or empty schedule.
Every membership test searches the whole tree. `checkList` recovers
the original `checkTree` equation. Stock Lean reduces the obligations
with `decide +kernel` and checks the application of
`Pipeline.checkTree_sound`. No correctness hypothesis about the
search, planner, data encoding or tactics enters either verdict.
Both print only `propext`, `Classical.choice` and `Quot.sound`.
The compiler axioms remain confined to the optional P4 comparison.

| Model | States | Successor occurrences | Cross-block | Blocks | Width range | Search and quotation | P5 check |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two-phase commit | 288 | 1,145 | 447 | 6 | 24–57 | 0.42 s, 505 MiB | 13.99 s, 2,108 MiB |
| Request store | 2,641 | 28,584 | 27,813 | 79 | 11–66 | 1.67 s, 603 MiB | 250.01 s, 3,102 MiB |

Single guarded runs of the producer and consumer modules with warm
dependencies, Lean 4.37.0, one job, warnings as errors. Wall time and
per-process peak RSS include imports and writing the module. The two
shared modules took 0.74 s combined. The final `three_rms` wrapper
took 0.32 s. The original eight fixed blocks crossed 509 transitions
and peaked at 1,707 MiB. The new two-phase schedule uses more memory
there. The largest store check peaked at 3,252,404,224 bytes.

**Breaking controls.** `experimental-certification` checks both
certificates after `experimental-atom`. [Plan checks](../formal/experimental/f0029/CertificateControls.lean)
count edges from the actual block assignment and require more blocks
when the budget halves. Removing a cross-block successor outside init
leaves the source state and global check intact but fails its local
check and the whole tree on both models.
[Store controls](../formal/experimental/f0029/StoreCertControls.lean)
require exhaustion at 2,640. With get responses disabled, the kernel
checks a fault-free deadlock replay, source trace and refutation of
both safety claims. Even the original tree cannot certify that mutant.
The [two-phase controls](../formal/experimental/f0029/TwoPhaseCertControls.lean)
retain the missing start, missing step, bad tail, zero fuel, wrong type
and premature commit cases. The original theorem statement for
`three_rms` is unchanged. Its P2 proof now lives in the optional
`experimental-certification-comparison` alongside P3 and P4.

**Snapshot storage experiment.** `experimental-snapshot-storage` uses
the same `key_value_store.small` model as the original exhaustion
control, including all three transaction IDs, `tx_lifecycle` and
deadlock checking. A [guarded page worker](../formal/experimental/f0029/SnapshotPages.lean)
generates the initial states and expands at most 4,096 queued states
per invocation. It checks actions and predicates and round-trips every
generated value through a prefix encoding. It preserves constructor,
length, order and payload. Unsupported values, oversized digits,
truncation and trailing data are rejected. A [SQLite queue](../formal/experimental/f0029/snapshot_storage.py)
stores full keys with a unique index and advances the expansion cursor
in the same transaction as the new states. Memory mapping is disabled,
the page cache target is 1 MiB and temporary tables use disk. The
driver streams replies one row at a time. Only the index, queue and
disk footprint grow with the number of discovered states. Worker
memory depends on page size and model-specific state size and fan-out.

| Pages including init | Distinct keys | Expanded | Pending | Successors | DB MiB | Lean peak MiB | Driver peak MiB | Elapsed s |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 43,397 | 17,407 | 25,990 | 242,160 | 7.26 | 481.8 | 23.5 | 30.35 |
| 25 | 153,728 | 70,655 | 83,073 | 1,038,792 | 25.95 | 481.8 | 23.6 | 117.13 |
| 45 | 303,966 | 152,575 | 151,391 | 2,302,012 | 51.59 | 481.8 | 23.6 | 256.69 |

First run, cumulative through each page, stopping at the first full
page past 300,000 keys. Each page opens fresh processes. Peak RSS
comes from the Lean guard and the driver's own high-water mark.
Database sizes exclude the transient journal, exchange files and OS
cache. Elapsed time includes guard startup, expansion and storage,
with integrity checking and a streamed unique-key readback at the end.
The optional membership probe runs afterwards. It re-expanded 4,096
evenly spaced rows in 6.49 s of guarded Lean time and resolved all
61,990 successors by full key. Deleting a real target made its lookup
fail, and rollback restored it. Missing, out-of-order and extra page
rows rolled back without advancing the queue.
[Snapshot controls](../formal/experimental/f0029/SnapshotControls.lean)
show that only the broken rollback emits the failing successor. Both
models reject that row, since they check the same lifecycle invariant.

A second run with the final driver reproduced all 45 page counts,
303,966 queue IDs and full keys in order, and all 61,990 sample
lookups. Both databases passed integrity checks. The repeat took
262.05 s through readback, peaking at 482.9 MiB in Lean and 23.8 MiB
in the driver. The separate sample expansion took 6.45 s.

**Boundary.** These are observations of bounded working storage.
There are still 151,391 unexpanded states. No snapshot verdict follows.
The stock P5 proof still imports a whole tree. SQLite key order is
independent of Lean's `Val.cmp`. A future paged proof would need to
bind all chunks to one checked set, discharge global conditions and
prove membership across pages for every successor. The database and
worker supply no proof premises. The export boundary, shared resolution,
values and collection primitives, production equivalence, SI-05 and
F0028 obligations remain as at #552.

**Reproduction and audit.** Code at `8162c46f1` and `1c63ed3f3`.
No language construct changed. Two traversal lemmas moved into the
generic checker with explicit offsets. The two existing positive
two-phase proofs now consume the scheduled check. The store adds two
positive theorems, a cardinality proof and a deadlock control.
The [experimental recipes](../formal/experimental/f0029/justfile) use
the guarded modules and raw export from #552. I checked the shell syntax
of the four affected recipes and ran the relevant commands directly
through the lane guard, using existing dependencies.

* 26 focused module invocations passed in 308.61 s combined with
  126 guards, two kernel examples and 26 axiom reports. These include
  the integrated examples, #551 controls, prior cohort verdicts and
  replays, store comparisons, chunked proofs and new controls. Four
  isolated comparison leaves passed in 28.17 s. The P4 leaves printed
  their expected extra axioms. A separate deliberately false scratch
  proof with an empty schedule and a missing immediate successor failed
  in the kernel at the remaining-state obligation.
* `experimental-machine-census` on the existing exports took 8.73 s
  and 588 MiB. The same eight identities matched on both snapshots,
  with 286/294 current and 256/264 pinned outside coverage. Neither
  the 200 fuzz nor the 64 focused cases reached the model frontend.
  The store census uses depth four. The separate `StoreSearch`
  differential checked all 2,641 request states.
* Rust, the production Pipeline and reviewed statements are unchanged.
  No Rust or full Pipeline run, human sign-off or independent #553
  acceptance is claimed. The next widening is the 26-model cohort in
  [#548](https://github.com/vrai-lang/vrai/issues/548).

**Subsequent fleet review.** scalar35 marked #553 READY at
`57cf539a2`, independently reproducing 79 chunks, 27,813 cross-chunk
transitions and 303,966 snapshot keys. The request store has no user
invariants. Its theorem establishes nonempty, fault-free initialization,
step error freedom and deadlock freedom on reachable states. The snapshot
database occupied 51.59 MiB on disk. Its exploration remains incomplete.

### M4. The 26-model cohort in [#548](https://github.com/vrai-lang/vrai/issues/548)

**19 of 26** selected models have a kernel-checked typed frontend result.
**13** have full verdicts, nine safe and four replayed violations.
Four more have local safety at every initial state and two have checked
examples of initial states with local safety. Seven have a checked first
refusal. This accounts for all candidates under M4. It leaves 13 verdicts
open. The changes are `25c40e5c5` and `03cdf8b35`, relative to
`57cf539a2`. The replacement refused all 18 additions before this change.

The original eight retain their results. Both handshake models, TCommit,
two-phase commit, one-process lost update and the request store are safe.
Two-process lost update has a clean violation. The snapshot store has
local safety at all starts. The [additional graphs](../formal/experimental/f0029/CohortRaw.lean)
are quoted Surface syntax. No production translation or search outcome
is an input to the frontend.

| Additional selection | Strongest kernel result beyond typing and load |
| --- | --- |
| `consensus.inductive` | Safety by `verifyK`. The observed search has four states. Deadlock checking is off. |
| `dining_philosophers.anim` | [P5 safety](../formal/experimental/f0029/CohortSafety.lean), 58 certificate entries in one chunk. Generated bounds and deadlock, no user invariant or liveness claim. |
| `simple.five` | P5 safety, 723 entries in 12 chunks. Both named invariants and generated bounds. |
| `hanoi.three_disks`, `hanoi.five_disks` | [Clean replays](../formal/experimental/f0029/CohortReplay.lean) of 7 and 31 moves. Raw request 0, `not_solved`, is core index 1 after the generated check. |
| `missionaries_and_cannibals.three_each` | A clean 11-move replay reaches false `solution` at core index 0. |
| `simple_regular.eight`, `nbacc_ray97.two`, `bosco.four` | [Global and local obligations at every start](../formal/experimental/f0029/CohortInitial.lean). Observed 1, 16 and 8 starts. NBACC requests no user invariant. |
| `bakery.two_procs`, `game_of_life.four_by_four` | [Three original starts each](../formal/experimental/f0029/CohortWitness.lean), all satisfying the local obligations with at least one successor. No exhaustive initialization or global safety claim. Game of Life requests no user invariant. |

Search supplies literal candidates. P5 proves closure against the entire
tree. Its entry count gives an upper bound on reachable states. The replay theorem
requires true assumptions, fault-free initialization and steps, Boolean
predicate evaluations, earlier truth, the actual failed occurrence and
a trace in both semantics. It proves neither shortest paths nor fairness.
For the two large draws, [`witness_sound`](../formal/experimental/f0029/MapWitness.lean)
uses `mem_mapsVals` to check the exact ordered domain and every proposed
value before entering the body. Every draw must be consumed. The result
proves membership without evaluating the whole product. Other choices
may still fault. Incorrect domains, missing draws and extra draws fail.

**Seven [first refusals](../formal/experimental/f0029/CohortRefusals.lean).**
Both production checks and translation succeeded on all seven. Each row
has a kernel check of the diagnostic and that the replacement returned
no checked model. No rejected model contributes a partial safety result.

| Selection | First stop and missing semantics | Requests withheld |
| --- | --- | --- |
| `fifo.three_messages` | Frame. A state constraint needs constrained reachability and `SafeC`. Dropping the filter changes the graph. | 1 constraint |
| `ewd840.json` | Multiple units. The imported termination detector needs its own binding for `N`, qualified owner and state projection. | 1 assumption, 1 invariant |
| `least_circular_substring.small` and `.medium` | Field `b` needs `Seq<Char>` with element bounds. Recursive string generation also lies outside the fragment. | 2 invariants each |
| `queens.four` | Field `todo` needs `Set<Seq<Col>>`. Its placement function is recursive. | 1 assumption, 3 invariants |
| `btree.mc` | Field `to_split` needs `Seq<Node>`, including bounds on stored elements. | 3 assumptions, 5 invariants |
| `chameneos.four` | Action `meet` needs option payload binding across an action match. Its invariant also calls recursive `total_met`. | 1 assumption, 1 invariant |

**Frontend guarantees.** The 11 additions retain 21 constant declarations,
13 ordered assumption occurrences, 15 invariant occurrences and nine
generated predicates. [Prepared](../formal/experimental/f0029/CohortPrepared.lean)
and the [larger instances](../formal/experimental/f0029/CohortLarge.lean)
pin the selected inputs, names, offsets, lengths, deadlock policy, load
success, typing and safety equivalence. The [frame proof](../formal/experimental/f0029/ModelInputs.lean)
reconstructs the exact model entries including spans and the absent,
single and list assumption forms. [Resolution](../formal/experimental/f0029/ModelBlocks.lean)
chooses the declaration grammar before checking. A failed derivation
cannot fall through to a second checker. [Evidence](../formal/experimental/f0029/ModelCheck.lean)
checks closed constants, range aliases including unused endpoints,
methods, actions and requested predicates. It extends the same completeness
theorem for derivations of a resolved source. The [meaning proof](../formal/experimental/f0029/ModelMeaning.lean)
aligns each closed request by index, including duplicates, and retains
exact ordered outcomes and the safety equivalence.

[`Checked.load_eq`](../formal/experimental/f0029/ModelLoad.lean) aligns
constant results and the first failure before initialization. A failed
constant takes priority over false or faulting assumptions. The entry
action forces even unused constants. The implementation inlines closed
expressions and can evaluate them again. It computes result lists before
selecting the first diagnostic. F0028's once-only evaluation in dependency
order, general overrides and full source correspondence remain open.
Only dependencies available in declaration order are supported. The
source interpreter is independent of emitted code, but shares resolution,
value layout and collection primitives. In particular the proof begins
after name and overload resolution. It does not establish that every
resolution decision matches production. Unrequested methods outside the
fragment can be omitted, including `anim`'s enabledness predicate.
A missing requested predicate or unresolved call refuses the model.
Expression and action syntax budgets of 256 and 128 are experimental
refusal limits, with no production fuel equivalence claim.

**Obligation count.** The 28 changed implementation and recipe files add
1,927 lines and remove 178. Relative to #553 there are 44 new named
theorems, nine existing proof bodies edited, none deleted and 31 net new
guards. No per-model recovery proof or production recording table was
needed.

| Family | Added obligations and edits |
| --- | --- |
| Selection and declarations | Five frame reconstruction proofs and one ordering proof. Edited `read_complete` and `derive_complete`. The evidence gatherer handles each new list. |
| Expressions and actions | Eleven value constructors for labeled atoms, empty maps, three arithmetic operations, powerset, flattening, map keys, finite maps, comprehension and choice. One action-local binding constructor. Each needs source evaluation, evidence, inference, emission, typing and preservation. Two new list lemmas cover filtering and ordered choice. Edited `Body.complete`, `Value.typed`, `Body.typed` and `Value.preserves`. Existing induction handles the remaining cases. |
| Assumptions and loading | Six new proofs for closed typing, evaluation, occurrence indexing and loading. Edited `Checked.typed`, `safe_iff` and `clean_sound`. |
| Draws and instances | Three general witness lemmas, one sample theorem and two applications. The other 24 new theorems cover preparation, refusals, replays, closed trees, safety and initial obligations. No existing model theorem changed. |

**Differential and controls.** [The census](../formal/experimental/f0029/ModelCensus.lean)
checked both production modes on each export. The [comparison](../formal/experimental/f0029/ModelDifferential.lean)
includes state type, policy, ordered assumptions and invariant results,
successors and faults. All 20 active identities matched at the tested
depths on both snapshots. These are the same 19 cohort identities plus
`die_harder.three_and_five`, counted separately. The other 274 current
and 244 pinned identities provide no positive agreement evidence.

| Input | Production accepted in each mode | Active replacement comparisons |
| --- | ---: | ---: |
| Current | 274 / 294 | 20 |
| Pinned `8fa28feb6` | 186 / 264 | 20 |
| Seeded fuzz | 113 / 200 | 0 |
| Focused expression cases | 48 / 64 | 0 |

The two stores use depth four in the census. The request store retains
its separate full comparison. Bosco, NBACC and Simple Regular compare
initialization and every step and observation at depth zero and one
(176, 64 and 9 distinct states respectively). Bakery and Game of Life
compare the three witnessed starts apiece and their successors on the
actual inputs, plus a depth-four run with size one and Bakery's ticket
maximum zero. The remaining identities use depth 32 including verdict
and replay comparisons. These tests do not imply production equivalence.

[Focused comparisons](../formal/experimental/f0029/CohortDifferential.lean)
exercise all 12 combinations of one to four disks and two to four towers,
all 27 ordered triples of true, false and faulting assumptions, the
repaired unused initializer and three joint refusals. The production
translator omits an unused division by zero from initialization. F0029
reports the constant fault and rejects a clean replay, as required by
[F0028 §4a](F0028-translation-completeness-plan.md#4a-specify-source-observations-now).
This difference is pinned separately. [Controls](../formal/experimental/f0029/CohortControls.lean)
also cover sibling bounds, both variant payloads with an out-of-domain
sender, a missing match arm, missing and duplicate requests, a cycle,
a partial trace and the wrong failed index. An unused range alias with
a Boolean upper endpoint originally passed. The refusal test failed
before all aliases became evidence roots and passed afterwards.

**Guarded verification.** From the [experimental recipes](../formal/experimental/f0029/justfile),
use `experimental-machine` and `experimental-atom` before
`experimental-cohort`. The integration, certification and census recipes
remain separate. The nested recipe invocation could not open the fleet
slot lock in this sandbox. I checked the rendered scripts with
`bash -n`, compared the regenerated cohort inputs byte for byte and ran
the Lean modules directly through `delivery-v2/lane_lean.py` with the
pinned 4.37.0 toolchain, one thread, `-M16384` and warnings as errors.
No guard was relaxed. Existing dependencies and exports were reused.

* 61 focused module checks passed, including the earlier verdicts,
  replays, integration and SI-05 controls. Summing one successful run
  per module gives 426.14 s. The highest per-process peak was
  3,569.3 MiB in `CohortSafety`. The 11 new cohort leaves account for
  92.00 s excluding input export. The 2,641-state request certificate
  rechecked in 79 chunks, 251.77 s and 3,116.9 MiB.
* 211 guards and 83 axiom reports in these modules. Three reports list
  no axioms and the rest use subsets of `propext`, `Classical.choice`
  and `Quot.sound`. No SMT, Mathlib, admissions or compiler-trusted
  verdicts. Raw export fidelity, executable differentials and resource
  readings are observations outside the kernel proofs.
* The separate census passed in 15.77 s and 592.8 MiB. An exploratory
  deeper search file failed its unused-variable lint. Its output is
  excluded from acceptance. No Rust or full Pipeline build, new snapshot
  enumeration, change to reviewed statements or independent acceptance
  of this cohort is claimed. The next gate is fleet review of the 26.

**Fleet review.** scalar35 marked the 26-model cohort READY at
`c256570c3` with 13 full verdicts, six partial results and seven genuine
coverage gaps. It confirmed 44 new theorems and nine edited general
proof bodies. The [large-draw differential](../formal/experimental/f0029/ModelDifferential.lean#L25-L44)
does not establish full-size production initialization for Bakery or
Game of Life. Initial membership of the six witnessed states is proved
for the replacement. Production comparisons on those states begin at
the transition and predicate checks. The separate initialization
comparisons use reduced inputs. Full-size comparison remains open.

### M4 follow-up. A full verdict for `nbacc_ray97.two`

**14/26 full verdicts** after this batch, ten safe and four replayed
violations. Three selections still have local safety at every start,
two have individual start witnesses and seven are refused. The next
work is the five partials, then the seven refusals, then the 42-model
cohort. The selection grammar and source and target semantics are
unchanged.

The [safety theorem](../formal/experimental/f0029/NbaccSafety.lean)
combines `nbacc_prepared`, a P5 kernel check of the [quoted tree](../formal/experimental/f0029/NbaccTree.lean),
`checkTree_sound` and `Checked.safe_iff`. The original raw selection has
`N = 2`, the initialized set `PROCS`, one assumption `n_is_natural`,
no user invariant, one generated state predicate and deadlock checking.
The proof establishes true assumptions, successful nonempty initialization,
step error freedom, generated bounds and a successor at every reachable
state in the core and resolved source. It makes no claim about the
unrequested `validity` method or liveness.

At a search cap of 3,016 the snapshot store, Simple Regular and Bosco
each exceeded the cap. NBACC completed. The kernel establishes a cover
of 3,016 entries and checks closure, without asserting minimality.
Executable inspection counted 16 starts, 48,280 successor occurrences
and 33,384 transitions between the 116 chunks. Removing a cross-chunk
target outside initialization leaves the global check true but breaks
the predecessor check and the certificate.

The [production differential](../formal/experimental/f0029/NbaccCompare.lean)
compares the state type, policy, closed assumptions, complete original
initialization including faults, and the ordered successor lists, faults
and observations at every entry. Production also passed the same tree
check executably. Its evaluator and the external search are outside the
kernel proof.

Two [raw mutations](../formal/experimental/f0029/NbaccControls.lean)
have kernel-checked, fault-free counterexamples in both semantics.
Sending `YesFrom(3)` violates the generated predicate in one step.
Removing the unchanged-state alternative deadlocks after two crashes.
That crash trace also exists in the original, where the final state can
still step. Both mutations refute safety and exclude every successful
tree certificate. They introduce no new language constructs.

**Verification.** The [experimental-nbacc recipe](../formal/experimental/f0029/justfile)
uses the outputs of `experimental-cohort` and `experimental-certification`.
I syntax-checked the rendered recipe and ran its four leaves directly
through `delivery-v2/lane_lean.py` on Lean 4.37.0 with `-j1 -M16384`
and warnings as errors. Six new named theorems and four guards,
zero edits to existing proofs. The axiom reports for the verdict and
replays use only `propext`, `Classical.choice` and `Quot.sound`.

| Leaf | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| Candidate tree | 2.96 | 610.4 |
| Kernel closure and safety | 472.54 | 3,571.0 |
| Controls | 15.86 | 1,099.2 |
| Production comparison | 4.96 | 569.8 |

These successful runs total 496.33 s, excluding dependencies. An earlier
control proof hit the 16 GiB guard after 133.45 s. The revised proof
checks the user invariant count and derives rejection for arbitrary
trees from the safety refutation. It passed under the same guard.
No full cohort, Rust or full Pipeline rebuild in this batch.

### M4 follow-up. A full verdict for `game_of_life.four_by_four`

**15/26 full verdicts**, eleven safe and four replayed violations. The
snapshot store, Simple Regular, Bosco and Bakery are still partial. Seven
selections are refused. No changes to the language, frontend or semantics.

[The proof](../formal/experimental/f0029/LifeSafety.lean) uses the selected
raw model with `N = 4`. Its starts and its reachable states are exactly
the Boolean maps on all 16 cells in canonical key order. Initialization
cannot fault. For every such map there is exactly one successor, with
no fault and the same domain and Boolean range. The assumption and
generated key bounds hold. The selection enables deadlock checking
and requests no user invariant. There is no liveness claim.

* `kernel_rfl` from [SymEval](../formal/Pipeline/Pipeline/SymEval.lean)
  checks definitional equalities against the resolved program. The initial
  draw reduces to `sortVals (mapsVals cells bits)`. Membership follows
  from `mem_mapsVals`, leaving the cell values symbolic.
* The 128 cell and offset pairs suffice to check both coordinate additions
  and the bounds guard. Out-of-range neighbors short-circuit before
  lookup. In-range reads return Booleans by the domain and value invariant.
  The proof covers the eager filter, count, survival rule and reconstruction
  of the sorted map. Reachability induction includes stuttering.
  `Checked.safe_iff` transports the source proof to core. This argument
  is specific to the selected model. It avoids a search certificate.
* [Controls](../formal/experimental/f0029/LifeControls.lean) delete
  the off-grid guard in the raw `alive` body. The initial result is
  unchanged and the blank board passes the generated check. Its next
  step faults and refutes both safety claims. The intact blinker switches
  axes and returns in two steps. Missing keys, duplicate keys and
  non-Boolean values each preclude initialization.

The [production comparison](../formal/experimental/f0029/LifeCompare.lean)
closes the full-size Game of Life differential gap identified by scalar35.
Both production checker modes accepted. The recorded translation matched
the state type, policy, assumption outcomes, all 65,536 initial entries
in order with the fault flag, and ordered successors, faults and predicate
results on every entry. This count and comparison are executable
observations. Only the replacement is covered by the safety proof.
Bakery's full-size initialization comparison remains open.

**Verification.** [`experimental-life`](../formal/experimental/f0029/justfile)
reuses `experimental-cohort`. I checked the rendered script with `bash -n`
and ran the four commands directly through `delivery-v2/lane_lean.py`
with Lean 4.37.0, `-j1 -M16384` and warnings as errors. The initial
elaborator reduction hit a heartbeat timeout. Kernel conversion checked
the symbolic equations under the original 16 GiB guard. The batch adds
23 named theorems, edits no existing proofs and reports only `propext`,
`Classical.choice` and `Quot.sound` across seven axiom checks.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| Existing `Pipeline.SymEval` | 3.77 | 984.4 |
| `LifeSafety` | 2.56 | 1,179.5 |
| `LifeControls` | 4.01 | 1,814.4 |
| `LifeCompare` | 301.71 | 743.9 |

No Rust, full Pipeline or full cohort rebuild in this batch.

### M4 follow-up. A full verdict for `simple_regular.eight`

**16/26 full verdicts**, twelve safe and four replayed violations. The
snapshot store, Bosco and Bakery remain partial. Seven selections remain
refused. The grammar and semantics are unchanged.

[The eight-process proof](../formal/experimental/f0029/RegularSafety.lean)
checks the exact initialization, ordered successors with their fault flag
and four ordered predicate results by kernel conversion against the
resolved source. Each process has five possible phases. Its program
counter and register determine the phase before completion. At completion
the phase also records the Boolean choice of answer, encoded as 0 or 1.
A configuration represents all three maps in the original state.

The induction invariant says that at least one process has yet to finish
or has finished with one. Each write leaves the writer unfinished. A
read of one supplies a witness directly. A read of zero requires the left
neighbor to be unfinished, and that neighbor is distinct even at the
wraparound. This proves the invariant for every successor. Each unfinished
process can advance, and once all finish the terminating branch can
stutter. The result covers the assumption, generated bounds, `p_correct`,
`type_ok`, `inv`, fault freedom and deadlock freedom in both semantics.
The invariant gives a sufficient set of configurations, without an
exact reachability count or a liveness claim.

[Controls](../formal/experimental/f0029/RegularControls.lean) replace the
raw read domain with `{0}`. All eight processes can then finish with zero.
The kernel replays 24 moves, checks earlier truth and fault freedom, and
refutes safety at raw requests 0 and 2 (core indices 1 and 3). The executable
guard rejects the trace on the original and distinguishes these failures
from the generated bounds and `type_ok`. Separate kernel checks exercise
both read answers during an overlapping write at process 7 and the
terminating self-loop when all eight have finished with one.

The [Simple Regular comparison](../formal/experimental/f0029/RegularCompare.lean)
matched type, policy, assumptions and initialization. Ordered successors,
faults and predicates matched on all 390,625 configurations of five
phases at eight positions. This executable test includes unreachable
configurations, including all eight finished with zero.

**Bakery differential.** The [original nested draws](../formal/experimental/f0029/BakeryCompare.lean)
at `N = 2`, `MAX_NAT = 2` produced the same 655,200 initial entries in
order with no fault after the `iinv` filter. This closes scalar35's
remaining initialization comparison gap at full size. It is an executable
observation. The Bakery kernel result still covers only selected witnesses.

**Verification.** The [experimental recipes](../formal/experimental/f0029/justfile)
`experimental-regular` and `experimental-bakery-initial` reuse
`experimental-cohort`. The shared [Boolean operations](../formal/experimental/f0029/SourceBool.lean)
move two definitions from Life and add implication for Simple Regular.
The batch adds 26 named theorems and one guard, with no edits to existing
proof bodies. The seven new axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`. I checked both rendered scripts
and `experimental-life` with `bash -n` and ran the affected leaves
directly through `delivery-v2/lane_lean.py` on Lean 4.37.0,
`-j1 -M16384` and warnings as errors. The unchanged `Pipeline.SymEval`
was reused.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `SourceBool` | 0.21 | 244.1 |
| `RegularSafety` | 2.33 | 1,288.2 |
| `RegularControls` | 7.47 | 3,385.3 |
| `RegularCompare` | 450.45 | 957.1 |
| `LifeSafety` recheck | 2.65 | 1,180.1 |
| `LifeControls` recheck | 4.31 | 1,821.2 |
| `BakeryCompare` | 214.43 | 910.7 |

The separate Life comparison has unchanged inputs and was not
repeated. No Rust, full Pipeline or full cohort rebuild.

### M4 follow-up. A full verdict for `bosco.four`

**17/26 full verdicts**, thirteen safe and four replayed violations. The
snapshot store and Bakery remain partial. Seven selections are refused.
No language or semantics changes.

[The proof](../formal/experimental/f0029/BoscoSafety.lean) covers all eight
initial vote patterns of the three correct processes. The parameters are
`N = 4`, `T = 1`, `F = 1`. All three assumptions, initialization, generated
bounds, four requested agreement properties, step error freedom and
deadlock freedom hold in the resolved source and core. No termination or
fairness claim follows.

* [The step equations](../formal/experimental/f0029/BoscoStep.lean) check
  the process and delivery choices, then the exact ordered outcomes of
  all branches, against the resolved action by kernel conversion. Each
  branch's guards are extracted in order. Evaluating them with just the
  acting process's local fields suffices for all three process positions.
* [The local check](../formal/experimental/f0029/BoscoPolicy.lean)
  retains the initial votes throughout the induction. Each correct sender
  can echo only its original vote. Process 4 may send both echoes. This
  gives five possible messages per vote pattern. The kernel checks eight
  vote patterns, eight local phases and 32 inbox subsets, or 2,048 cases.
  A one-step decision requires unanimity of the correct votes. Under
  unanimity the opposite proposal to the underlying consensus is excluded.
* [Closure](../formal/experimental/f0029/BoscoClosure.lean) shows that
  every delivery from a reachable state produces an inbox covered by that
  check and that each enabled outcome preserves the invariant. Empty
  delivery and the unchanged-state alternative supply a successor. These
  proofs do not require counting the reachable global states.

[The negative control](../formal/experimental/f0029/BoscoControls.lean)
changes only the zero decision guard from four echoes to two. The
threshold declarations and their assumption stay intact. With initial
votes 0, 1, 1, process 1 decides zero and process 2 proposes one. A clean
five-step kernel replay refutes safety at `lemma4_0`, raw request 2 and
core index 3. The unmodified model rejects this trace. A positive replay
on the original includes both faulty echoes in one delivery and a zero
decision following unanimous correct votes.

The [executable comparison](../formal/experimental/f0029/BoscoCompare.lean)
matched the original type, policy, assumptions and ordered initialization.
It compared ordered successors, faults and predicates at each start and
on 6,144 synthetic receivers (the 2,048 local views at each process,
with full inboxes for the other two). It also checked both traces,
including the changed translation's failed index. No assumption that
these synthetic configurations are reachable enters the proof.

**Verification.** [`experimental-bosco`](../formal/experimental/f0029/justfile)
reuses `experimental-cohort`. I syntax-checked the rendered script and
ran the affected modules directly through `delivery-v2/lane_lean.py` on
Lean 4.37.0, `-j1 -M16384` and warnings as errors. The existing
`Pipeline.SymEval` and `SourceBool` outputs were reused. The three
`SpockIR` dependencies and `Pipeline.IR.Values` for canonical sets
took 3.87 s together. The six new leaves add 35 theorems and two guards
without editing existing proof bodies. All eleven axiom reports list only
`propext`, `Classical.choice` and `Quot.sound`.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `BoscoStep` | 5.14 | 2,435.9 |
| `BoscoPolicy` | 34.55 | 3,797.7 |
| `BoscoClosure` | 4.20 | 1,934.2 |
| `BoscoSafety` | 5.57 | 2,000.9 |
| `BoscoControls` | 25.53 | 5,785.7 |
| `BoscoCompare` | 25.19 | 962.9 |

No Rust, full Pipeline or full cohort rebuild in this batch.

### M4 follow-up. A full verdict for `key_value_store.small`

**Fleet review of the previous batch.** scalar35 marked `679064755`
READY at 17/26, confirming the four additional verdicts, 90 new
theorems and zero existing proof-body edits.

**18/26 full verdicts**, fourteen safe and four replayed violations.
[Bakery](../formal/experimental/f0029/BakeryCompare.lean) still has
a partial verdict here. Seven coverage gaps remain.

[Snapshot safety](../formal/experimental/f0029/SnapSafety.lean) pairs
the existing `small` translation theorem with safety over all reachable
source and core states. It covers both keys, both values and all three
transaction IDs, including initialization, `tx_lifecycle`, fault freedom
and deadlock freedom. No search bound, symmetry assumption or snapshot
database enters the theorem. The earlier disk run remains a measurement
of a partial exploration. This theorem gives no exact state count.

[Step equations](../formal/experimental/f0029/SnapStep.lean) reduce the
resolved actions at arbitrary table contents. They retain choice order,
the conflict test, merge and notification comprehensions, and faults.
[Closure](../formal/experimental/f0029/SnapInvariant.lean) tracks the
domain of active transactions, agreement outside written and missed keys,
and cleanup for closed IDs. On commit, a changed key comes from the
committer's writes, which join every remaining transaction's missed set.
Opening the first ID when empty or rolling back an active one witnesses
progress. [AllResults](../formal/experimental/f0029/AllResults.lean)
separates closure and fault freedom from existence of a step.

[Two kernel replays](../formal/experimental/f0029/SnapControls.lean)
break the two clauses independently. Rollback retaining written keys
fails in three moves. Dropping notifications to other transactions fails
in four. Both reach the requested false predicate without evaluation
faults or earlier failures. The original rejects both traces and admits
the four-move trace with notifications, which the silent mutant rejects.

[Production comparison](../formal/experimental/f0029/SnapCompare.lean)
matched initialization, type and policy, the three traces and 7,776
synthetic views. For each ID alone or with all others open, vary the
store and its snapshot independently over all nine tables each, and its
written and missed sets over all four subsets each. Ordered successors,
faults and observations agreed. This experiment does not establish
production equivalence or reachability of the synthetic inputs.

**Verification.** I syntax-checked the rendered
[`experimental-snapshot-safety`](../formal/experimental/f0029/justfile)
recipe and checked its six new modules directly with
`delivery-v2/lane_lean.py`, Lean 4.37.0, `-j1 -M16384` and warnings as
errors. The previous dependencies were reused. 29 new theorems, zero
existing proof-body edits, nine axiom reports limited to `propext`,
`Classical.choice` and `Quot.sound`. No Rust, full Pipeline or full cohort
rebuild in this batch.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `AllResults` | 0.52 | 895.8 |
| `SnapStep` | 2.19 | 1400.8 |
| `SnapInvariant` | 0.51 | 921.7 |
| `SnapSafety` | 1.72 | 1210.1 |
| `SnapControls` | 7.96 | 1590.8 |
| `SnapCompare` | 9.40 | 953.9 |

### M4 follow-up. A full verdict for `bakery.two_procs`

**19/26 full verdicts**, fifteen safe and four replayed violations. All
six prior partial verdicts now have reachability proofs. The seven
remaining cases still fail in the frontend at this checkpoint.

[Bakery safety](../formal/experimental/f0029/BakerySafety.lean) uses
the raw request with `N = 2`, `MAX_NAT = 2`, both natural-number
assumptions and both requested invariants. The kernel proves nonempty,
fault-free initialization and fault freedom, the generated range
predicate, mutual exclusion and `iinv` at every reachable state. The
request disables deadlock checking. No progress claim is made.

* [Initialization](../formal/experimental/f0029/BakeryInit.lean) exposes
  the six ordered map draws and the final require. Each possible map
  gives two entries with the prescribed values. The six choices determine
  two [process records](../formal/experimental/f0029/BakeryState.lean)
  with bounded tickets, a Boolean flag, both unchecked bits, a target
  and a label. The earlier concrete witness establishes nonemptiness.
  The 655,200 accepted starts counted in the full production comparison
  are an observation. The proof consumes neither this count nor a list
  of starts supplied from outside.
* [The seven conjuncts](../formal/experimental/f0029/BakeryTest.lean)
  reduce to [a local test](../formal/experimental/f0029/BakeryLocal.lean)
  for each orientation. This gives the same Boolean for the filter and
  the requested invariant, including states rejected by the filter.
  The `Cs` clause requires the other process to wait, which rules out
  simultaneous entry.
* [Step equations](../formal/experimental/f0029/BakeryStep.lean)
  preserve ordered choices and faults. [Closure](../formal/experimental/f0029/BakeryClosure.lean)
  covers all nine labels, including a chooser with itself unchecked and
  a waiter with no unchecked process. The [waiting proof](../formal/experimental/f0029/BakeryWait.lean)
  tracks two dependencies of the stationary process, its ticket order
  and the maximum already recorded by a chooser. Equal tickets give
  priority to exactly one process ID. The same `AllResults` rules as
  the store handle every draw, guard, branch and return.

[Negative control](../formal/experimental/f0029/BakeryControls.lean).
Bypass W2's guard alone. The kernel proves identical initialization and
a common start with ticket 1 for both processes, process 1 in `Cs`
and process 2 waiting. Process 2 skips the check and then enters.
The first move breaks `iinv` and the second breaks mutual exclusion.
The source and core traces are proved via map witnesses and actual
successors. The one-move prefix is clean, all three states have
fault-free steps and exact Boolean observations, and the original
rejects the first move. This avoids running a list search over the
closed initializer in the kernel.

[The differential](../formal/experimental/f0029/BakeryViews.lean)
matched ordered successors, faults and observations on 11,664 synthetic
views and both sides of the mutation. It varies orientation, both labels
and tickets, the active unchecked set and target. Flags and maxima follow
fixed choices in these probes. Production equivalence remains open.

**Verification.** I syntax-checked the rendered
[`experimental-bakery-safety`](../formal/experimental/f0029/justfile)
recipe and checked all ten new modules directly through
`delivery-v2/lane_lean.py` with Lean 4.37.0, `-j1 -M16384` and warnings
as errors. I reused the earlier dependencies and full initialization
comparison. 55 new named theorems, zero existing proof-body edits.
Ten axiom reports list only `propext`, `Classical.choice` and
`Quot.sound`. No Rust, full Pipeline or full cohort rebuild here.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `BakeryState` | 0.51 | 925.3 |
| `BakeryTest` | 7.52 | 2002.6 |
| `BakeryLocal` | 0.52 | 921.0 |
| `BakeryInit` | 2.05 | 1862.9 |
| `BakeryStep` | 3.46 | 1980.3 |
| `BakeryWait` | 0.52 | 916.2 |
| `BakeryClosure` | 0.61 | 921.3 |
| `BakerySafety` | 2.92 | 1749.1 |
| `BakeryControls` | 9.82 | 2436.9 |
| `BakeryViews` | 6.70 | 962.2 |

### M4 follow-up. Linked record projections and `ewd840.json`

**20/26 full verdicts**, sixteen safe and four replayed violations. The
remaining six cases are FIFO, both least circular substring selections,
Queens, B-tree and Chameneos.

[Selection](../formal/experimental/f0029/ModelInputs.lean) retains the
exact entry file and model occurrences with a suffix of dependency files.
`Selected.single` recovers the original singleton statement at length one.
[Resolution](../formal/experimental/f0029/ModelLink.lean) accepts one
direct, unaliased path import in a two-file graph. The file, module and
entry identities must agree. Integer givens refer to closed literal
overrides of the entry model. Imported constants and integer range
aliases resolve in a separate layout and enter the same evidence and
load passes with qualified keys. A record projection must specify every
field exactly once. Its values resolve in the caller, checked against
the foreign declaration's field types in declaration order. The result
keeps its qualified nominal identity through checking.

[The JSON request](../formal/experimental/f0029/EwdInput.lean) retains
both declarations of `N` and `Node`, the imported `NODES` initializer,
the natural-number assumption, generated bounds and the requested
`State::inv`. [Projection preservation](../formal/experimental/f0029/EwdProjection.lean)
selects the stored method derivation by index. The emitted `as_td` is
well typed and has the same result or fault as its source method on
every receiver. The JSON model never calls this projection. The scope
here is a dependency's data interface. Imported action and predicate
bodies, refinement, fairness and liveness are outside this result.
`ring_of_3` is still refused. This experiment relies on the supplied
parser graph and does not establish whole-graph production equivalence.

[Untrusted search](../formal/experimental/f0029/EwdTree.lean) gave
1,566 states, with 13,938 successor occurrences, 9,191 crossing a chunk
boundary. Removing a cross-chunk target caused rejection. The
[43-chunk kernel proof](../formal/experimental/f0029/EwdSafety.lean)
covers the full initializer and checks every row against the entire tree.
`checkTree_sound` and the existing safety equivalence give safety over all
reachable core and source states. Deadlock checking is disabled. The
counts describe the candidate and execution, without a minimality claim.

[Controls](../formal/experimental/f0029/EwdControls.lean) separate
entry `N = 4` and imported `N = WIDTH = 2`. The kernel checks that
the imported `NODES` contains just 0 and 1. Missing or duplicate
givens, a missing actual, a wrong file, module, projection owner or
field type all fail. An unused imported division by zero stops loading
and faults initialization. Repairing it restores the original starts.
A mutant that forgets a black token while passing an idle white node
fails `inv` after one move with a clean kernel replay. The original
rejects the trace.

[Production](../formal/experimental/f0029/EwdCompare.lean) agreed on
1,024 ordered starts, the searched state set, every row's ordered
successors, faults and predicates, the changed token replay, five
malformed inputs and initialization and first steps at five different
import arguments. The full census matched the expected 21 inputs
(including the collateral `die_harder`) in both 294 current and 264
pinned requests. Both runs still have six cohort refusals. No model in
the 200 general or 64 focused fuzz inputs reached the model fragment.

**Verification.** I syntax-checked the rendered `experimental-machine`,
`experimental-machine-census` and [`experimental-ewd`](../formal/experimental/f0029/justfile)
recipes and ran the affected leaves directly with `delivery-v2/lane_lean.py`,
Lean 4.37.0, `-j1 -M16384`, warnings as errors. Eleven new named
theorems, one edited general proof body (`Selected.exact`) and one
updated refusal statement (the missing dependency). The ten new axiom
reports use at most `propext`, `Classical.choice` and `Quot.sound`.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `ModelLink` | 0.32 | 268.2 |
| `EwdInput` | 1.63 | 856.4 |
| `EwdProjection` | 1.32 | 821.6 |
| `EwdTree` | 2.27 | 560.0 |
| `EwdSafety` | 121.12 | 2312.5 |
| `EwdControls` | 8.61 | 1740.8 |
| `EwdCompare` | 4.10 | 574.1 |

The guard stopped a development attempt to elaborate projection typing
directly on the concrete model at the 16 GiB limit. Abstracting the
method and instantiating the theorem with its stored position brought
the passing module down to 821.6 MiB. The guard was unchanged. The
other 46 affected and regression modules took 111.43 s summed, peaking
at 2,438.6 MiB, including Lost Update, the integration controls,
the cohort replay and differential, snapshot and Bakery proofs. The
census took another 30.49 s. I reused the raw exports and did not
rebuild Rust, all prior certificates or the full Pipeline.

### M4 follow-up. Recursive evidence and `chameneos.four`

**21/26 full verdicts**, seventeen safe and four cleanly replayed
violations. Five requests remain refused. FIFO needs constrained
safety and a sequence of messages. Queens and the two substring
models need sequences of bounded integers. B-tree also needs
sequence operations. The initial refusal table above records the
earlier coverage boundary.

[Resolution](../formal/experimental/f0029/ModelDeclarations.lean)
now handles direct recursion in a function or method with a nonempty
argument tuple, counting the receiver when present. A syntactic self
call sees its own signature before its body has been checked. Actuals
are staged in caller scope. The recursive body unpacks the tuple
into formals, including `self` for methods. The [checker](../formal/experimental/f0029/ModelEvidence.lean)
tracks the function signatures separately from lexical variables.
A call requires a signature lookup and checked argument. The recursive
binding checks the body at its declared result type. Completeness
still reconstructs the exact evidence from a derivation of this
resolved language.

The [source interpreter](../formal/experimental/f0029/ModelSource.lean)
executes closures with lexical capture, a separate call environment
and a depth bound. Exhaustion gives an evaluation error.
[Lowering](../formal/experimental/f0029/ModelLower.lean) emits
`letRec` and `call`. The proof relates source unfolding to
`TypedTLA.unfold` at every depth, then proves preservation with
arbitrary function and value environments at the configured depth.
The machine mode now uses checked 64-bit integers and the production
`recDepth` of 100,000. The earlier standalone scalar pilot is unchanged.
This still leaves mutual recursion, full production equivalence and
the general specialization independence theorem open.

**A boundary the default run missed.** My first version charged
the outer invocation against the depth limit. The production
[inlineFn](../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1260-L1299)
inlines the first body. On the failing trace at depth four production
returned false while the replacement faulted. The resolver now inlines
the outer body and charges each recursive edge. Both paths fault at
three and return false at four. Production replay identifies an
error only at three and an invariant violation only at four.

[Action matching](../formal/experimental/f0029/ModelBlocks.lean)
accepts an exhaustive `None` and `Some(x)` in either order for
a known option shape. It stages the scrutinee once, guards both
branches and binds the payload inside the `Some` branch only.
The general `option_action` theorem proves the exact outcomes of
the selected branch with the staged scrutinee in scope. The payload
projection would fault on `None` if used outside its guard.

**The verdict.** [Initialization](../formal/experimental/f0029/ChamState.lean)
equals the full list of 81 initial colorings. The induction invariant
bounds each count by the number of meetings, permits a waiting player
only before the quota and equates the sum of the four counts to twice
the number of meetings. [One turn](../formal/experimental/f0029/ChamTurn.lean)
covers a vacant place, a waiting partner and the disabled self match.
[Closure](../formal/experimental/f0029/ChamClosure.lean) proves the
color choice succeeds and two distinct updates add exactly two.
[Observations](../formal/experimental/f0029/ChamObserve.lean)
evaluate the actual recursive sum, including all intermediate checked
additions. [Safety](../formal/experimental/f0029/ChamSafety.lean)
covers initialization, the assumption, faults, generated bounds and
`sum_met` over all reachable states in both semantics. The request
disables deadlock checking.

[Controls](../formal/experimental/f0029/ChamControls.lean) remove
`require other != id`. The same player now overwrites its own increment.
After eight moves the sum is four instead of eight. The kernel
checks both traces, the clean prefix, absence of faults and the false
requested occurrence at core index one. The original rejects the trace.
An incomplete match, an integer in place of the recursive set argument,
an unbound call and a wrong result type all fail.

[Production comparison](../formal/experimental/f0029/ChamSearch.lean)
agreed on 81 ordered starts, 34,534 searched states, 104,616 ordered
successor occurrences, all faults and observations. These counts
are executable observations. The safety proof uses no search oracle.
[Variants](../formal/experimental/f0029/ChamCompare.lean) cover both
malformed graphs, the changed replay, the depth boundary and two
search rounds for each arm order at three pairs of bounds.
The current and pinned censuses matched 22 selections each (including
`die_harder` outside the cohort), with five cohort refusals each.
Of the 294 current and 264 pinned requests, production accepted 274
and 186 in each mode. None of the 200 general or 64 focused fuzz
inputs reached this fragment.

**Proof cost.** Relative to `360f9b704`, 31 new named theorems
include five general recursion results, the option theorem and
25 model results. Five existing proof bodies changed. Three
(`Value.complete`, `Value.typed`, `Value.preserves`) now instantiate
the general `ValueIn` inductions at the empty signature. The other
two are the local variable typing in `Plan.typedM` and the unfolding
in `validDraw_sound`. Twelve existing general statements change
environment or mode, including two of those five. The earlier
refusal theorem loses its Chameneos conjunct. No reviewed statement
or production code changed.

**Verification.** I syntax-checked the rendered
[`experimental-chameneos`](../formal/experimental/f0029/justfile)
recipe and ran its leaves through `delivery-v2/lane_lean.py`
with Lean 4.37.0, `-j1 -M16384` and warnings as errors. The 19 axiom
reports use at most `propext`, `Classical.choice` and `Quot.sound`.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `ChamInput` | 1.60 | 798.2 |
| `ChamState` | 1.26 | 1295.4 |
| `ChamObserve` | 1.22 | 1291.2 |
| `ChamTurn` | 2.23 | 1322.0 |
| `ChamClosure` | 7.73 | 1180.1 |
| `ChamSafety` | 0.98 | 1158.3 |
| `ChamControls` | 5.95 | 1581.2 |
| `ChamCompare` | 2.40 | 965.3 |
| `ChamSearch` | 26.15 | 588.0 |

The nine new modules took 49.52 s summed. The 32 frontend, control
and dependency modules took 26.87 s summed, peaking at 899.0 MiB.
The census took another 172.91 s. I rechecked the Lost Update,
integration, cohort replay and differential, snapshot and Bakery
leaves. I reused the raw exports and the existing production library
build. I did not rebuild Rust, the full Pipeline or every old certificate.

### M4 follow-up. Sequence evidence and `queens.four`

**22/26 full verdicts**, seventeen safe and five clean violations.
Four cohort requests are still refused. FIFO stops at the constrained
model frame, B-tree at `get_value` and both least circular substring
sizes at `rotation`. The [refusal checks](../formal/experimental/f0029/CohortRefusals.lean)
also keep the incomplete EWD840 graph negative. At `e2eb3f9dc` the
production checker and translator accepted Queens but the evidence
frontend stopped at the `todo` field.

[Sequence evidence](../formal/experimental/f0029/ModelEvidence.lean)
now carries the element type. The [resolver](../formal/experimental/f0029/ModelResolve.lean)
propagates function results and scoped binder hints, discarding a
shadowed hint. Contextual `[]` at an integer sequence uses the M1
producer with its original span. Unhinted empty sequences still need
a seed. This does not add arbitrary sequence literals. The checker types
singleton, append, length and zero-based indexing. The [source evaluator](../formal/experimental/f0029/ModelSource.lean)
uses optional lookup after ruling out negative indices. [Lowering](../formal/experimental/f0029/ModelLower.lean)
proves agreement with the core's explicit lower and upper checks.
The generated type predicate traverses every sequence in both sets,
enumerating positions from 1 through the length and indexing at one
less, as in production `Tr.seqElems`.

The [raw model](../formal/experimental/f0029/QueensInput.lean) checks
the positive-size assumption and generates one range predicate before
the three requested invariants. Deadlock checking is off. The
[kernel replay](../formal/experimental/f0029/QueensReplay.lean)
extends the empty placement to `[2,4,1,3]` in four moves. Every
action and observation on the path is fault-free. All predicates
hold on every earlier state. At the endpoint the generated predicate,
`type_invariant` and `invariant` hold and only `no_solutions` fails
(request 2, core index 3). The existing violation theorem refutes
source and core safety. [Controls](../formal/experimental/f0029/QueensControls.lean)
reject a fabricated final board, a wrong replay index and a Boolean
push into a column sequence. They check the two valid indices of a
pair of elements and both neighboring errors. Interior values 0 and
5 separately fail the nested range check in `todo` and `sols`.

[Production comparison](../formal/experimental/f0029/QueensCompare.lean)
matched initialization, policy, the malformed push refusal, both range
probes and the good and forged traces. Separate searches agreed on all
785 states, 2,969 ordered successor occurrences, fault bits and all
four observations. Exactly 343 states violated `no_solutions`. These
counts are executable observations. The kernel verdict needs only
the exhibited path. The census uses the initial layer for this case.
Current and pinned runs each matched 23 selections including the
out-of-cohort `die_harder`, with four cohort refusals. Production
accepted 274/294 and 186/264 respectively in each mode. The 200
general and 64 focused fuzz inputs had no model-fragment hits.

**Proof cost.** Seven new named theorems and five existing proof
bodies edited since `e2eb3f9dc`. Three edits extend the M1 site cases
(`Site.includes`, `Site.core_result`, `Piece.preserves`), two extend
`ValueIn.typed` and `ValueIn.preserves`. The existing completeness
induction covers all four new terms without an edit. The statement
of `first_refusals` changes, with its proof unchanged. No reviewed
statement or production code changed.

**Verification.** I syntax-checked the rendered
[`experimental-queens`](../formal/experimental/f0029/justfile)
recipe and ran the leaves via `delivery-v2/lane_lean.py`, Lean 4.37.0,
`-j1 -M16384` and warnings as errors. Ten axiom reports use at most
`propext`, `Classical.choice` and `Quot.sound`.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `QueensInput` | 1.27 | 855.9 |
| `QueensReplay` | 22.44 | 10465.9 |
| `QueensControls` | 5.09 | 3172.4 |
| `QueensCompare` | 16.04 | 573.0 |

The four modules took 44.85 s summed. The 31 frontend and dependency
leaves took 28.83 s summed, peaking at 898.8 MiB. Fifteen more integration,
cohort and Chameneos regressions took 51.69 s, peaking at 1,742.7 MiB.
The census took 169.71 s. A superseded Chameneos comparison from
development reached the 900 s CPU guard. The 26.15 s result above
uses the pushed traversal with model arguments shared across rows.
I reused the raw exports and production libraries. I did not rebuild
Rust, every earlier certificate or the full Pipeline.

### M4 follow-up. Least circular substring

**23/26 full verdicts**, eighteen safe and five clean violations.
Both sizes now pass the evidence frontend. The small case has a
kernel safety verdict. Medium has an exact initialization theorem,
a conditional path theorem and an exhaustive executable comparison.
Its reachable-state obligation is open. FIFO and B-tree remain
refused. At `f6180f119` the production checker and translator
accepted both substring sizes and the evidence frontend refused both
at `rotation`.

[Resolution](../formal/experimental/f0029/ModelResolve.lean) uses
the Queens append evidence for `++` and adds one new typed constructor
for a half-open slice. The [source](../formal/experimental/f0029/ModelSource.lean)
tests the three invalid endpoint cases. [Lowering](../formal/experimental/f0029/ModelLower.lean)
proves agreement with the core's positive bounds test. Both [raw
selections](../formal/experimental/f0029/SubstringInput.lean) load
the two integer settings and `NIL`. Each requests `type_invariant`
and `correctness` in that order after generated bounds. Deadlock
checking is on.

**Small.** The [path checker](../formal/experimental/f0029/CertificatePaths.lean)
uses a separate kernel decision per start. It checks every predicate,
step faults, deadlocks under the selected policy and every successor.
An edge back to the same checked state closes immediately. Every other
edge requires a smaller positive depth budget. Exhaustion fails.
`closed` proves local safety and closure of the states with successful
checks, so induction gives safety for all reachable states. No
determinism hypothesis is needed. The [quoted inputs](../formal/experimental/f0029/SubstringStarts.lean)
must equal the entire ordered initialization result with no fault.
[All 127 paths](../formal/experimental/f0029/SubstringSmall.lean)
check at budget 96, with an empty remainder proof. `small_safe`
establishes both core and source safety.

**Medium.** [Generation](../formal/experimental/f0029/SubstringWords.lean)
proves exact membership of the ternary words by induction. It relates
the resolved recursive function to extension by every digit, accounting
for comprehension, canonicalization and flattening. [Initialization](../formal/experimental/f0029/SubstringInit.lean)
connects this result to the real constants, length draw, staged
arguments, inlined outer call, remaining production recursion depth
and initial failure table. `medium_initial` proves that initialization
cannot fault and characterizes the starts in both directions. The
empty word witnesses nonemptiness. `medium_global` proves the core
global obligations. [The remaining premise](../formal/experimental/f0029/SubstringPaths.lean)
requires a successful path check for every word at every length
through eight. The kernel closes lengths zero and one only. A direct
extrapolation of the small check's time per visit to medium gives
about 20 CPU hours. This is a sizing estimate. A faster option to
test is a specialized transition function with a theorem relating
each label to the resolved step.

**Controls and comparison.** [Exiting at the first loop test](../formal/experimental/f0029/SubstringControls.lean)
leaves rotation zero for the word `10`. Both frontends replay the
one-move violation of correctness without a fault. The original
rejects that trace. Other controls cover slice endpoints and type
errors, fuel exhaustion, a deadlock, a self-loop beside an error
and a self-loop beside a bad successor. The [executable comparison](../formal/experimental/f0029/SubstringCompare.lean)
checks every ordered initial value, then walks both machines in
lockstep until a self-loop, requiring one successor, no error and
identical true observations at every visit. [Medium](../formal/experimental/f0029/SubstringMediumCompare.lean)
runs separately. These counts include the final self-loop state
and do not assert distinctness.

| Selection | Ordered starts | Visits | Longest path in states |
| --- | ---: | ---: | ---: |
| Small | 127 | 8,554 | 95 |
| Medium | 9,841 | 1,007,232 | 131 |

The census checks every ordered start and its first step for both
sizes. Current and pinned runs each matched 25 selections including
`die_harder` outside the cohort. Production accepted 274/294 and
186/264 in both modes. None of the 200 general or 64 focused fuzz
inputs reached this model fragment.

**Proof cost.** Relative to `f6180f119`, 35 new named theorems
include four general path lemmas and one slice result. Two existing
proof bodies changed, `ValueIn.typed` and `ValueIn.preserves`.
`ValueIn.complete` needed no edit. The two substring conjuncts leave
the statement of `first_refusals`. No reviewed or production code
changed.

**Verification.** I syntax-checked the rendered
[`experimental-substring`](../formal/experimental/f0029/justfile)
recipe and ran the experimental modules through `delivery-v2/lane_lean.py`
with Lean 4.37.0, `-j1 -M16384` and warnings as errors. The 21 axiom
reports use at most `propext`, `Classical.choice` and `Quot.sound`.

| Module | Wall seconds | Peak process RSS in MiB |
| --- | ---: | ---: |
| `CertificatePaths` | 0.22 | 293.2 |
| `SubstringInput` | 5.09 | 1275.8 |
| `SubstringStarts` | 2.56 | 1808.4 |
| `SubstringSmall` | 616.12 | 4542.8 |
| `SubstringWords` | 3.30 | 1693.0 |
| `SubstringInit` | 12.18 | 1747.3 |
| `SubstringPaths` | 4.26 | 2320.4 |
| `SubstringControls` | 13.06 | 2238.8 |
| `SubstringCompare` | 3.66 | 573.8 |
| `SubstringMediumCompare` | 487.93 | 592.8 |

The ten modules took 1,148.37 s summed. The 31 frontend and dependency
leaves took 28.78 s, peaking at 899.1 MiB. The census took 182.12 s.
Three development probes hit the 16 GiB guard while reducing the
medium recursive call. Isolating that equation and proving a generic
call lemma before specializing the depth brought the initialization
proof down to 1,747.3 MiB.

The 19 additional integration, cohort, Chameneos and Queens checks
took 92.99 s summed, peaking at 10456.7 MiB. On the earlier
`e2eb3f9dc` build the 43 additional regressions finished successfully,
including the full Life and Simple Regular comparisons and the Bosco
controls. I reused exported raw graphs and built production libraries.
I did not rebuild Rust, the full Pipeline or all prior certificates.

### M4 follow-up. Medium least circular substring

**Review of the previous batch.** Fleet reviewer scalar35 reported READY
at `c6b223e16` for 23/26 (18 safe, five violations). Across the six
changes since `679064755`, the proof-body total is **13 edits across 11
declarations**. The edits include a scope change to `Selected.exact` for
linked inputs. Per-change counts and statement changes above still apply.
The earlier regression checks were selective. A rebuild of every cohort
module and certificate at one commit is required before opening the
42-model cohort.

**Result.** The medium verdict raises the total to **24/26** (19 safe,
five violations). This model required hand-written Lean (0/1 automatic). [`medium_safe`](../formal/experimental/f0029/SubstringMedium.lean)
proves `Safe medium.model ∧ medium.source.safe`. It uses the original
raw graph, evidence, nonempty exact initialization, resolved predicates,
action and preservation theorem. The previous conditional theorem and
full production differential remain available. The frontend and inputs are unchanged.
The production comparison was not repeated in this batch.

**Why it fits.** Directly extrapolating the small path check to 1,007,232
visits suggested about 20 CPU hours. The new check represents the failure
table as a function of natural keys. Zero encodes NIL. It rejects invalid
indices and updates, an empty modulus, illegal register values
and depth exhaustion. The proof establishes exact domains, contents and
reads through each sorted map update. Kernel conversion identifies the
complete ordered result and error bit of all 13 source actions. The
simulation proves the compact step has exactly this singleton result
with checked arithmetic, including the final self-loop. The increment
equation keeps the counter as an integer until specialization because a
direct proof under the natural-number cast exceeded kernel recursion depth.

The kernel checks generated character bounds once per word and evaluates
the actual source correctness request at the final rotation. The proofs
show the other fields do not affect either observation, establish the
type invariant at every step and discharge correctness at every earlier
label. [`path_sound`](../formal/experimental/f0029/SubstringReduction.lean)
transfers each successful run to the existing `covers` checker. Path fuel
is 132. The length split and ternary subdivisions cover every word from
the exact initial-state theorem, including the empty word. No assumption
of determinism, correctness of Booth's algorithm or success of external
search enters the verdict.

The [controls](../formal/experimental/f0029/SubstringChecks.lean) reject
the wrong index for `10`, the later equal minimum for `11`, a character
outside the alphabet, a short run and illegal division, lookup and write
contexts. The test accepts index one on `10`.


**Checks and cost.** The 22 new modules in `experimental-medium` passed
through `delivery-v2/lane_lean.py` on the pinned toolchain with one thread,
`-M16384`, warnings as errors and the shared 16 GiB guard. There are 61 new
named theorems and no edits to existing proof bodies or statements.
The kernel checked 1,093 words of lengths zero through six together and
12 partitions of 729 words each for lengths seven and eight, 9,841 in
all. The sum of per-module wall times was 2,735.78 s, excluding existing
dependencies and failed development runs. The largest process reached
7,344.5 MiB RSS. The final assembly took 0.56 s and 911.2 MiB.
The axiom reports for `all_words` and `medium_safe` list only
`propext`, `Classical.choice` and `Quot.sound`. No native decision,
solver, production compatibility theorem or Rust change is involved.

### M4 follow-up. FIFO with state constraints

**Result.** FIFO raises the kernel verdict count to **25/26** (20 safe,
five violations). B-tree remains open. The new model required hand-written
Lean (0/1 automatic). [`safety`](../formal/experimental/f0029/FifoSafety.lean)
proves `SafeC` and source constrained safety for
`fifo.three_messages`. All 36 starts initialize without error and at least
one is admitted. No user invariant was requested. The obligations include
the generated bounds for both channels, raw progress, action and constraint
fault freedom, and invariant checks even on excluded states.

**What changed.** [Frame selection](../formal/experimental/f0029/ModelConstraintInput.lean)
factors only a final, nonempty list of state constraints from the selected
model in a single-file graph. The proof reconstructs its exact header,
entries, paths, spans and remaining graph. Plain production of evidence
still refuses the original constrained graph. [The constrained producer](../formal/experimental/f0029/ModelConstraints.lean)
checks the base and gathers ordered predicate evidence at every filter
occurrence. It proves completeness for that resolved input, target typing,
request correspondence including duplicates, equality of short-circuit
filter results, equality of admitted starts and moves and a safety
equivalence. The source test interprets the resolved requests directly.
Step constraints, terminal declarations and fairness remain outside this
fragment.

Auxiliary records retain declaration names through construction, spread,
projection and generated bounds. Contextual noninteger empty sequences,
head and tail have evidence and lowering rules. Empty head and tail
fault. The proof closes on arbitrary message values and arbitrary queue
length by splitting the four handshake bits and the queue's empty versus
nonempty cases. It checks the unfiltered steps, including length four.

**Controls and comparison.** The raw `buf_rcv` mutant sets acknowledgement
to two only when appending to an already full queue. The seven-move
admitted trace reaches the last sender. The eighth move gives an excluded
state violating the generated invariant. It cannot be appended as an
admitted step. Both implementations replay the failure at its predecessor
and reject the failure on the original. Kernel controls check earlier
truth, action and predicate fault freedom, and the exact false observation.
They also test a missing predicate, duplicate requests, ordered fault
handling and invalid sequence operations. Reusing one insertion span for
several new expressions in a development mutant led to a production
recording refusal. Distinct spans made both modes agree.

The separate differential compared all 3,864 admitted states in search
order, 9,624 raw successor occurrences, including 1,944 excluded, and
every state predicate, constraint result and step fault. The full census
also found a collateral constrained hit on `boulanger.three_procs`. Neither
it nor `die_harder.three_and_five` counts toward 26.


**Checks and cost.** The six new modules of `experimental-fifo` took
9.48 s summed wall and at most 1,651.3 MiB RSS, excluding dependencies.
`experimental-machine-census` took 187.96 s and 609.8 MiB. Both used
`delivery-v2/lane_lean.py` with the same guard and pinned options as
medium. Of 294 current and 264 pinned selections, production accepted
274 and 186 respectively in both modes. The replacement compared 27 on
each with zero differences, leaving 267 and 237 untested for agreement.
B-tree was the one cohort refusal. There were no replacement hits on
the 200 seeded and 64 focused inputs (113 and 48 production accepts).
These comparisons do not establish full frontend equivalence.

There are 25 new named theorems and one edited proof body,
`ValueIn.typed`. The `first_refusals` statement drops FIFO with its
proof body unchanged. The printed axiom sets for safety, preservation,
completeness and the mutant use only `propext`, `Classical.choice` and
`Quot.sound`. No Rust execution or reviewed claim changed.

### M4 follow-up. B-tree frontend

**Scope.** All 26 selections now have frontend evidence. **25/26** have
full kernel verdicts (20 safe, five violations). B-tree remains partial
and required hand-written Lean (0/1 automatic for this batch, 0/25 for the
full verdicts). [Preparation and initial safety](../formal/experimental/f0029/BtreeInput.lean)
for the original `btree.mc` derive the actual constants, three assumptions,
one generated check and five declared predicates in order, deadlock
policy, typing and source/core safety equivalence. The kernel proves
`Global` and `Local` at every initial state. Closure over reachable
states remains open. The mutant below contributes no verdict to the count.

**Coverage.** On the previous frontend the first refusal was the action
`get_value`. [Resolution](../formal/experimental/f0029/ModelResolve.lean)
now accepts ordered two-binder tuple map keys, singleton sequences with
a computed element and calls to static functions under the selected owner.
[Action blocks](../formal/experimental/f0029/ModelBlocks.lean) handle
conditional state values, projections and spreads from local states,
including shadowing. Positional `require let` patterns for declared
variants and `Some` check owner, arity and binding positions. They draw
one payload on a match and no payload on a mismatch. Their evidence uses
the existing sum, set, projection and action rules. The first prototype
forced all static functions into the executable fragment and refused
Consensus at the temporal property `success`. Only resolved functions
are now available for calls. The prior Consensus preparation test passed
again. This remains a safety fragment with no temporal verdict.

**Discrimination.** [Controls](../formal/experimental/f0029/BtreeControls.lean)
reject a wrong slot count, a tag from another type and removal of
`pivot_of`. A well-typed change from `KeyVal` to `KeyOnly` in
`find_leaf_to_add` blocks the first insert. The kernel proves the
two-state trace genuine, all observations true, fault freedom and
deadlock for this mutant, refuting safety in both semantics. The same
trace is valid without deadlock on the original. Production also
replays this distinction. [Executable probes](../formal/experimental/f0029/BtreeCompare.lean)
exercise missing reads and updates, all four insertions, root leaf,
nonroot leaf and inner root splits, duplicate rejection, then an update
and a read of the new value. They check phases, return values, predicates,
step faults and ordered successors against production.

**Checks.** The replacement agrees on 28 of 294 current and 28 of 264
pinned selections it supports, including the two collateral hits above.
The remaining 266 and 236 contribute no agreement evidence. The 200
seeded and 64 focused programs have no hits. Production plain and
recorded acceptance totals were unchanged from FIFO. For B-tree the
census checks the initial result and one search level with the outgoing
edges and observations at every visited state. These finite comparisons
do not establish the production compatibility theorem. The census took
183.08 s and 610.5 MiB. The three new `experimental-btree` modules used
28.64 s summed wall excluding dependencies, peak 5,380.1 MiB, under the
same guarded runner. Five new named theorems, zero existing proof-body
edits. The `first_refusals` statement now retains only the truncated EWD
graph. All five axiom reports use only `propext`, `Classical.choice`
and `Quot.sound`.

### M4a. Single-revision rebuild for [#548](https://github.com/vrai-lang/vrai/issues/548)

**Result at [7ea87af8e](https://github.com/vrai-lang/vrai/commit/7ea87af8e6a0f1c5854c7e6785301455f9615392).**
The 23 full verdicts reviewed at `c6b223e16`, medium substring and
FIFO were checked together. Of 26 selections there are 20 safety
results, five violations with replay, and one partial, B-tree. The
violations are Lost Update with two processes, Hanoi with three and
five disks, Missionaries and Cannibals and Queens. Initial safety at
B-tree and violations in controls do not increase the count. The
rebuild adds and edits zero proof bodies. **0/25** full verdicts used
zero model-specific Lean. The three most recent batches each needed
hand-written Lean. These are finite safety results for the requests
previously listed. Temporal claims and production equivalence stay open.

**Procedure.** The [run ledger](research/f0029-m4a-rebuild.tsv) records
each module, exit status, time, peak process RSS, object size and counts
of axiom reports and warnings. A fresh directory held every object,
including production dependencies. Regenerating `AtomInputs`,
`CohortInputs` and `IntegratedInput` from the study export and integration
fixture yielded byte-identical files. The existing export binary and
corpus were reused. No Rust build ran. The source and justfile hashes
were checked again at the end. The only concurrent edits were to the
roadmap in this document.

The sandbox denied the guard's slot lock when launched indirectly from
`just experimental-machine`, before any Lean work. The rebuild called
the individual `delivery-v2/lane_lean.py` commands directly in dependency
order, using pinned Lean 4.37.0, `-j1`, `-M16384`, fresh `-o` outputs
and `-DwarningAsError=true` on experimental and generated modules. At
most three independent processes ran concurrently under the normal
guard. The recipes in the [experimental justfile](../formal/experimental/f0029/justfile)
identify the inputs, dependency order and runner options. Shared imports
were compiled once. The ledger uses `unknown` where production log
truncation prevented an exact diagnostic count.

**Coverage of this run.** The rebuild includes both Lost Update proofs,
all atomic, integrated, specialization and cohort controls, trees,
chunked certificates, symbolic proofs, path partitions, counterexamples
and comparison modules. The storage worker processed the initialization
page with its checks. The full external snapshot database was not
regenerated. Snapshot safety was proved by induction. The three isolated
3b study files `Boundary`, `Challenge` and `Coverage` require the patched
checker copy and are outside the cohort build. The full Pipeline build
and repository-wide axiom audit did not run.

**Measurements.** All 287 direct guarded checks passed, covering 92
production dependencies, three generated inputs, 189 experimental
modules, two optional compiled comparisons and the census. Elapsed
time from workspace preparation was 2,902 s. Summed process wall
time was 7,508.41 s, CPU 7,469.17 s. The largest process was
`QueensReplay` at 10,474.0 MiB. The longest check was `SubstringSmall`
at 631.10 s. The 25 full verdicts and B-tree initialization were
matched individually to their printed axiom reports. All use only
`propext`, `Classical.choice` and `Quot.sound`. Of the 295 experimental
axiom reports, only `TwoPhaseCompiled` and `TwoPhaseCompiledControl`
add native decision axioms. Both are optional comparisons and neither
is counted as a kernel verdict.

**Production observations.** The 28 supported selections in each of
the 294 current and 264 pinned inputs matched, including the two
collateral hits. No agreement is inferred on the 266 and 236 remaining
inputs or on any of the 200 seeded and 64 focused programs. The separate
full-size differentials checked 655,200 Bakery initialization entries
and 65,536 Game of Life starts, transitions and observations. Simple
Regular matched at 390,625 configurations. Medium substring matched
across 1,007,232 visits. The Bakery and Life checks address the earlier
initialization comparison gap. No generated predicate, source
preservation premise or safety obligation is discharged by a differential.

**Open B-tree cost.** An exploratory comparison of `btree.mc` hit the
900 s CPU guard (900.61 s wall, 759.5 MiB peak). To reproduce the
expensive case, compare the result of `produce` with `reference` using
`LostUpdate.Differential.agree` at fuel 32. That fuel counts breadth-first
levels. The routine repeats search for the tree, verification and bad
trace, on both implementations, and compares each visited state's
successors and predicates. The [TLC reference](../spock/specs/tlc_answers.json)
lists 374,727 distinct states, 2,820,091 generated and depth 38. Those
are external reference counts, not Lean coverage. The short census and
directed split, update and read probes above are the available production
comparisons. The timeout is inconclusive. A larger closure check needs
a different strategy before another attempt. Keep this limitation with
the cohort counts for review.

### M4b. Finite certification pilot for [#558](https://github.com/vrai-lang/vrai/issues/558)

**Before the independent input.** The protocol at `691ac53c8` predates
the driver. The eight designated existing selections all produced their
expected verdicts with zero model-specific Lean. Two further safe
variants and five new negative variants also needed zero model-specific
Lean. No frontend changes, existing proof edits or changes to Rust.
The pilot retests eight of the 25 full M4a verdicts. It adds no new
corpus verdict. The independent author's selection is a separate gate
before M4c. It also stays outside the later blind ten-model challenge.

**What the kernel checks.** In [FiniteVerdict](../formal/experimental/f0029/FiniteVerdict.lean),
`Certified` records successful production for the actual graph and
selection, core typing, successful loading on both sides, nonempty
fault-free initialization and a result. A closed tree gives `Safe`
by `checkTree_sound` and source safety by preservation. The entries
need not be minimal or all reachable. A violation proves the trace in
both semantics, no earlier bad observation, the final diagnosis,
specific replay and the negation of both safety claims. Trace lists
put the final state first. Check step faults, then all predicate faults,
then the first false predicate, then enabled deadlock. A named failure
checks the original occurrence, owner and member, core slot after the
generated check and fault freedom. A generated failure and a deadlock
also require clean replay. Fault reports identify the phase and, for a
predicate, the slot. They make no claim to locate the failing subterm.

[FiniteGenerate](../formal/experimental/f0029/FiniteGenerate.lean) calls
an untrusted bounded BFS. Its JSON candidate contains the raw Surface
export, selection and either values for a tree or a classified trace.
[FiniteVerify](../formal/experimental/f0029/FiniteVerify.lean) reads
the requested input separately, checks a typed JSON round trip and
input equality, quotes data and recomputes production. The same
template proves selection membership and `Certified` on each run.
It uses the P5 chunk proof for a tree and kernel reduction for a trace.
The file decoder, exporter, quotation, summary and orchestration remain
outside the theorem. The theorem starts at the quoted Surface AST.
This establishes finite safety or its refutation in the experimental
semantics. It gives no temporal result or general production equivalence.

The verifier's transitive source imports, including the leaf itself,
cover 36 experiment modules and 57 other repository modules. Generation
uses 37 and 57 respectively. Neither imports a cohort proof or generated
corpus graph. Verification does not import `FiniteSearch`. The pilot
module directory contained no experimental model proofs. The four
new named proofs are `replay_sound`, `certify`, the reusable `verified`
template and the regression-only `rejected` template. There are 334 new
Lean lines including 24 for rejection. All successful template checks
reported only `propext`, `Classical.choice` and `Quot.sound`.

**Observed results.** All expected properties below are `State`
members. A pair of indices gives the zero-based source occurrence
and core slot. A count for a safe result is tree entries, for a
violation it is trace states. Times are per guarded invocation in
seconds. Peak is the larger process peak in MiB. Bytes include the
export in the untrusted candidate. These are local observations,
excluding export, build and orchestration.

| Input and selection | Expected and verified | Count | Search | Verify | Peak | Bytes |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| lost_update.one_proc | safe, no_lost_update | 3 | 0.31 | 1.05 | 665 | 17,743 |
| tcommit.three_rms | safe, consistent | 34 | 0.33 | 2.30 | 1,391 | 26,407 |
| asynch_interface.three_data | safe, generated check only | 12 | 0.32 | 0.77 | 623 | 9,167 |
| channel.three_data | safe, generated check only | 12 | 0.31 | 1.10 | 641 | 11,620 |
| simple.five | safe, generated check, p_correct and inv | 723 | 0.73 | 52.99 | 3,653 | 641,668 |
| lost_update.two_procs | clean failure of no_lost_update (0,0) | 5 | 0.33 | 1.09 | 691 | 18,792 |
| hanoi.three_disks | clean failure of not_solved (0,1) | 8 | 0.32 | 1.40 | 894 | 17,561 |
| missionaries_and_cannibals.three_each | clean failure of solution (0,0) | 12 | 0.34 | 3.06 | 1,766 | 22,317 |
| simple.five, N changed from 5 to 3 | safe, same predicates | 51 | 0.41 | 5.60 | 2,133 | 53,323 |
| asynch_interface.three_data, remove d3 | safe, generated check only | 8 | 0.44 | 1.05 | 608 | 8,664 |

The largest tree used 12 chunks. Deadlock checking is disabled on
lost_update and tcommit in this table. It is enabled on the other
inputs. Both simple runs checked `n_assump`. Changing N to zero
failed loading at assumption 0 and yielded no verdict. The pilot cap
is 1,024 distinct states including initial states. With cap 1,
lost_update.one_proc exceeded it during expansion and the asynchronous
interface exceeded it during initialization. Both were inconclusive.
The generic frame refused fifo.three_messages as unsupported. Its
existing dedicated constrained-state proof remains manual.

**Classification and rejection.** The [regression harness](../formal/experimental/f0029/finite_cases.py)
checks 31 cases, including the ten rows above. Setting rdy to 2 broke
the generated bound in two states. Enabling deadlock on one_proc found
a terminal state in three. Initializing x to the signed maximum led to
a step fault in two. Overflow in the property gave a slot-0 predicate
fault in three. A false slot 0 and overflowing slot 1 at the same
initial state gave a slot-1 fault. Both intact artifacts for lost_update
passed rechecking with search skipped.

All ten corruptions failed verification with a nonzero exit, an
inconclusive receipt and no claim file. Changing the graph or selection
failed at input binding. For the other eight, [FiniteReject](../formal/experimental/f0029/FiniteReject.lean)
separately proved `ready = true` and `accepts = false`. They drop a
required successor, skip a trace step, change the named member, change
the occurrence, change the core slot, relabel a clean violation as a
step fault, relabel an overflow as a property failure or suppress the
simultaneous fault. The first prototype wrote a success summary after
a failed tactic. The fix checks the proof's axioms before writing
metadata and publishes a verdict only after successful process exit.
Two guard process samples timed out during member and graph corruption
tests. Both checks were rerun in fresh directories under the same guard.
The interrupted attempts supply no rejection evidence.

**Reproduction.** Use the opt-in recipes in the experiment justfile.
`experimental-finite` takes the lane runner and an empty absolute
module directory. `experimental-certified` takes that runner and
directory, the existing `surface_ast_dump` from `experimental-study`,
an absolute source path, selection and a fresh output path under
`/private/tmp`. Optional arguments are the state cap and an absolute
candidate path for independent recheck. `experimental-pilot` takes the
runner, modules, exporter and a fresh output path. Only the harness
knows the regression names. The pilot used the M4a dependency objects
and checked the new modules with stock Lean 4.37.0, one thread,
warnings as errors and the unchanged 16 GiB lane guard. The sandbox
requires direct lane invocations for slot locking. The recipes were
dry-run and their export, guarded checks, receipt generation and
regression assertions executed separately. The nested recipe launch,
full Pipeline and repository-wide axiom audit were not run.

#### M4b independent holdout result

**Certified violation, matching the sealed expectation.** An independent
author who had not seen the driver supplied `holdout.spock`, selection
`head_on`. The input SHA-256 was verified before export and again after
the run. The worktree was clean at the frozen driver revision
`c081d96cea853316f61f720df673ae5c7aa215b4`. One invocation used the
unchanged `experimental-certified` phases described above, a fresh
directory, cap 1,024, no recheck and the original 16 GiB guard. The
manifest was opened only after the result was recorded. No retries,
tuning, model-specific Lean, proof edits or frontend changes.

The kernel certified a fault-free violation of `State::no_head_on` in
six distinct trace states and five transitions, with no earlier bad
observation. The generated bound occupies slot 0. `State::single_green`
is the first declared invariant and passes on this trace.
`State::no_head_on` is source occurrence 1 and core slot 2 (zero-based).
The model disables deadlock checking and has no assumptions. Reading
the recorded states in chronological order gives `arrive(0)`,
`enter(0)`, `arrive(1)`, `flip(1)`, `enter(1)`. The light changes while
the first car is still on the bridge. Each direction then has one car
on the bridge although only direction 1 has a green light.

The manifest matched the input digest, file, selection, property
order, failing property and both trace lengths. Its separate checker
at `167730db3287c4fea1401cb87222b70ad4220310` reported 32 distinct
states and 63 generated at depth 6 when it stopped. The pilot receipt
counts trace states only. There is no comparison of search counts,
full reachable count or proof of shortest length.

| Guarded phase | Wall s | CPU s | Peak MiB | Exit |
| --- | ---: | ---: | ---: | ---: |
| Generation | 0.319748 | 0.257511 | 488.56 | 0 |
| Kernel verification | 1.504398 | 1.431379 | 877.92 | 0 |

Combined guarded wall time was 1.824146 s, excluding export and
orchestration. The 25,655-byte candidate includes the Surface export.
The verifier printed only `propext`, `Classical.choice` and `Quot.sound`.
Both Lean leaf files matched the frozen templates byte for byte.

| Artifact | SHA-256 |
| --- | --- |
| Input | `0931fdd5abf11f8c0df8e3f32e6d091dbcbec49876ddb2de4eb93efaed590e49` |
| Author manifest | `735078cfef9d021dfe9850687c7ee7c7c89ded847a1ecd64eb4d97eba0f1e704` |
| Candidate | `8aa5e3b3e5940f2caeca806fce61a03251ea8b837c82d9c41232b850b8576539` |

The pilot now has 8/8 existing selections, 2/2 changed-size inputs
and 1/1 independently authored input with zero model-specific Lean.
The holdout counts toward [#558](https://github.com/vrai-lang/vrai/issues/558)
only. M4a stays at 25/26 full verdicts. The ten fresh inputs for
[#556](https://github.com/vrai-lang/vrai/issues/556) remain separate.
Fleet reviewer scalar35 reported READY at `37ee0de07` for M4a and M4b,
including an independent replay of the holdout with matching digests.
The Python 3.10+ dependency at `finite_cases.py:101` remains a portability
follow-up while the finite driver is frozen.

### Finite certification scaling plan after M4b

**Proposal only.** Keep the 1,024-state pilot and its holdout unchanged.
Test a paged certificate that still proves the existing `checkTree`
equation. Measure the cost of checking real B-tree states and importing
the combined proof **before** paying for full enumeration. No driver
work or additional B-tree run is part of this plan.

**Why a higher cap is insufficient.** The [TLC reference](../spock/specs/tlc_answers.json)
for `btree.mc` reports 374,727 distinct states, 2,820,091 generated and
depth 38. That is roughly 366 times the pilot's distinct-state cap.
The counts are sizing inputs. Neither the number of Lean states nor
their safety follows from them. The 900 s M4a timeout measured a
repeated two-implementation differential. It does not time a single
closure check.

| Existing evidence | Consequence for the next experiment |
| --- | --- |
| The pilot checks 723 Simple entries in 52.99 s. P5 checks 2,641 request-store entries in 250.01 s. | At those respective rates, 374,727 entries would take about 7.6 or 9.9 serial hours. This arithmetic illustrates the granularity problem. B-tree throughput is unknown. |
| The snapshot queue stored 303,966 full keys in 51.59 MiB with 151,391 pending. | Disk search looks plausible. The later snapshot theorem uses an inductive argument. Neither result measures paged kernel checking. |
| B-tree has two 8 × 4 maps, integers and a split sequence. | The snapshot codec has single-digit lengths and lacks integers and sequences. Measure a lossless encoding first. At 4 KiB per row, keys alone would take 1.43 GiB before indexes, journals or proof terms. |

**Separate the three costs.**

1. **Discovery.** [FiniteSearch](../formal/experimental/f0029/FiniteSearch.lean)
   keeps all discovered values and reverse paths in memory. Adapt the
   [snapshot queue](../formal/experimental/f0029/snapshot_storage.py)
   to store exact, round-tripped values, an expansion cursor and one
   predecessor per discovered state. Preserve constructor tags, signed
   values, map and sequence order and full lengths. Commit expansion
   and new rows atomically. Distinguish a complete zero-successor row
   when deadlock checking is disabled from a truncated reply. Bind
   resume to the same graph, selection, policy, encoding and search
   order. Reconstruct a candidate trace
   on the first bad observation and require the unchanged kernel replay
   and classification. A pending frontier gives no safety verdict.
2. **Quotation and membership.** The pilot reads one JSON artifact and
   rebuilds a tree from a list. Freeze the discovered values in a
   balanced tree ordered by Lean's comparison, with named constant
   subtrees small enough to quote separately. Share identical immutable
   components by exact value. Build data declarations before proofs so
   cyclic transitions introduce no cyclic proof imports. Every leaf
   proof refers to **the same root T**, model and request. SQLite
   ordering, row IDs and successful external lookups prove nothing.
3. **Kernel work and composition.** Today's [P5 scheduler](../formal/experimental/f0029/CertificateChunks.lean)
   reduces slices of a whole list in one invocation. Instead prove
   `subtree.all (checkAt M T) = true` per subtree. At every join check
   the separator state too and compose both child equations by the
   definition of [Tree.all](../formal/Pipeline/Pipeline/Tree.lean).
   Check every successor by full-value membership in T, including
   transitions crossing page boundaries. Prove `checkGlobal M T` once
   for all starts. Recover [checkTree_sound](../formal/Pipeline/Pipeline/Check.lean)
   and the same typing, loading, nonempty initialization and safety
   guarantees for source and core via
   [FiniteVerdict](../formal/experimental/f0029/FiniteVerdict.lean).
   A collection of successful jobs cannot replace the final theorem.
   Measure the root import and final assembly separately. Named constants
   may still retain too much data in each process.

**Decision gates, in order.**

1. Compare the original and paged proofs on two-phase commit, Simple
   and the request store. Require the same safety guarantees and break
   a cross-page successor, initial state, separator and last page
   independently. Reject mismatched roots, stale model bindings and
   incomplete recovery after an interrupted transaction. Check actual
   rejection separately from resource failure. Keep the existing
   simultaneous-fault and B-tree blocked-insert replays.
2. Close smaller B-tree instances varying the key domain first. On the
   original constants, cost the existing directed probes for read,
   update, duplicate insert, each split and high-fan-out Ready states.
   Include all three assumptions, generated bounds, five named
   invariants, step faults and enabled deadlock checking. Separate
   evaluation cost from membership, quotation and import cost. A sample
   or smaller instance cannot close `btree.mc`.
3. Double the number of pages at fixed page size and test a cold final
   import at each scale. Record discovered, expanded and pending counts,
   successor occurrences and cross-page fraction, bytes per key,
   temporary and persistent disk peaks, CPU, wall time, peak RSS per
   phase, largest output file and axioms. Size work by the slowest
   observed phase and fan-out. Project the full job count, disk and
   serial cost from those measurements before scheduling the original.
   Run only if each job including final assembly fits the unchanged
   16 GiB, 900 CPU-second, 1,080 wall-second and 64 MiB direct output
   file limits with headroom. Keep lane admission and aggregate guards.
4. On the unchanged original input, require a fresh kernel rebuild of
   the composed result or a checked counterexample. Compare counts and
   investigate differences from TLC separately. A closed cover may
   include unreachable states. Do not claim an exact reachable count
   from closure alone. Track zero model-specific Lean separately.

**When to stop.** If import cost grows past the projected budget, stop
before full enumeration. Smaller leaf jobs cannot cure a root that
will not load. If evaluation dominates even with bounded imports,
consider a proved representation via [Pipeline.Rep](../formal/Pipeline/Pipeline/Rep.lean).
For example, investigate whether value payloads can be abstracted
while preserving all starts, observations including generated checks,
faults, enabledness and successor coverage. A model-specific proof
would count as manual. Either change of approach needs a separate
decision. On exhaustion or repeated attempts without new evidence,
return inconclusive with the first unclosed obligation, input, page,
resource log and reproducer. Retain the stock kernel, independent
source semantics, F0028 requirements and opt-in Rust boundary.

### M6 feasibility protocol for [#557](https://github.com/vrai-lang/vrai/issues/557)

This pilot runs ahead of M4c and B-tree scaling. The milestone ordering
outside the pilot stays unchanged. Commit this protocol before implementing
the generator. Keep the finite driver frozen at `c081d96ce`. This is an
experimental stock-kernel test. No SMT, native proof decisions, reachable
state enumeration, model-specific Lean, imported model proofs or changes
to ordinary Rust checking. No invariant discovery.

**Inputs in order.** Use the unchanged Surface exporter and the general
evidence frontend. The user supplies Boolean methods in the ordered
`invariants` list. Try their conjunction itself as the inductive assertion.
Include representation facts for total maps and finite carrier membership
only when their initialization and preservation are also proved. Do not
assume an action is enabled, an evaluation succeeds or an arbitrary
`Val` is a well-formed record.

1. [Snapshot store](../spock/specs/key_value_store.spock), `small`.
   Prove the two clauses of `State::tx_lifecycle` on the original two
   keys, two values and three transactions. Cover open, add, update,
   remove, rollback and close, including merge and missed-write
   notification. Deadlock checking stays on.
2. Negative control on a separate copy. Append a second Boolean method
   `State::no_open` with body `self.tx.is_empty()` and include it after
   the original invariant. It holds initially. Opening the first ID
   should break preservation at the second occurrence. Require a
   kernel-checked precondition, actual step and false postcondition
   with the occurrence identified. A failed tactic or a rejected
   input alone is insufficient. Failure of induction in general
   does not establish reachability.
3. [Transaction commit](../spock/specs/tcommit.spock), `three_rms`.
   Reuse the same machinery for `State::consistent` and the original
   three managers. Include prepare, commit and abort. Respect the
   disabled deadlock check. No new model case in the generator.

**Fixed target fragment.** First-order records, finite atom domains,
nullary variants and options, total and nested maps over those domains,
sets, field selection and record updates, lookup, point update,
tabulation, literals, membership, union, intersection, difference,
emptiness, equality and disequality, Boolean connectives, implication,
conditionals and universal quantification over carriers or a state set.
Use the existing resolved nonrecursive helpers, lets, requirements,
finite choice and returned states. Instantiate finite binders or split
symbolic conditions as needed. No listing of concrete state assignments,
BFS, bounded histories or hand-coded step or invariant equations.
Unsupported forms and missing proof rules must identify the affected
obligation. This list specifies the attempt, not achieved coverage.

**Required output per input.** Derive obligations from the selected
checked graph, keeping every generated and declared observation.

- Initialization requires successful loading and assumptions, fault-free
  nonempty initialization and the assertion on **every** start.
- Preservation quantifies over arbitrary states satisfying the assertion
  and every actual successor. Account for all action branches, guards
  and binders. Record the failing predicate or remaining universal goal.
- Safety requires all observations true without faults, step fault freedom
  and progress wherever required. Reusing the asserted predicate for
  its own observation leaves the other checks mandatory.

Compose these facts by induction to obtain source and core safety
only when all are proved. Count the three parent obligations separately
from subgoals and witnesses. Record the proof rules reused, edits and
new theorems, guarded time, peak RSS, axiom reports, unresolved goals
and zero-enumeration and model-specific Lean counts. Preserve the 16 GiB
guard. If attempts repeat without new evidence, stop that approach,
record the smallest failing obligation, reproducer and cost, and escalate.
Try the other input independently. A partial result cannot certify safety.

### M6 induction pilot results for [#557](https://github.com/vrai-lang/vrai/issues/557)

**Both original selections proved safe from their existing Surface
invariants.** The control was refuted at preservation. The protocol
was committed at `65f7a4c8a` before implementation. All three inputs
used identical Lean files. Zero handwritten model-specific Lean,
zero imported model proofs and zero reachable-state enumeration.
No Rust, production checker or M4b driver changes. These are alternate
proofs for two existing verdicts. They do not increase the corpus count.

| Selection | Initial | Local safety | Preservation | Instantiated returns | Result |
| --- | --- | --- | --- | ---: | --- |
| Snapshot `small` | proved | proved, including progress | proved | 39 | safe, source and core |
| Snapshot plus `no_open` | proved | proved, including progress | refuted | 39 | clean violation, source and core |
| Commit `three_rms` | proved | proved, progress disabled by model | proved | 9 | safe, source and core |

Eight of nine parent obligations were proved and one was disproved.
None remains unresolved on these inputs. Local safety is conditional
on the assertion. The control illustrates why preservation is needed
before concluding safety on reachable states.

**What the kernel checked.** [Induction](../formal/experimental/f0029/Induction.lean)
takes the selected evidence graph. The assertion combines representability
with successful true results for every generated and declared observation.
All three selections had zero generated observations. The start check
includes loading, assumptions, fault freedom, nonemptiness and every
initial observation. The base proof puts every start in the representation.
The step proof covers every successor of any asserted state. Local safety
extracts the observation results and separately requires fault freedom
of the entire step and progress under the configured deadlock policy.
`conclude` inducts on source reachability including stutters, then applies
`Checked.safe_iff`. The final theorem includes selection, successful
evidence production, core typing, both loads and both safety statements.

[Columns](../formal/experimental/f0029/InductionColumns.lean) derives
a product of arbitrary values and lists from the checked state shape.
The snapshot has eight value columns (store and snapshots) and seven
list columns (active IDs, written and missed sets). The representation
fixes the map keys and requires active IDs to belong to the three-ID
carrier. Both facts must hold initially and survive every update.
Commit has three arbitrary values and no membership premise.
[Claims](../formal/experimental/f0029/InductionClaims.lean) generates
the initialization proof and proves the logical assertion equivalent
to the actual observations on these rows. [Steps](../formal/experimental/f0029/InductionSteps.lean)
generates equations for the source interpreter on arbitrary rows and
proofs over choices, guards and returns. The untrusted generator emits
Lean declarations internally. The equations must pass kernel equality.
A bad encoding or a missing branch can prevent proof completion.

The snapshot proof checks both lifecycle clauses, including the close
merge and notifications. Three opens and three groups of four adds,
four updates, two removes, rollback and close give 39 return sites
after binder instantiation. Membership controls the dynamic draw.
If no ID can open, the first ID is active and rollback is available.
Commit has prepare, commit and abort for each of three managers.
These counts measure symbolic branches. No concrete state assignments
are listed. Cost can grow with carrier products, state shape and
case splits even when reachability is never explored.

**Discriminating failure.** On the separate [control](../formal/experimental/f0029/induction_control.py),
the failed proof included the impossible goal `canonSet [Val.atom 0] = []`.
[Refute](../formal/experimental/f0029/InductionRefute.lean) imports
the successful safety stage only. It tests a single substitution,
the first initializer and its first successor, and checks the first
false declared occurrence. Opening `t1` from the empty store leaves
`tx_lifecycle` true and makes `State::no_open` false at source
occurrence 1 and core slot 1 (zero-based). The kernel verified the
precondition, fault-free step, Boolean post-observations, earlier true
slots and false result. This proves `¬ Preservation`. Separately,
`Checked.Violation` proves a clean two-state replay and unsafety on
both sides. No search for a path was needed. A failed tactic alone
would leave preservation unresolved.

**Cost.** Guarded stock Lean 4.37.0, one worker, 16 GiB limit,
warnings as errors. Times sum sequential guard measurements, excluding
export, orchestration and previously built shared frontend dependencies.
Peaks are the largest per-process RSS. Each phase cell is wall seconds
and peak MiB. The control includes the failed preservation attempt.

| Input | Input and start check | Base | Safety | Preservation | Refutation | Wall s | CPU s | Peak MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Snapshot | 1.53 / 854 | 2.04 / 1,276 | 3.83 / 1,364 | 10.85 / 1,066 | n/a | 18.25 | 17.89 | 1,364 |
| Control | 1.71 / 871 | 3.78 / 1,280 | 4.21 / 1,369 | 3.36 / 1,029 | 2.99 / 1,459 | 16.05 | 14.57 | 1,459 |
| Commit | 0.76 / 639 | 0.85 / 1,048 | 0.96 / 1,073 | 0.75 / 942 | n/a | 3.31 | 3.11 | 1,073 |

The ten additional shared builds cost 6.16 s wall, 5.26 s CPU and
985 MiB peak once. The 11 new Lean files contain 862 lines and 42
explicit theorem declarations. The generator adds 15 theorem declarations
on snapshot, 11 through safety on the control and five on commit.
The failed control phase receives no proof credit. No existing Lean
statements or proof bodies changed. Reused pieces include the evidence
frontend, Surface quotation, `AllResults`, `MapWitness`, `SourceBool`,
`Pipeline.SymEval` and clean violation replay. The second model exposed
two gaps in the new shared preservation tactic. It now handles a domain
already discharged by simplification and proves exclusions from compound
guards by introducing the contrary case. All three final runs used these
same rules.

**Reproduction and trust.** In the experimental [justfile](../formal/experimental/f0029/justfile),
`experimental-induction-modules` takes the lane runner and a fresh
absolute module directory. `experimental-induction-pilot` takes those
paths, the Surface exporter from `experimental-study` and a fresh output
path under `/private/tmp`. `experimental-induction` takes a single
absolute source path and selection before the output path. The sandbox
requires direct lane invocations for the slot lock. The recipe setup,
13 guarded input phases and receipt checks ran separately. Shell syntax
was checked on expanded recipes. The nested recipe was not run end to
end. Neither terminal module imports `FiniteSearch` or a model proof.
Both transitively import `Pipeline.Search` through `Pipeline.Replay`
and `Pipeline.Verify`. The induction proofs do not run search.
Fleet reviewer scalar35 reported READY at `a8c2e08d8` for the pilot.
All accepted terminal proofs passed the axiom
allowlist (`propext`, `Classical.choice`, `Quot.sound`). The failed
preservation process exited nonzero and its error recovery terms were
excluded. No SMT or native proof decisions. The full Pipeline build and
repository-wide axiom audit were not run for this experimental change.

**Boundary.** As an extra refusal check after the protocol, the same
recipe on [lost update](../spock/specs/lost_update.spock) `one_proc`
passed input and stopped at `InductionBase` with `unsupported initial data`
(integer column, 1.22 s wall, 903 MiB peak). All three induction
obligations remain unresolved there. Its earlier verdict is unchanged.
The pilot handles a singleton initializer, fixed atom-keyed maps,
carrier-instantiated indices and the Boolean, set, option and variant
forms exercised above. State-set quantification and draws require a
proved carrier bound and supported conjunction or choice positions.
Progress and counterexample selection use limited strategies. Arbitrary
nesting, invariant discovery, production equivalence and every-N
verification remain open. The trusted input boundary is the quoted
Surface graph. The exporter and shared representation primitives keep
their earlier qualifications.

### M6 plan for signed integer state (#557)

**First refusal at `a8c2e08d8`.** [Lost update](../spock/specs/lost_update.spock)
`one_proc` passed `startsOK`. [`unpack`](https://github.com/vrai-lang/vrai/blob/a8c2e08d8caf877132a7d74740c7259e7704c6dd/formal/experimental/f0029/InductionClaims.lean#L16-L27)
reaches `x = 0` before generating the assertion. Its literal printer
omits `Val.int`. Add one case quoting the signed payload with parentheses.
Keep the existing `Val` columns, including atom-indexed map entries such
as `reg[a]`. Require the kernel to reconstruct the exact initial row.
Test zero, negative values and both signed 64-bit endpoints.

**Smallest step through the write.** Extend [symbolic evaluation](https://github.com/vrai-lang/vrai/blob/a8c2e08d8caf877132a7d74740c7259e7704c6dd/formal/experimental/f0029/InductionColumns.lean#L105)
with total-map `.len` and addition of a literal to a scalar read.
Check length against the canonical key domain and normalize finite
`all` in the antecedent of `no_lost_update`. Thread the actual
[checked result](../formal/experimental/f0029/ModelSource.lean#L280-L283)
through [return generation](https://github.com/vrai-lang/vrai/blob/a8c2e08d8caf877132a7d74740c7259e7704c6dd/formal/experimental/f0029/InductionSteps.lean#L6).
Prove the integer tag and in-range sum under the enabled guard before
emitting a successful row. An enabled write at `reg[a] = 2^63 - 1`
must fault. A disabled write must skip the addition.

**Why a stronger assertion is needed.** With `pc[a] = Write`, `x = 0`
and `reg[a] = 1`, the original implication holds. Writing gives `Done`
and `x = 2`, violating it. Check this substitution as a failure of
induction only. [Exact reachability](../formal/experimental/f0029/LostUpdate.lean#L37-L61)
excludes that state. On a separate Surface copy keep the original
request and add `all p: Proc { (self.pc[p] == Read ==> self.x == 0) &&
(self.pc[p] == Write ==> self.reg[p] == 0) }`. Reading establishes the
register fact and writing yields exactly one. Require all three obligations
in stock Lean without model-specific Lean, state enumeration or SMT.

**Coverage forecast.** Among the [28 frontend hits](../formal/experimental/f0029/ModelCensus.lean#L43-L72),
both `lost_update` selections should reach step
obligations. Target safety only for strengthened `one_proc`. Keep the
existing both-read-zero replay for `two_procs`. [Die Harder](../spock/specs/die_harder.spock)
`three_and_five` gains initial row quoting but still needs comparisons
and subtraction. Both `asynch_interface.three_data` and `channel.three_data`
need multiple starts and subtraction. Integer-keyed maps in `simple.five`
and sequences in both `least_circular_substring` selections remain
outside this step. Expect zero new full verdicts on unchanged inputs.

### M6 integer-state protocol for [#557](https://github.com/vrai-lang/vrai/issues/557)

Freeze these inputs and outcomes before implementation. Use the
[original graph](../spock/specs/lost_update.spock) and isolated Surface
copies. Keep the original domain, transitions, deadlock policy and
`no_lost_update` at occurrence 0. “Strengthened” appends one Boolean
method with the two implications above at occurrence 1. Change no
corpus files. Restrict the extension to signed scalar initializers and
atom-indexed map values, total-map length, finite universal antecedents
and checked addition of an integer literal to a scalar read.

| Input | Required kernel evidence |
| --- | --- |
| Strengthened `one_proc`, original start | Initialization, preservation and local safety imply source and core safety. Both observations retained. |
| Original `one_proc` | Prove initialization. Refute preservation at the supplied `(x, pc[a], reg[a]) = (0, Write, 1)` with a fault-free step to `(2, Done, 1)`. Check representability, true precondition and false occurrence 0 against the original model. No reachability or unsafety inference. |
| Overflow copy of original `one_proc`, start `(0, Write, 2^63 - 1)` | Initialization succeeds. Refute local safety at the actual start. Require true observations, a step fault and no wrapped successor in both semantics. Prove unsafety by error replay. A false invariant, failed tactic or input refusal cannot pass. |
| Strengthened `one_proc`, initial register replaced in turn by `2^63 - 1`, `-1` and `-2^63` | Prove the exact initial values and all three obligations on each copy. The disabled write must leave the read free to overwrite the register with zero. |
| Original `two_procs` | Prove initialization and check the existing both-read-zero witness against the original graph by replay only. Require a clean occurrence-0 violation in source and core at `x = 1` with map length two. Count this as replay, never as induction. |

Use the same templates across inputs. A supplied row or trace is
untrusted data. Keep substitution separate from reachable replay.
Report every open obligation, including those blocked by an earlier
phase. Recheck the three pilot outcomes unchanged. Record proof changes,
guarded time, peak RSS and axioms. Keep the stock kernel, 16 GiB guard,
zero handwritten model-specific Lean, zero reachable-state enumeration,
no SMT and the frozen M4b driver. Stop and escalate repeated failures
without new evidence with the first failing goal and reproducer.

### M6 signed integer results for [#557](https://github.com/vrai-lang/vrai/issues/557)

All seven outcomes fixed at `3d09f3f71` checked. **Four strengthened
one-process inputs have inductive source and core safety proofs.**
The unmodified one-process request is true on reachable states but
fails preservation on arbitrary asserted states. The overflow copy
has a reachable step fault. The two-process result is a replay. The
existing M3 verdicts stand. No new unchanged corpus verdicts.

| Input | Checked result after successful initialization | Wall s | CPU s | Peak MiB |
| --- | --- | ---: | ---: | ---: |
| Strengthened, register 0 | Both observations, preservation and local safety | 3.85 | 3.49 | 1,055.9 |
| Original `one_proc` | Refuted preservation at occurrence 0 | 3.68 | 3.47 | 1,049.5 |
| Original predicate, start in Write at maximum | Refuted local safety, source and core unsafe | 4.51 | 4.09 | 1,053.9 |
| Strengthened, register `2^63 - 1` | Safe, write disabled on entry | 3.73 | 3.54 | 1,053.8 |
| Strengthened, register `-1` | Safe | 3.64 | 3.44 | 1,053.8 |
| Strengthened, register `-2^63` | Safe | 3.98 | 3.64 | 1,056.3 |
| Original `two_procs` | Five-state clean replay at occurrence 0 | 3.43 | 3.25 | 1,092.6 |

**What changed.** Before the change the strengthened input passed
`InductionInput` and failed at `InductionBase` with `unsupported initial data`.
The [initializer](../formal/experimental/f0029/InductionClaims.lean)
now quotes signed payloads in the existing value columns. The
[generator](../formal/experimental/f0029/InductionColumns.lean) uses
the width of a total atom table for length. Kernel equality checks
the actual canonical domain length in the observation equation.
[Return proofs](../formal/experimental/f0029/InductionSteps.lean)
carry a checked addition as an evaluation result through the step
equation. Only under the branch guard may the proof extract a successful
value. This requires the integer tag and signed 64-bit range check.
The two facts in `State::phases` are supplied in
[Surface copies](../formal/experimental/f0029/signed_cases.py). Reading
establishes register zero at Write, so the enabled sum is exactly one.
[Sample checks](../formal/experimental/f0029/InductionSample.lean)
verify the declared request order, singleton initial row and, on each
strengthened input, the exact fault-free first read overwriting the
register. No reachability search or handwritten model-specific Lean.

**Where induction stops.** The original assertion leaves the register
unconstrained at Write. The attempt to prove that its increment always
returns a value failed on both weak inputs. Separate kernel proofs settle
different questions.

- [Substitution](../formal/experimental/f0029/InductionSubstitution.lean)
  proves that the representable row `(0, Write, 1)` satisfies the assertion
  and steps without fault to `(2, Done, 1)`, where occurrence 0 is false.
  Local safety remains undischarged. This supplies no path from a start.
- [Fault](../formal/experimental/f0029/InductionFault.lean) checks the
  overflow copy's true initial observations, empty successor list and
  step error in both semantics. Error replay refutes both global safety
  claims. Universal preservation was blocked by the failed safety phase.
- [Replay](../formal/experimental/f0029/InductionReplay.lean) checks the
  supplied history with both reads before either write. The last value
  is one for two processes. Neither universal step obligation was
  attempted on this replay-only selection.

**Proof accounting.** Six new explicit theorems. Two existing experimental
statements generalized to Booleans (`imp_left` and `test_true`). Only
`imp_left` changed its proof text. The shared preservation tactic and
generated observation and return scripts changed too. In particular,
the first Boolean normalization left nested conjunctions open in
transaction commit. Generalizing `test_true` restored that proof.
Each positive integer run generates five theorems (two base, two
safety, one preservation) over two instantiated returns. No existing
model-specific proof, production code, corpus file or finite driver
changed.

**Checks.** Use `experimental-induction-modules` then
`experimental-induction-signed` and `experimental-induction-pilot`
with the same arguments as the pilot and distinct fresh output paths.
The optional witness and evidence kind select the claim to check.
A failed tactic never certifies a negative outcome. Across the seven
integer inputs 32 guarded phases succeeded and two failed as described
above. They took 26.81 s wall and 24.92 s CPU including failed attempts.
Six shared induction modules cost 3.34 s wall and 938.7 MiB peak on
prebuilt dependencies. The three pilot regressions reproduced both
safe results and the `no_open` refutation in 35.69 s wall, 1,458.8 MiB
peak. Four further attempts failed as required when the expected
maximum register was changed to zero, the substitution post-value to
three, the middle read state removed or an error asserted at the clean
original start.

All 90 leaf-file copies matched the nine shared templates. Accepted
terminal proofs used only the pilot axiom allowlist. The same stock
kernel, 16 GiB guard and import boundary apply. The recipe setup,
guarded Lean calls and receipt checks ran separately under the lane
lock restriction. Times exclude export and orchestration. No SMT, native
decisions, full Pipeline build or repository-wide axiom audit. This
covers the fixed expression forms and supplied strengthening only.

### M6 corpus coverage and next proof families (#557)

Fleet reviewer scalar35 reported READY for the integer extension at
`f201f9666`. **Two unchanged selections have automatic induction proofs.
One more needs a supplied Surface strengthening.** Count a selection
once, regardless of parameter controls, alternative proofs or archive
copies. The [frontend census](../formal/experimental/f0029/ModelCensus.lean#L43-L72)
admits the same 28 selections in 294 current and 264 pinned requests,
including constrained models. M6 uses the ordinary frontend only.
The [column generator](https://github.com/vrai-lang/vrai/blob/f201f966675fe702b58e7dc5a56071873b14cd89/formal/experimental/f0029/InductionColumns.lean#L62-L74)
still requires atom carriers for table keys and set elements, no sequence
columns and a single initial row for the base proof. Signed literals,
total map length and checked addition on returns extend the values
it can handle. They do not admit integer-indexed tables.

| Scope at that head | Selections | Induction coverage |
| --- | ---: | --- |
| Unchanged | 2 | [Snapshot store](../spock/specs/key_value_store.spock) `key_value_store.small` proves both lifecycle clauses and progress. [Transaction commit](../spock/specs/tcommit.spock) `tcommit.three_rms` proves consistency with deadlock checking disabled by the model. |
| Strengthened | 1 | `lost_update.one_proc` needs `phases` on a copy. The original assertion fails preservation on an unreachable row. |
| Other M4a safe selections | 17 | Shared blockers below. Existing finite certificates and handwritten proofs give no automatic induction credit. |
| M4a violations | 5 | `lost_update.two_procs` has clean replay evidence in M6. Both Hanoi sizes, `missionaries_and_cannibals.three_each` and `queens.four` also violate their requests. None is a safety target. |
| Open or outside M4a | 3 | `btree.mc` still needs sequences, compound keys and recursive reasoning. `boulanger.three_procs` needs constrained semantics. `die_harder.three_and_five` needs comparisons and checked subtraction even to address its jug goal. No verdict inferred. |

**Observed first stops.** Eight additional unchanged inputs passed
`InductionInput`. The guarded phases of `experimental-induction` used
the same templates as the reviewed runs. The 17 phase attempts took
19.10 s wall and 13.14 s CPU, peak 1,177.3 MiB, excluding export and
orchestration. A refusal leaves all later obligations open.

| Selections | First diagnostic |
| --- | --- |
| `asynch_interface.three_data`, `channel.three_data`, `consensus.inductive` | `InductionBase` reported `expected one initial row` |
| `simple.five`, `dining_philosophers.anim`, `two_phase.three_rms` | `InductionBase` reported `non-atom carrier` |
| `die_harder.three_and_five` | `InductionBase` reported `unsupported expression` |
| `kvstore.three_keys` | Base passed. `InductionSafety` reported `unsupported expression` |

**Estimated return on shared proof work.** Among the 17, multiple starts
occur in 12, integer or integer-pair map keys in 11, and payload matching
or structured messages in five. The 12 exclude the Simple pair, dining,
two-phase commit and the request store. The 11 exclude the handshakes,
consensus, two-phase commit, the request store and FIFO. The five are
NBACC, two-phase commit, the request store, Bosco and Chameneos.
The ranking estimates
additional unchanged selections that could close after each preceding
step. One unit is a reusable proof rule group with a discriminating
regression. The units below are planning estimates, without measured
implementation times. Count only complete source and core safety,
including every start and observation, step fault freedom and required
progress proof, with no handwritten model Lean or reachable-state search.

| Rank | Family | First targets | Estimated selections per unit |
| --- | --- | --- | ---: |
| 1 | Multiple initial rows | Both handshakes and consensus | 3 / 4 = 0.75 |
| 2 | Integer-indexed tables | `simple.five` and `simple_regular.eight` | 2 / 5 = 0.40 |
| 3 | Payloads and message sets | `nbacc_ray97.two` | 1 / 4 = 0.25 |

1. Generalize the [singleton base proof](https://github.com/vrai-lang/vrai/blob/f201f966675fe702b58e7dc5a56071873b14cd89/formal/experimental/f0029/InductionClaims.lean#L80-L83)
   to cover every returned row. Add checked bit subtraction with range
   preservation and a progress rule for complementary guards. Those three
   units target the six starts per handshake. The fourth covers canonical
   set emptiness, singleton construction and cardinality comparison for
   [consensus](../spock/specs/consensus.spock), with four admitted starts
   and `chosen.len() <= 1`. Only consensus has a user invariant here.
2. Prove total range-table lookup and update with generated bounds,
   checked modular neighbor indexing, bounded existential preservation
   on the last unfinished process, nonempty set draws for
   [regular reads](../spock/specs/simple_regular.spock), and progress by
   program-counter cases including the terminating stutter. Both Simple
   selections request `p_correct` and `inv`. Regular also needs `type_ok`.
3. For [NBACC](../spock/specs/nbacc_ray97.spock), add tagged message
   membership, dynamic subset draws, reasoning about old and updated
   receive maps across the failure-detector choice, and a progress
   witness using the empty subset and the branch returning `s`. Its 16
   starts, generated bounds and deadlock check matter. It does not
   request `validity`. If prioritizing user invariants alone, put the
   Simple pair first, then consensus. NBACC adds none by that metric.

**Why the other eleven get no immediate credit.** These are projections
from the models and earlier proofs. Passing a first stop alone would
leave these obligations.

- `ewd840.json` needs a moving token bound and checked predecessor.
  `bakery.two_procs` needs filtered map initialization (655,200 entries)
  and dynamic wait sets. `game_of_life.four_by_four` needs pair keys,
  65,536 initial grids and guarded neighbor sums. These need scalable
  start proofs. `dining_philosophers.anim` needs fork ownership for
  progress. `chameneos.four` also needs option matching, choice and
  conservation across a recursive sum.
- `two_phase.three_rms` needs decision history. With a Commit message,
  an aborted manager and two working managers, consistency holds until
  one worker receives Commit. This is a preservation example, with no
  reachability claim. `kvstore.three_keys` needs nested argument patterns,
  captured-key lookup and operation/argument coherence for progress.
  `bosco.four` needs quorum counts and sender history.
- `fifo.three_messages` combines queue operations with a state constraint.
  `least_circular_substring.small` and `.medium` need sequence recursion,
  a length-dependent integer map domain and a loop invariant.

### M6 multiple-start protocol (#557)

Freeze the following [corpus](../spock/specs/asynch_interface.spock)
inputs at `089fee4d3` before changing the generator. All three pass
`InductionInput` and stop at `InductionBase` with `expected one initial row`.

| Unchanged selection | Starts | Required result |
| --- | ---: | --- |
| `asynch_interface.three_data` | 6 | Safe, one generated bit-range check, no declared assertion, progress enabled |
| [Channel](../spock/specs/channel.spock) `channel.three_data` | 6 | Same obligations with the wrapped record and different send binder |
| [Consensus](../spock/specs/consensus.spock) `consensus.inductive` | 4 | Safe, declared `State::inv` at occurrence 0, no generated check, progress disabled |

Prove successful selection, checking, typing and loading, true assumptions,
nonempty fault-free initialization and representation of **every** returned
start. Check the counts and policies above. Prove all observations,
step fault freedom, required progress and preservation for arbitrary
asserted rows, then source and core safety. Include checked subtraction
under the handshake guards and canonical set cardinality for consensus.
Only the initializer's own rows may be quoted. No reachable-state
enumeration, graph certificate, model proof imports, model-specific Lean,
invariant strengthening on the positives, SMT or native decisions.

**Negative control.** On an isolated copy of `asynch_interface.three_data`
add `State::initially_zero` returning `self.rdy == 0` as its sole declared
invariant. Leave all six starts, transitions and the generated check intact.
The first row must pass. Identify the first later failing row and show
the generated check succeeds and occurrence 0 returns false without a
fault. Require a kernel refutation of initialization and a clean one-state
violation in both semantics. A failed tactic gives no refutation. Also
check that truncating the proposed positive start list loses exact coverage.

Use the same induction templates, stock kernel, three-axiom allowlist
and 16 GiB lane guard throughout. Repeat the pilot and signed protocols,
including their negative outcomes. Keep the finite driver frozen.
Report guarded time, peak memory, generated and edited proofs, unresolved
obligations and what can be reused. Apply the existing stopping rule if
attempts repeat without new evidence.

### M6 multiple-start results (#557)

**All three original selections proved safe in both semantics.** The
protocol at `557319ac4` fixed the
three inputs and the control. Their positive Surface exports matched
the earlier refusal runs byte for byte. Automatic induction now covers
five unchanged M4a selections and a strengthened copy of a sixth.
These are alternative proofs of existing verdicts. Fourteen of the 20
known-safe selections remain outside those two groups.

| Selection | Starts | Instantiated returns | Kernel result | Wall s | CPU s | Peak MiB |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| `asynch_interface.three_data` | 6 | 4 | All three obligations, progress on | 2.94 | 2.68 | 995.2 |
| `channel.three_data` | 6 | 4 | All three obligations, progress on | 3.11 | 2.80 | 1,009.6 |
| `consensus.inductive` | 4 | 3 | All three obligations, progress off | 3.04 | 2.75 | 996.1 |
| Handshake plus `initially_zero` | 6 | n/a | Initialization refuted, clean violation | 1.67 | 1.49 | 620.4 |

**What changed.** The [base generator](../formal/experimental/f0029/InductionClaims.lean)
quotes the initializer's rows. The kernel checks exact equality after
encoding, including order and multiplicity. [Initialization](../formal/experimental/f0029/InductionRules.lean)
uses list membership and a domain proof for every row. The separate
`startsOK` check retains loading, assumptions, nonemptiness, fault freedom
and every initial observation. The kernel proved dropping the last row
changes the list. In a separate scratch run, actually truncating the flat
handshake's proposed list failed the kernel equality in `base`.

Both handshakes request one generated check covering both bits and no
user invariant. [Symbolic evaluation](../formal/experimental/f0029/InductionColumns.lean)
keeps subtraction fallible. An enabled return uses membership from the
invariant and checks closure of the scalar operation on the two values
of the bit range. This proves both successful checked subtraction and
the result bound. [Progress](../formal/experimental/f0029/InductionProgress.lean)
uses complementary guards to show a successor or a fault. The universal
step proof excludes the fault. The same rules cover the wrapped record
and its differently placed sender choice. Consensus uses the cardinality
of the canonical set, the empty-set guard and singleton normalization to
preserve `State::inv`. Its four starts are the empty set and three
singletons. No positive input required a new assertion or model-specific
Lean. The proofs do not enumerate reachable states.

**Control.** [Selection](../formal/experimental/f0029/InductionSelect.lean)
is shared by the two proof paths. After the positive initial check failed,
[rejection](../formal/experimental/f0029/InductionReject.lean) independently
checked the successful prefix, first bad row and first false observation.
Row 0 passes. At row 1 the generated check passes and declared occurrence
0 (`State::initially_zero`, slot 1) returns false. This refutes
initialization for every representation. A clean one-state replay refutes
source and core safety. Universal step obligations were unnecessary and
unattempted for this control. No positive obligation remains open.

**Proof accounting.** Fourteen new explicit theorem declarations, five
in the shared column and scalar rules, five in progress, one truncation
control and three in rejection. `selected` moved unchanged. The only
existing explicit theorem body edited was `live`. The domain and invariant
tactics changed too. Each positive generates five theorem declarations.
The generator changed the `base` proof and the checked-return scripts in
`advance_total` and `advance_ok`. The observation and step equations
still require kernel equality. No production or finite-driver changes.

**Reproduction and cost.** Use `experimental-induction-modules` then
`experimental-induction-starts`, `experimental-induction-pilot` and
`experimental-induction-signed` in the [justfile](../formal/experimental/f0029/justfile)
with the pilot arguments and separate fresh output directories. The
nested run was denied the guard slot lock before Lean started. Setup,
direct `delivery-v2/lane_lean.py` calls and recipe assertions ran separately.
Stock Lean 4.37.0 used one worker, the 16 GiB guard and warnings as errors.
Five shared module builds on prebuilt dependencies took 13.69 s summed
wall, 4.03 s CPU, 939.4 MiB peak. Per-input times sum guarded phases,
including failed attempts, excluding export and orchestration.

All ten prior outcomes reproduced, including `no_open`, the unreachable
substitution, enabled overflow and clean two-process replay. Across the
14 inputs, 71 phases passed and four expected proof attempts failed.
Their failed modules were excluded from the proofs. All 154 staged Lean
files matched the 11 templates. The 95 successful axiom reports stayed
within the pilot allowlist. The largest process peaked at 1,461.8 MiB.
The four corrupted signed witnesses were also rejected at their expected
phases. No SMT, native decisions, full Pipeline build or repository-wide
axiom audit. Explicit quotation still scales with the number of initial
rows. Large symbolic start families and integer-indexed maps remain open.

### M6 integer-indexed tables protocol (#557)

Fleet reviewer scalar35 reported READY at `e0da3e2fe` for multiple
starts. Freeze the following inputs from that revision before changing
the generator. Both originals have one start, the positive-size
assumption, a generated bounds check and deadlock checking enabled.

| Surface input | Required outcome |
| --- | --- |
| [Simple](../spock/specs/simple.spock) `simple.five`, unchanged | Prove initialization, local safety and preservation including `p_correct` and `inv`. Conclude source and core safety. |
| [Simple Regular](../spock/specs/simple_regular.spock) `simple_regular.eight`, unchanged | Same result including `p_correct`, `type_ok` and `inv`, with every enabled register draw covered. |
| Wrong write, separate Simple copy | In `a` change only `x.update(p, 1)` to `x.update(p, 0)`. Initialization must pass. Refute preservation on the first write. Require true bounds and `p_correct`, false `inv` at declared occurrence 1 and a clean two-state violation in both semantics. |
| Missing key, separate Simple copy | In `a` replace only the written 1 with `self.x[N]`. Initialization and its observations must pass. Key 5 is outside the actual map. Require an enabled first-step fault with no successor, a kernel refutation of local safety and error replay refuting both global safety claims. |

Use the same templates on all inputs. Preserve the exact integer keys
of the three total tables, including wraparound lookup at process 0
and checked integer arithmetic. Cover updates, the overlapping write's
two possible values, progress on unfinished processes and the all-Done
stutter. Any extra representation facts, including valid program-counter
tags, must hold initially and be preserved. No assumed typing of arbitrary
rows, edits to the two positive inputs or special cases by model name.
A refusal, failed proof or finite verdict cannot satisfy a control.

Retain the raw Surface input boundary, stock Lean kernel, three-axiom
allowlist and 16 GiB guard. No model-specific Lean or imports of model
proofs, reachable-state enumeration, SMT or native proof decisions.
Leave production and the finite driver unchanged. Repeat the 14 prior
induction cases and the corrupted-witness checks. Record per-input
time and memory, proof counts and edits, reuse and outstanding obligations.
If repeated attempts yield no new evidence, record the limitation and
smallest reproducer and escalate.

### M6 integer-indexed table results (#557)

**Both unchanged models have inductive source and core safety proofs.**
Both controls have kernel refutations. The protocol above
was pushed at `0309d33f1` before implementation. With the previous generator
all four inputs passed selection and initial observations, then stopped
at `non-atom carrier`. The new proofs bring M6 to seven unchanged M4a
selections and one strengthened copy. Twelve of the 20 known-safe
selections remain outside these groups. The finite verdicts stand.

| Selection or mutation | Kernel outcome | Wall s | CPU s | Peak MiB |
| --- | --- | ---: | ---: | ---: |
| `simple.five` | All three obligations, 11 instantiated returns | 8.01 | 7.72 | 1,204.0 |
| `simple_regular.eight` | All three obligations, 25 instantiated returns | 134.57 | 134.14 | 1,327.3 |
| Write 0 | Initialization and local safety proved, preservation refuted | 10.53 | 10.16 | 1,325.5 |
| Read `self.x[N]` | Initialization proved, local safety refuted | 7.39 | 7.07 | 1,204.4 |

**What the kernel checks.** The [generator](../formal/experimental/f0029/InductionColumns.lean)
pairs each column with its actual integer or atom key. The first
initializer proposes the ordered keys. Exact reconstruction checks all
starts. The domain predicate restricts the program counters to their
declared nullary alternatives. Initialization establishes that predicate
and each return proves it again. A row has 15 or 24 fields across three
tables. The generated bounds, every declared invariant, positive-size
assumption and deadlock check remain active.

The [step generator](../formal/experimental/f0029/InductionSteps.lean)
instantiates the finite process binder. It evaluates fixed key terms
with the source interpreter, including checked `(p + N - 1) % N`.
The kernel checks the observation and successor equations on an
arbitrary symbolic row. Those equalities include the wrap from 0 to
4 or 7 and the exact updated maps. A missing key in a returned
expression contributes `.err` and requires proof of success under its guard.

Simple has two actions per process and a terminating stutter. Regular
has three per process and the stutter. Regular's sets are symbolic lists.
`AllResults.over` proves the return for every member, covering both
values during an overlapping write. For progress, `type_ok` gives a draw
when needed. If all ordinary actions are blocked, valid tags force all
processes to be Done. Fault freedom then turns enabledness into a
successor. For the last read to finish, the left neighbor is already
Done. The supplied `inv` forces its value to be 1 (the singleton in
Regular), so the new `y` witnesses `p_correct`. The proof covers these
two fixed sizes. It makes no every-N claim.

**Controls.** The [fixture builder](../formal/experimental/f0029/induction_control.py)
edits only the write argument. With 0, the first enabled write leaves
bounds and `p_correct` true and makes `inv` false at declared occurrence
1, observation slot 2. [Refutation](../formal/experimental/f0029/InductionRefute.lean)
checks the clean two-state violation in both semantics. With key 5
outside 0 through 4, the five write success goals fail. The separate
[fault proof](../formal/experimental/f0029/InductionFault.lean) checks
the actual first start, true observations, `([], true)` in both step
semantics and successful error replay. It refutes local safety and
both global claims. Preservation stays unattempted on that control.
Neither negative result relies on a failed proof module. When a witness
is supplied, the driver still checks its exact singleton start before
attempting the requested evidence.

**Proof accounting.** Two new explicit lemmas, `enabledCollect` and
`existsDraw`, and one existing explicit theorem body edited, `live`.
The shared domain and invariant tactics changed. The existing `fault`
and `refuted` bodies now use a definition of `atStart` independent of
witness data. Each positive generates five theorems. Normalization
changed in `reads`, and `advance_total` and `advance_ok` gained the
symbolic draw proof. The `base` and `advance_eq` proof scripts remain
unchanged. Regular needed no separate template. All four inputs used
the same Lean templates. None required model-specific Lean or imports
of model proofs. No reachable-state enumeration, native proof decisions
or SMT. Production, Rust and the finite driver stayed unchanged.

**Reproduction.** Use `experimental-induction-modules` and
`experimental-induction-tables` with the pilot arguments and a fresh
output directory. Repeat `experimental-induction-pilot`,
`experimental-induction-signed` and `experimental-induction-starts`
in the [justfile](../formal/experimental/f0029/justfile). The nested
guard slot lock was unavailable in the sandbox. Recipe setup, direct
`delivery-v2/lane_lean.py` invocations and recipe assertions ran
separately. Stock Lean 4.37.0 used one worker per process, warnings as
errors and the 16 GiB guard. Four changed shared modules on prebuilt
dependencies took 2.23 s wall, 2.08 s CPU and 949.2 MiB peak.
The table sums guarded phases per input, including failed attempts
and excluding export and orchestration. Peak
is the largest per-process RSS. Some regression and table runs overlapped.

All 14 prior outcomes reproduced in 75 phases (76.40 s wall, 72.58 s
CPU, 1,462.4 MiB peak). All four corrupted witnesses failed at their
expected obligations. Across the 18 protocol inputs, 90 phases passed
and six expected attempts failed. All 198 staged files matched the 11
Lean templates. All 122 successful axiom reports stayed within
`propext`, `Classical.choice` and `Quot.sound`. The raw inputs matched
their pre-extension exports byte for byte.

**Remaining cost and scope.** Regular preservation alone took 126.88 s
wall. A separate profile of one process's three symbolic returns spent
15.9 of 16.9 seconds in simplification. There are no open positive
obligations on either input. The generator still needs a fixed nonempty
integer key list shared across starts and keys evaluable after binder
substitution. State-dependent indices, growing maps and general payload
variants remain open. No full Pipeline build or repository-wide axiom
audit ran.

### M6 cost of table preservation (#557)

Fleet reviewer scalar35 reported READY at `d558d5aa5` and identified
repeated whole-row simplification. **First try giving each input field
a local name in the preservation proof.** A scratch comparison below
isolates the cost of accessing those fields. The reviewed generator
is unchanged.

**Compare the same phases.** Preservation took 3.56 s for Simple and
126.88 s for Regular. The respective end-to-end Lean totals were 8.01
and 134.57 s. [Return generation](../formal/experimental/f0029/InductionSteps.lean#L60-L69)
rebuilds the entire postcondition after each update. The number of
returns rises from 11 to 25, including one stutter in each. The
[columns](../formal/experimental/f0029/InductionColumns.lean#L140-L144)
form a right-nested product of 15 or 24 fields. Reading the last
field takes 14 or 23 successive `.2` projections. The printed projection
paths alone grow quadratically in row width per full row.

At each return [`prove_invariant`](../formal/experimental/f0029/InductionAdvance.lean#L23-L37)
simplifies the entire precondition and goal together, including the
unchanged indices. Regular adds per-register membership bounds over
symbolic sets, nonemptiness both directly and inside `inv`, and a
third action. Its read introduces one arbitrary member. There is no
branch per possible value. On process 0 the main `simp_all` took
5.238 s and 4.552 s on the two writes and 4.858 s on the read.
The draw alone cannot explain this cost.

**Isolated measurements.** For the same arbitrary input row and
hypotheses, check the generated `AllResults` proof for process 0,
excluding the stutter. Time just the first `simp_all` in each invariant
goal and sum across actions. The middle two rows change only the
Surface constant N in scratch copies. Times are single observations.

| Input | Actions | Nested projections | Named fields |
| --- | ---: | ---: | ---: |
| Simple, N = 5 | 2 | 0.494 s | 0.127 s |
| Simple, N = 8 | 2 | 3.936 s | 0.304 s |
| Regular, N = 5 | 3 | 1.705 s | 0.331 s |
| Regular, N = 8 | 3 | 14.648 s | 0.840 s |

In a separate first-write diagnostic at N = 8, Regular's elaborator
reported 7,179,272 `Prod.snd` reductions with projections and 144,187
with named fields. The busiest local simplification rule still matched
successfully 29 times in both runs. The kernel reported 828 and 875
such reductions respectively. The cost is concentrated in elaboration.
Including field decomposition and the rest of the process-0 proof,
Regular used 16.90 versus 2.26 CPU seconds. All twelve scratch proofs
(timing pairs and first-write diagnostic pairs) passed the existing
axiom audit under the pinned lane guard. These measurements exclude
the other processes and establish no new model verdict or whole-model
speedup.

**Cheapest change to test.** After `change inv` at each return, use
the row arity to destructure the input product once with `rcases`
before calling the existing tactic. A product has one constructor,
so this introduces no value alternatives. Doing it here keeps `x`
available to the generated post-row expressions. Keep the interpreter
equations, bounds, observations and error checks intact. Measure full
preservation CPU, wall time and peak RSS for both originals. Require
the same 18 outcomes, four corrupted-witness rejections and axiom checks.

If simplification across unchanged columns still dominates, investigate
scalar35's shared preservation lemma. For a fixed domain and pointwise
predicate, take the old universal proof, equality of the relevant
entries outside the written indices and a proof at each written index.
Reuse the old proof everywhere else. This can cover bounds,
nonemptiness and the local counter/register implication. The global
all-Done implication and existential witness still need a separate
argument, especially on the last read.

### M6 named fields in preservation (#557)

**Regular preservation fell from 126.88 s to 13.94 s wall**
(126.77 to 13.91 s CPU).
Simple fell from 3.56 to 1.77 s wall. The
[return proof](../formal/experimental/f0029/InductionSteps.lean#L57-L77)
now derives fresh local names from the input width and destructures
a product after stating the post-row invariant. A singleton needs no
split. This changes the generated preservation proof at each return,
including nested draw proofs. No new theorem, existing explicit
theorem body edit, model-specific Lean or change to the obligations.
The unchanged-index lemma remains a possible later optimization.

The baseline is the guarded run at `d558d5aa5`. The comparison reran
the table, pilot, signed and multiple-start recipes described above,
then the same four corrupted witnesses. All source exports, selections,
witnesses, phase exit codes and verdicts matched. Each row sums guarded
wall seconds and reports the largest process RSS in MiB. The final
four rows cover only witness checks on already built bases. These
are single measurements. Small timing differences include scheduling
and guard overhead.

| Input | Outcome in both runs | Before s | After s | Before MiB | After MiB |
| --- | --- | ---: | ---: | ---: | ---: |
| Snapshot store | Safe | 19.51 | 12.69 | 1364.6 | 1380.6 |
| Snapshot + `no_open` | Preservation refuted | 13.82 | 13.30 | 1462.4 | 1459.1 |
| Transaction commit | Safe | 3.72 | 3.61 | 1074.8 | 1075.8 |
| Lost update, strengthened | Safe | 4.06 | 4.11 | 1056.0 | 1054.1 |
| Lost update, original | Substitution refutes preservation | 4.25 | 4.15 | 1048.3 | 1053.5 |
| Enabled overflow | Step fault replay | 4.76 | 4.51 | 1051.0 | 1049.7 |
| Maximum, disabled write | Safe | 4.16 | 4.26 | 1056.7 | 1053.9 |
| Register −1 | Safe | 4.08 | 4.02 | 1055.1 | 1055.3 |
| Minimum register | Safe | 4.20 | 4.45 | 1055.5 | 1058.0 |
| Two processes | Violation replay | 3.67 | 3.98 | 1088.5 | 1092.6 |
| Asynch interface | Safe | 2.87 | 3.05 | 991.8 | 995.3 |
| Channel | Safe | 2.84 | 3.19 | 1010.8 | 1013.0 |
| Consensus | Safe | 2.84 | 3.32 | 994.0 | 1012.9 |
| Handshake + `initially_zero` | Initialization refuted | 1.62 | 1.66 | 615.1 | 618.2 |
| Simple | Safe | 8.01 | 6.03 | 1204.0 | 1203.2 |
| Simple Regular | Safe | 134.57 | 21.20 | 1327.3 | 1494.0 |
| Wrong write | Preservation refuted | 10.53 | 8.64 | 1325.5 | 1326.4 |
| Missing key | Step fault replay | 7.39 | 7.58 | 1204.4 | 1205.3 |
| Corrupt start | Rejected at sample | 0.76 | 0.90 | 1036.7 | 1038.9 |
| Corrupt post-state | Rejected at substitution | 1.55 | 1.76 | 1035.1 | 1037.6 |
| Corrupt trace | Rejected at replay | 1.85 | 1.98 | 1084.0 | 1086.4 |
| False fault | Rejected at fault check | 1.93 | 1.98 | 1035.0 | 1037.2 |

The 18 protocol inputs fell from 236.89 to 113.75 s summed wall and
231.67 to 108.37 s CPU. Regular's peak rose by 166.7 MiB. All runs
stayed inside the 16 GiB limit. All 96 phases matched, including six
expected failed proof attempts. All 122 successful axiom reports passed
the allowlist. Setup, direct guarded invocations and recipe assertions
ran separately as above, with prebuilt dependencies. No full Pipeline
build or repository-wide axiom audit.

### M6 payloads and message sets protocol (#557)

Freeze [`nbacc_ray97.two`](../spock/specs/nbacc_ray97.spock) at
`eb152480a` and the three independent edits below before changing the
generator. Keep N = 2, the natural-number assumption, all 16 initial
rows, the generated observation at slot 0 and deadlock checking.
The original does not request `validity`.

| Input | Required stock-kernel result |
| --- | --- |
| Original | Prove initialization, preservation and local safety including progress, then source and core safety. |
| Receipt assertion | Add only `State::received` and request it. Its body is `all p: Proc { all m in self.rcvd[p] { m in self.sent } }`. Prove the same result including this declaration at slot 1. |
| Invalid sender | From the original, replace only `YesFrom(p)` in the send with `YesFrom(3)`. Initialization must pass. Refute preservation with a clean, enabled first send that falsifies the generated bound. Check a two-state replay at slot 0 and refute safety in both semantics. Do not invent a declared occurrence. |
| Unsent receipt | From the receipt assertion copy, change only the receive union to `(self.rcvd[p] \| more) \| {YesFrom(p), NoFrom(p)}`. Initialization must pass. The first step receives both but sends at most one. Require true generated bounds, false `received` at occurrence 0 and a clean two-state violation refuting preservation and both safety claims. |

Both payload alternatives carry the actual sender in 1 through 2.
Preserve the distinction between the previous receive set for abort
and the updated set for commit. Cover every subset of sent minus
received and both choices of the new detector bit. Prove progress
with an available choice, including when there is nothing to deliver.
A proof failure or refusal cannot satisfy a negative control.

Use the same templates from raw Surface on all four inputs. No
model-specific Lean, model proof imports, reachable-state enumeration,
SMT or native proof decisions. Keep the 16 GiB lane guard, standard
three-axiom allowlist, independent source semantics and frozen finite
driver. Recheck all 18 prior outcomes and four corrupted witnesses.
Report return and proof counts, edits, guarded costs and any open
obligations. If repeated attempts bring no new evidence, record the
first blocked obligation and reproducer and escalate.

### M6 payloads and message sets result (#557)

**Both positive inputs prove source and core safety. Both mutations
refute preservation and both safety claims.** All four keep the 16
initial rows, generated check, assumption and deadlock requirement
frozen at `eb21c81fe`. Fleet reviewer scalar35 reported READY at that
head for the preceding named-fields optimization. The original adds
one unchanged corpus selection and no user assertion. Only the receipt
variant and its negative control request `State::received`. None
requests `validity`.

| Input | Stock-kernel evidence | Phases | Wall s | CPU s | Peak MiB |
| --- | --- | ---: | ---: | ---: | ---: |
| Original | Safe, including generated slot 0 and progress | 5 | 15.72 | 15.36 | 1,381.2 |
| Receipt assertion | Safe, also declared occurrence 0 at slot 1 | 5 | 16.21 | 16.00 | 1,390.4 |
| Invalid sender | Generated slot 0 false, no declaration | 6 | 19.53 | 19.26 | 1,591.0 |
| Unsent receipt | Generated slot 0 true, declared occurrence 0 false | 6 | 21.89 | 21.18 | 1,640.3 |

**Inductive step.** The previous generator stopped in the
base phase with `non-atom carrier`. [Columns](../formal/experimental/f0029/InductionColumns.lean)
now represent sets of tagged messages as lists of arbitrary values.
The observation proof checks the actual payload in each alternative
against 1 through 2. A malformed tag produces an evaluation error.
The [draw rule](../formal/experimental/f0029/InductionRules.lean)
uses `mem_powersetVals` to prove all outcomes from one arbitrary
subset of sent minus previously received. It removes sorting and
canonicalization from the membership hypothesis. Neither the set
size nor the sender is assumed valid by the representation.

The [step generator](../formal/experimental/f0029/InductionSteps.lean)
specializes the process and the new detector bit. For each process
a kernel equality checks the continuation for every delivered list.
The enclosing equation checks the actual choices against the
independent interpreter. Abort reads the previous receive set.
Commit reads the union with the delivery. Each input has **24 return
sites** per step proof, from two processes, two detector choices and
six alternatives. The [preservation tactic](../formal/experimental/f0029/InductionAdvance.lean)
inherits payload bounds from old sets and the subset hypothesis,
checks newly sent values, and uses growth of the sent set for the
receipt assertion. [Progress](../formal/experimental/f0029/InductionSafety.lean)
chooses the empty subset and the unguarded return of the updated row.
The separate totality proof covers all choices. On the two positives
the safety phase took 9.85 and 9.74 s wall, preservation 1.19 and
1.42 s.

**Controls.** Both negatives pass initialization and local safety.
Each uses just the first start and its first successor. In the
[generated-bound proof](../formal/experimental/f0029/InductionBound.lean),
process 1 sends `YesFrom(3)`. The proof checks zero declarations, a
single false generated observation, replay at slot 0, no error replay
and a clean source trace. For the unsent receipt, process 1 receives
both votes from 1 and sends only the yes vote. The existing
[declared refutation](../formal/experimental/f0029/InductionRefute.lean)
checks the earlier true bound and a clean two-state violation of
`State::received`. The selection log routes the attempt. Each
successful refutation imports the checked safety phase independently
of the failed preservation attempt.

**Proof accounting.** Five new explicit theorems, `overSubsets`,
`emptyDraw` and the three in `InductionBound`. One existing explicit
proof body changed, `live`. Each input generates seven theorem
attempts. The two new `subset_*_spec` equations check the draw
continuations. The generated `advance_total` and `advance_ok` scripts
now introduce arbitrary subsets. The `reads`, `base` and `advance_eq`
scripts stay the same with new propositions. All seven check on
each positive. On each control only `advance_ok` fails among these
seven. Applying the two refutation templates to their corresponding
positive inputs yielded no refutation in separate scratch checks. No open
obligation on the four requested outcomes. All four used the same templates, with
zero model-specific Lean. No model proof imports, reachable-state
search, SMT or native proof decisions. No production, Rust or finite driver
changes.

**Reproduction.** Use `experimental-induction-modules` then
`experimental-induction-messages` with the existing pilot arguments
and a fresh output directory in the [justfile](../formal/experimental/f0029/justfile).
The [fixture builder](../formal/experimental/f0029/induction_control.py)
makes exactly the three frozen edits. Repeat the `pilot`, `signed`,
`starts` and `tables` induction recipes and corrupted witnesses as
above. Recipe setup, direct `delivery-v2/lane_lean.py` calls and recipe
assertions ran separately under the same sandbox constraint. Stock
Lean 4.37.0 used one worker, warnings as errors and a 16 GiB guard
per invocation. Five shared modules on prebuilt dependencies took
7.89 s wall, 3.34 s CPU and 953.0 MiB peak. The table sums guarded
phases including failed attempts, excluding export, orchestration
and scratch diagnostics. Peak is maximum process RSS. Regression
runs overlapped these measurements.

The 18 previous outcomes reproduced across 96 phases (124.32 s
wall, 118.19 s CPU, 1,495.5 MiB peak). All exports, selections,
witnesses and phase exit codes matched the named-fields run. Four
corrupted witnesses failed separately at their expected obligations.
Across all 22 protocol inputs, 110 phases passed and eight expected
proof attempts failed. All 264 staged files matched the 12 templates.
The 150 successful axiom reports stayed within `propext`,
`Classical.choice` and `Quot.sound`. No full Pipeline build or
repository-wide axiom audit ran.

**Scope.** This covers one symbolic powerset draw under fixed choices
at N = 2. Nested powerset draws are refused. General dependent
payloads, arbitrary protocol properties and every-N claims remain open.

### M7 feasibility protocol for every-N safety (#517)

**Target.** Lift the [M6 transaction commit proof](../spock/specs/tcommit.spock)
from three resource managers to every positive number of managers.
`State::consistent` compares two arbitrary managers. A write changes one
entry, so this tests quantified guards, aliasing and preservation of all
other entries without introducing machine integer arithmetic.

**Family.** Freeze the raw Surface export of `tcommit.three_rms` at
`fc23d7ca2`. The `experimental-induction-pilot` export for `commit`
has SHA-256 `0c580519076e52040ae47f8c109791b315b02d35edba62b3442e9111bb46aca9`.
Define `G N` by replacing only the selected model's `RM`
atom list with `r1, …, rN` in order. Retain original identifiers where
present and give added labels the atom entry's span. Prove that the
labels are nonempty, distinct, fresh for the fixed declarations and
number exactly N, and that `G 3` is the original graph. The selector
stays `three_rms`. N is a mathematical natural indexing raw graphs,
with no upper cutoff. The claim starts at the AST boundary. It makes
no claim about parsing or physically allocating arbitrarily large files.

**Acceptance.** Require one stock-kernel theorem with the following
shape, where [`Result`](../formal/experimental/f0029/Induction.lean)
includes selection, successful evidence production, core typing, both
loads ready and safety in both semantics.

```text
∀ N : Nat, 0 < N →
  ∃ c : Checked (G N) "three_rms",
    c.source.size = N ∧ exactRequests c ∧ Induction.Result c
```

Here `exactRequests` must pin the original init and next declarations,
the sole request `State::consistent` at declared occurrence and core
slot 0, no generated check or assumptions, and `deadlock = false`.
Prove existence of the checked instance for each N. Assuming that
production of evidence succeeds would leave a vacuous case. Require
a nonempty, fault-free initialization, no step or observation faults,
and no reachable pair of Aborted and Committed managers, including
stutters. Terminal states are allowed. This pilot claims safety only.
Rankings, fairness and fair liveness remain open under
[#517](https://github.com/vrai-lang/vrai/issues/517).

**Generator work, in dependency order.**

1. Keep the primary atom domain symbolic during elaboration and
   lowering. Prove [selection](../formal/experimental/f0029/ModelInputs.lean),
   resolution, request identity and [evidence production](../formal/experimental/f0029/ModelCheck.lean)
   for the family. Prove membership in `domain (List.range N)` exactly
   for atoms with index below N. Show that specialization gives the actual
   source and core at size N, without a separate proof run per size.
2. Replace the three scalar columns with one symbolic table indexed by
   `Fin N`. Relate it to the interpreter's actual map with exactly one
   entry per `Val.atom i` for `i < N`, and no other keys. Prove the
   all-Working initializer yields exactly one such start. Prove lookup,
   same-key update and unchanged reads at every other key through
   [map sorting and replacement](../formal/TypedTLA/TypedTLA/Eval.lean).
3. Translate the actual surface predicates into quantified obligations.
   Prove equivalence to [source evaluation](../formal/experimental/f0029/ModelSource.lean)
   on represented rows, including Boolean totality and short-circuiting.
   For `consistent`, retain both ordered indices, including equal ones.
   For `can_commit` and `not_committed`, quantify over the same domain.
4. Generate three return proofs for an arbitrary acting manager p
   in place of the nine fixed returns. Split the two observed indices
   on equality with p. Prepare introduces neither final tag. Commit's
   guard excludes any Aborted manager. Abort's guard excludes any
   Committed manager. Prove fault freedom across the entire choice and
   preservation for every enabled return. Reuse `Induction.conclude`
   and `Checked.safe_iff` for reachability and transfer to the core.

**Negative control.** Remove only `&& self.not_committed()` from the
abort guard. Require successful checking and initialization, then a
kernel refutation of preservation at N = 2. Prepare r1, prepare r2,
commit r1, abort r2. The last step takes a consistent row to
`(Committed, Aborted)`. Require a clean five-state replay with true
earlier observations, false slot 0 at the end, no error replay and
both safety claims refuted for that instance. A failed tactic or
frontend refusal earns no credit. Check the original at N = 1 for
aliasing and N = 3 for agreement with M6. Count these as regressions
separately from the universal theorem.

**Budget and stopping rule.** Use the opt-in lane, pinned Lean core,
16 GiB guard and existing three-axiom allowlist. Require zero
model-specific Lean, no reachable-state enumeration, SMT or native
proof decisions. Record generated, discharged and open obligations,
proof edits, wall time, CPU and peak RSS by phase. If repeated attempts
produce no new evidence, stop at the first unresolved obligation.
Record the revision, minimal Surface input, reproduction recipe, exact
goal or diagnostic and resource use. Escalate before more work on that
blocker. Retain any proved intermediate results without awarding an
every-N verdict.

### M7 safety pilot result and handoff (#517)

**One quantified proof passed.** Under the protocol committed at
`c43fa9377`, the stock kernel checked
[`everySize`](../formal/experimental/f0029/ParametricStep.lean) for
[transaction commit](../spock/specs/tcommit.spock). For every positive
natural N, the selected raw graph with N managers produces a checked
instance of exactly that size, with the original requests, typed core,
ready loads and both safety claims. Every reachable state has a total
manager table in which **no manager is Aborted while any manager is
Committed**. The theorem `holds` exposes the table and the generated
two-index predicate directly. Equal indices and stuttering are included.
There is one fault-free start, no action or observation faults and no
assumptions. Terminal states are allowed by the input. The only parameter
premise is positivity. There is no cutoff or checker-success hypothesis.

**What the generator proves.**

* [Input](../formal/experimental/f0029/ParametricInput.lean) edits the
  selected raw atom list. It proves cardinality, freshness relative to
  the fixed declarations, distinct nonempty names, selection and equality
  of the resolved plan for all sizes. It transports the original evidence
  after checking plan, references and assumptions, then uses
  `produce_complete` to establish the actual producer result. `Exact`
  retains init, next, the plan and ordered request list. The only
  declared request is `State::consistent` at slot 0, with no generated
  check. `singleton` instantiates N = 1. `original` proves raw graph
  identity at N = 3 and `anchor` recovers the result for the original
  checker output. These two regressions do not establish the universal
  claim on their own.
* [Maps](../formal/experimental/f0029/ParametricMap.lean) connect
  `Fin N → Val` to the interpreter's lists via unique keys and exact
  membership. The initial tabulation, sorted writes, read of the written
  key and all untouched keys are proved once. [Boolean reflection](../formal/experimental/f0029/ParametricLogic.lean)
  proves totality and truth conditions through nested universal
  quantification and short-circuit operations, including the actual
  sorted atom domain.
* The [generator](../formal/experimental/f0029/ParametricGenerator.lean)
  reads the resolved user predicate and action tree. The [base
  phase](../formal/experimental/f0029/ParametricBase.lean) checks its
  proposed observation, initialization and successor equations against
  independent source execution with N still symbolic. The step phase
  splits both observed indices on equality with the acting manager.
  Prepare writes neither forbidden tag. Commit and abort instantiate
  their quantified guard at the other index. All enabled returns preserve
  the assertion. Disabled alternatives and the complete actor choice
  are fault-free. `Induction.conclude` and `Checked.safe_iff` give the
  source and core results.

**Discriminating control.** The [fixture](../formal/experimental/f0029/induction_control.py)
removes only ` && self.not_committed()`. Selection, evidence and
initialization still pass. The abort obligation `keepRR` fails when the
first observed manager is the actor and a different one is already
Committed. Without the universal guard, membership of the actor in
`{Working, Prepared}` cannot exclude that second manager.

The [witness](../formal/experimental/f0029/ParametricWitness.lean)
supplies N = 2 and four proposed writes as data. On the mutant,
[`failed` and `replay`](../formal/experimental/f0029/ParametricRefute.lean)
prove the failure of preservation and both safety claims. Prepare r1,
prepare r2, commit r1, abort r2. The final step changes
`(Committed, Prepared)` to `(Committed, Aborted)`. All four earlier
observations are true. The five-state source and core replay fails
slot 0 at the end, with no error replay. The refutation imports the
successful base via the witness, independently of the failed step file.
On the original, [`blocked`](../formal/experimental/f0029/ParametricBlocked.lean)
checks the same clean prefix, absence of that last edge, no step fault
and false results for both replay checks. The unsuccessful proof attempt
alone earns no verdict.

**Accounting.** The original discharges all seven generated theorems,
`reads`, `base`, `next_eq`, `keepL`, `keepRL`, `keepRR` and `step`.
Three symbolic return proofs replace nine fixed returns. The mutant
checks the three base declarations. Its first two return scripts
elaborate, the third has one unsolved case and the dependent step
cannot certify. Discard that entire failed module, including the
error-recovery terms rejected by the axiom audit. The separate
refutation closes the requested negative outcome. No pilot obligation
remains open. Nine new files contain 42 explicit theorems in addition
to the generated declarations. Zero existing proof bodies changed.
One of one corpus models and its mutant used zero model-specific Lean.
No model proof imports, reachable-state enumeration, SMT, native proof
decisions, Rust changes or changes to the frozen finite driver.

**Reproduction.** Use the [experimental recipes](../formal/experimental/f0029/justfile)
`experimental-induction-modules` and `experimental-parametric-pilot`
with the lane runner, shared module directory, Surface exporter and a
fresh output directory. The original export matched the protocol digest.
The mutated export SHA-256 was
`b5e4aa984de083a6c572dcb2b88f7e2a47e6c9162ab33621ce97e952bef219fa`.
Both sides used the same witness with SHA-256
`232143ad541d39aa885a4e204fad733329f26514febcbe46f3046e75fd4c4dc2`.

The rendered recipe passed shell syntax checks. As in M6, the sandbox
slot-lock restriction required separate recipe setup, direct guarded
calls and receipt checks. All 17 staged sources matched the templates.
The run reused the M6 shared objects at `fc23d7ca2`. Stock Lean 4.37.0
ran through `delivery-v2/lane_lean.py` with one worker, warnings as errors
and the unchanged 16 GiB guard. Wall and CPU totals sum the 15 guarded
phases, including the expected failure. Peak is the maximum per-process
RSS. Export, orchestration, prebuilt dependencies and development
attempts are excluded.

| Input | Phase | Wall s | CPU s | Peak MiB |
|---|---|---:|---:|---:|
| Shared | `ParametricMap` | 0.52 | 0.44 | 922.9 |
| Shared | `ParametricLogic` | 0.52 | 0.42 | 916.3 |
| Shared | `ParametricGenerator` | 0.51 | 0.47 | 927.2 |
| Original | `InductionSelect` | 0.52 | 0.45 | 621.8 |
| Original | `ParametricInput` | 1.25 | 1.23 | 1068.9 |
| Original | `ParametricBase` | 1.03 | 0.93 | 1048.2 |
| Original | `ParametricStep` | 0.50 | 0.49 | 940.8 |
| Original | `ParametricWitness` | 0.52 | 0.42 | 919.9 |
| Original | `ParametricBlocked` | 0.71 | 0.69 | 1134.5 |
| Mutant | `InductionSelect` | 0.53 | 0.48 | 616.6 |
| Mutant | `ParametricInput` | 1.25 | 1.17 | 1064.1 |
| Mutant | `ParametricBase` | 0.95 | 0.90 | 1047.6 |
| Mutant | `ParametricStep` (expected failure) | 0.51 | 0.47 | 931.8 |
| Mutant | `ParametricWitness` | 0.42 | 0.41 | 919.8 |
| Mutant | `ParametricRefute` | 1.47 | 1.41 | 1501.3 |
| **All** | **14 passed, 1 expected failure** | **11.22** | **10.37** | **1,501.3** |

The original through `ParametricStep` took 3.31 s wall and 3.09 s CPU,
peaking at 1,068.9 MiB after the three shared phases. During development
the guard stopped three attempts to elaborate the checked instance
monolithically. Factoring evidence transport into `reindex` and isolating
the selection and resolution equalities brought the input proof within
budget. No guard change was needed.

All nine successful printed axiom reports stayed within `propext`,
`Classical.choice` and `Quot.sound`. The kernel checks statements about
the quoted graph. Export, decoding and input identity remain external
boundaries. No full Pipeline build, repository-wide axiom audit or
fixed-size cohort rerun was performed for this pilot.

**Scope for G0.** The current templates handle one uniform atom-keyed
table, one binary universal exclusion predicate, and an actor choice
with guarded single-key writes. The preservation tactic expects a local
condition and, when needed, a universal second conjunct. Other shapes
need new automation. Only this one family has been tested. Production
equivalence, other distributed protocols, the unified user interface,
fairness, rankings and liveness remain open. This result covers the
safety pilot only.

### Historical findings and review

The [investigation through 6edf251b7](https://github.com/vrai-lang/vrai/tree/6edf251b7)
and its original recommendations follow. The decision above supersedes
the recommendation to resume recovery. It does not change the results.
Independent challenges were READY for the bounded experiments at
`2dda29f09`, `732819eb7` and the final assessment at `6edf251b7`.
The final review confirmed the checker copy, discriminating controls,
all 1,116 comparison headers and byte equality. The 64 focused seeds
gave 58 distinct texts. One test helper changed alongside seven new
proofs and no proof edits. The reviewer did not reproduce timings or
rerun Lean audits. The unresolved source-match and scope premises and
the uncertainty about migration cost remain. M1 and M2 address them.
The comparison below records the earlier choices, not concurrent work.

## Where the work goes

[The expression checker](../formal/Surface/Surface/Check/Expr.lean)
can check an inference seed before its siblings, skip accumulators,
strip a block and stamp several joins. It returns a result and updates
state. The translator later needs the exact children, owner, substitution,
binding and conversions for **this** occurrence. A final span lookup says
little about which operation ran. A proof finds the writer, rules out
intervening writes and proves that the eventual read sees the right
value. Absence needs a proof too. A first type write, absence of a
conversion and agreement of a present conversion with a layout are
three different propositions.

The [cache inventory](https://github.com/vrai-lang/vrai/blob/af584076f/docs/research/whole-cache-coherence.md)
covers twelve occurrence/conflict tables, two bound tables, twelve
declaration indexes and caches, and five ordered multimaps. In the
expression history, checkpoints 65–223 closed seven net obligations
(22.6 each) and 223–589 closed five (73.2 each). Work overlaps and
holes reopened. This measures the cost of that development, not the
fraction an elaborator would save.

## Three contracts, three implementations

* **Acceptance** describes the successful run. Today's
  [`accept_iff`](../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean)
  includes translation and handle discipline. `accept_typed` says the
  returned model is typed. Both survive an always-refusing translator.
* **Completeness** starts from the independently bounded source domain.
  Produce a typed result for *every* member and retain every request.
  A failure outside the domain needs its own source witness.
* **Preservation** compares observations of source and output. A typed
  translation changing `<` to `≤` can pass both earlier tests. Require
  both directions, including errors, order and refusal of unsupported
  verdicts. A failed check is no evidence of source unsafety.

| Route | What success buys | Missing proof for completeness | Missing proof for preservation |
|---|---|---|---|
| Recover from today's run | Existing acceptance and typing. #440 aims to derive successful body translation from recording, selection and source limits. | Finish the family inductions, derive recording and selection from plain checking, compose frames and prove retention. | Relate source evaluation to each translated construct under the recovered environments. |
| Elaborate in Lean while checking | Return syntax-indexed typed decisions. Compile by recursion over evidence. With total compilation, typed code follows for each produced derivation. | Prove the elaborator succeeds from plain source facts, including visits, limits and requests. Prove agreement with the actual entry points below. | Show each decision implements the independent source rule, then compose child results through binders, calls, effects and errors. A typed decision can still choose the wrong field. |
| Verify a translation validator | An untrusted producer supplies code and optional correspondence hints. Check source identities, child coverage, types, layouts, bindings and simulation locally. Prove once that a passing pair has the checked properties. | Show the **actual producer** returns a pair on every in-scope input and the validator accepts it. Mere existence of a good candidate, or a validator rejecting everything, fails. | The validation theorem must relate both semantics, including faults and order. Checking only shape or replaying the same checker proves less. |

The validator can be attractive across a representation boundary such
as Rust IR. At the frontend it can move the same case analysis into a
second traversal and still need a producer proof. Keep
[F0020](F0020-lowering-validation.md#proved-check) downstream in all
three routes. Its `checkLowering_sound` transfers `IRSafe → SafeC` for
a checked pair. It neither supplies the pair nor replays a violation.

## Proposed boundary

Use two clients of a checked child, a let initializer whose result extends
the scope and a conditional arm whose private bindings must disappear
before its sibling. Both need the same relation between lexical values
and target slots. Only the let exports a binding. A call evaluates actuals
in caller scope and installs them in its declaration scope.

1. Check the graph in the opt-in Lean path. For each committed occurrence
   retain its unit, declaration, specialization, source position, scope,
   intrinsic type, expectation, actual conversion or explicit absence,
   resolution and ordered children. Represent seed order separately from
   source order. Distinguish speculative probes, skipped prefixes and
   peeled wrappers from executed children. Share declarations by resolved
   instance and use references for recursive calls.
2. Index evidence by the **original** syntax and context. Store decisions
   used at runtime in data. Put validity and frame equations in erased
   propositions. Resolve a name to its nearest binding and a projection to
   its declared slot. No user-supplied proof of lookup, missing writes,
   translated child or successful scan belongs in source validity.
3. Compile directly from these decisions. One child theorem should quantify
   over related environments, result layout and remaining budget. Prove
   scope extension once and instantiate it at binders. Check all branches
   statically, evaluate only the selected one. Prove cost bounds from
   source structure, independently of code generation.
4. To claim compatibility, prove projection to the old plain run and,
   within limits, the exact recording and translation equations. If the
   translator still reads span tables, agreement and survival proofs
   remain. A replacement entry point needs an explicit equivalence proof
   or a separately reviewed contract change. Do not silently rename its
   success to `trFull`, `accept` or `checkedSound`.

## Obligations that cannot move into hypotheses

Keep [F0028's statements and controls](F0028-translation-completeness-plan.md)
as the acceptance tests for **each** architecture. The fragment below is
a feasibility test. It discharges no whole-model milestone.

* For every `Check.checkModel g m false = .ok p`, prove `classify`.
  `InScope` uses only source identity, roles, handles, stage grammar and
  source bounds. It is equivalent to absence of a refusal. Otherwise give
  the unique first reason in catalog then source order, preceding successes,
  original index, unit, key and span, and executable diagnostic agreement.
  Prove disjointness and exhaustiveness. A recording error by itself, a
  missing certificate, translation failure and a failed validator are
  inadmissible reasons. Witness `SiteConflict` independently, including
  aliases that plain checking permits.
* For each member prove `complete` with recording success, `Front.run`,
  `trFull`, `accept`, `Model.Typed`, `RetainsAll`, empty `ignored` and
  empty `propErrs`. Preserve earlier outputs at every widening. Keep
  `checkDepth`, layout 1,000, generated paths 400, Nat comparisons 64,
  product 4,096 and weighted body path 1,000. Preserve wrapper and suffix
  charges, sibling maximum, retry and active signature rules, picks plus
  empty tail, folded exclusive counts, fallback and open enumeration.
  A compiler using no fuel still owes compatibility at the old boundary.

| F0028 stage | What must be constructed or related |
|---|---|
| 1, #440 into #248 | From plain checking derive named or inline record frames, interleaved atom bindings, declared identities, ordered actions, Boolean predicates and deadlock. Derive selected roots, layout, generated checks, closed init, unary next and every indexed predicate. Keep duplicates. Test lock, clock, both lost updates, a fresh layout, wrong order, shared span, wrong predicate, omission, always-refuse and one extra fuel charge. |
| 2–3 | Follow constants, helpers and both range endpoints in their defining unit with fresh locals. Include unused declarations and exclusivity. Derive closed assumption coverage and keep absent, single and list forms, order, duplicates and faults. |
| 4a–4b, #249 | Source semantics reads no evidence or target. Apply overrides, load all constants in dependency order to first error, then assumptions to first non-true, then init. Relate ordered candidates, guards, first match, constraints, invariants, deadlock and checked arithmetic both ways. Keep unary entry, call-site arguments, separate unsupported initializer reasons, #524 overflow controls and runtime adequacy. Exhaustion is inconclusive, including the 100,001 versus 100,000 unfolding test. |
| 5 | On the initial Boolean fragment construct structural IR coverage, load agreement and validator success on corresponding loaded pairs. Compose F0020 with `SafeC → SourceSafe`. Separately replay each finite failure from init or loading. Reject a changed edge even at equal state counts. |
| 6–7 | Extend values to compound constants and binders. Compose terminal and step constraints, step properties, temporal closures and fair actions in mixed frames. Admit reordered inline keys while reconstructing original indices. Check captures, duplicate goals, empty expansions and failed clauses. |
| 8–9 | Ledger every pinned identity and unsupported occurrence, including 41 historical failed requests across 33 models, inductive and symmetry gaps. Extend decoding, preservation and replay to enabled and counting steps, fair runs and each outcome. Reject weak/strong swaps. Exercise no fair extension, real violations and mixed unsupported goals. Withhold dependent verdicts without view, closure and trigger evidence. |

Count each of the 264 pinned identities once and report the unfiltered
current corpus separately. The two historical witnesses and projected
8/26/42 cohorts are different measures. None licenses narrowing #440.
Retain statement and axiom audits, both sides of limits, mutations and
the experimental flag until a breaking model and clean full-corpus CI
evidence exist. Parsing, export and binary execution remain trusted.

## What can survive

* [Whole bodies](https://github.com/vrai-lang/vrai/blob/af584076f/docs/research/whole-bodies.md#f0029-pause-and-440-resume-point)
  has `selectedCases` for checked, selected roots with action signatures.
  It gives layout and scan success or a named scan error. `Reached`
  identifies actual visits and committed entries. Keep selection, limits,
  source controls and layout construction. `BodyLayout.families` still
  needs computed endpoints, expressions and the statement remainder.
  Direct evidence could replace the inverse first-write search.
* [Expressions](https://github.com/vrai-lang/vrai/blob/e2c395894/docs/research/induct-expr.md#f0029-pause-and-restart-point)
  has ten open cases at checkpoint 602. Preserve the row budget, layout
  and child composition work in `IfRows.translate`. Its current type
  requires scan and context facts. A direct consumer must supply them
  or port the proof. Retire vacancy reconstruction only for eliminated reads.
* [Statements](https://github.com/vrai-lang/vrai/blob/e8ece2df3/docs/research/induct-stmt.md#resume-after-the-f0029-investigation)
  has conditional value and action inductions. Keep ordered binding,
  continuation and scope invariants, including action probes. A typed
  operand alone does not discharge draws, map keys, invocation and forks.
* Keep #248's frame assembly and #249's independent source observations,
  load, action, validator and replay results at their actual premises.
  The validator route still needs a correspondence for every input. The
  recovery route can resume at the three recorded checkpoints unchanged.

## Precedents checked against their statements

[Carneiro, Lean4Lean §4](https://arxiv.org/pdf/2403.14064#page=9)
relates concrete and shadow state with `M.WF`. A successful computation
extends a well-formed shadow and meets its postcondition. The
`inferLambda` loop needs its own invariant. This suggests a projection
proof for existing caches. The paper describes partial verification and
the rule is conditional on success.

[Allais et al., §§5–6 and 9.2–9.3](https://gallais.github.io/pdf/generic-syntax.pdf#page=41)
index syntax by context and sort, then relate traversals under related
environments. Their Agda simulation and fusion arguments suggest how to
share binder reasoning. Vrai must still prove that raw names resolve
and source evaluation agrees with the selected slots.

[Rideau and Leroy, §§3–4](https://xavierleroy.org/publi/validation-regalloc.pdf#page=6)
check the supplied instruction correspondence and infer value equations
backwards. Theorem 1 is a forward simulation given a successful check.
Borrow the checked mapping for inlining and projections. Ordered errors
and reverse correspondence need explicit additional arguments.

| Source inspected | What transfers and where it stops |
|---|---|
| [Lace §4, Theorem 4.1](https://verse-lab.org/papers/lace.pdf#page=15) and [extraction rules](https://github.com/verse-lab/veil/blob/b14c7a61/Veil/Frontend/DSL/Action/Extract.lean#L493-L507) | Compose executable choices with proofs. Given extraction, normal state and exception membership each have an iff. Neither ordering nor existence of extraction for every raw input follows. |
| [Loom](https://github.com/verse-lab/loom/blob/1251ec43/Loom/MonadAlgebras/NonDetT%27/ExtractList.lean#L272-L284) | `ConstrainedExtractResult.bind` pairs code with `ExtractConstraint.bind` for every continuation input. `extract_list_eq_wp` uses exhaustive `Candidates.find_iff` and lawful combination. This is the closest pattern for evidence composition. Its nondeterministic monads and predicate transformers differ from our checker. |
| [Veil](https://github.com/verse-lab/veil/blob/b14c7a61/Veil/Frontend/DSL/Action/Semantics/Theorems.lean#L399-L417) | `VeilM.extract_list_eq_wp` specializes Loom and `important1` connects successful membership to a transition. Reuse [InteropVeil.enabled_iff](../formal/Interop/Veil/InteropVeil.lean#L365-L381) for already embedded actions. No source resolution theorem follows. |
| [Velvet](https://github.com/verse-lab/velvet/blob/7bf27574/Velvet/Core/NonDet/Soundness.lean#L167-L178) | `ExtractNonDet.extract_refines` transfers a demonic triple to deterministic execution. One run cannot enumerate all successors. [InteropVelvet.wp_iff_eval](../formal/Interop/Velvet/InteropVelvet.lean#L263-L273) applies with a listing, its exception or loop premise and no exhaustion. |
| [Lentil](https://github.com/verse-lab/Lentil/blob/08229d58/Lentil/Basic.lean#L218-L223) | Temporal predicates over streams. [InteropLentil.wf_iff and sf_iff](../formal/Interop/Lentil/InteropLentil.lean#L91-L133) already bridge subscripted fairness. Raw actions can count stutters. Use the bridge after relating traces. |
| [Lasso](https://github.com/verse-lab/Lasso/blob/221eed6f/Lasso/ModelCheck.lean#L216-L242) | `modelCheckFair_empty_unsat` needs finite reachability and lawful hashing. `modelCheckFair_nonEmpty_sat` has a state-only condition on hoisted tests and returns a violating run. Both start at a labelled system. First relate edges, labels, faults and fairness. |

These are source inspections, without importing upstream dependencies.
No inspected theorem directly elaborates a Surface graph or proves its
translation complete. Keep the pilot on pinned Lean core, without
Mathlib, SMT or a change to Rust.

## Decision rule

Freeze a working end-to-end proof before adding a new construct. Require
source-only admission, actual executable translation, observation equality,
a wrong program or wrong evidence rejected, an audited axiom footprint and
an independent adversarial challenge. Stop after roughly 40 checkpoints
if the base fails. Count new semantic obligations, changed existing proofs
and signatures, duplicated reasoning and residual premises. Include
producer and compatibility costs. The shared conditional pilot already
has a zero-edit case. Merely matching that count or moving proofs into
callbacks cannot justify migration.

Proceed beyond the experiment only if the held-out case costs less at
comparable scope, old consumers survive, and the route back to today's
coverage and unchanged Rust performance is credible. Otherwise resume
the parked proofs. A validator wins only with a costed completeness
route. A smaller theorem, fewer lines or a successful corpus run alone
cannot settle this decision.

## Experiment 1. An executable source-to-core proof

[Source](../formal/experimental/f0029/Source.lean) defines the fragment
directly, before checking. It has named locals and shadowing, strict lets,
checked signed integer literals, Booleans, a two-Int Window record,
named projections, a fixed unary `positive(x)` helper and equal-type
conditional joins. `Valid` checks both arms. `observe` evaluates just the
chosen one, without a typing derivation. It distinguishes a value from a
fault, without identifying fault causes. This is a small raw grammar,
not a parser, the full Surface AST or a proof about `Check.checkModel`.

[Elaboration](../formal/experimental/f0029/Elaboration.lean) returns
a kind and a derivation indexed by context and the exact input. A field
choice is executable data. The lookup equality for a lexical name is a
proof. Both slots have the same type, so swapping them would survive
target typing. [Emission](../formal/experimental/f0029/Base.lean) uses
the resolved choice, constructs actual TypedTLA pairs and projections
and inlines the call under a fresh lexical scope for its parameter.

* `endToEnd` takes only `Valid Γ e t`. It constructs a successful
  `translate` result with `TypedTLA.HasType` and equality of
  `TypedTLA.evalM` in checked64 mode to the encoded source outcome
  for every value environment. The numeric claim is **checked 64-bit
  literal agreement only**. The grammar has no arithmetic operators.
  The helper compares its input with zero. There are no recursive calls.
* `accepted` proves source validity, typing and the same equality for
  **every** returned term. Neither theorem assumes a translated child.
  `lift_put` serves both type and value environments.
* [Controls](../formal/experimental/f0029/Controls.lean) distinguish
  rejection from a fault. They exercise both slots, shadowing, a leaking
  arm, ill-typed dead code, bad names and arguments, overflow in used,
  unused and skipped positions and the signed minimum. `mutation` proves
  that a typed implementation using `≤` violates agreement at zero.

**Reuse check.** At the three parked revisions above,
`Pipeline.Surface.Tr.Preservation.BodyBuilder` has the same
[`Builder.complete` and `preserves`](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/BodyBuilder.lean#L252-L277)
(blob `d96c2a54f`). They need a recorded `Body` or successful build
plus `Layout`. The expression and statement branches share
[`BodyExpr.IfRows.translate`](https://github.com/vrai-lang/vrai/blob/e2c395894/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprIfRows.lean#L85)
over a scanned chain and row callbacks. Neither yields the missing
source-only elaboration theorem. All three have `BodyExpr.localRead`
in `BodyExpr`, over recorded paths. Here lexical lookup is direct.
Reuse TypedTLA's syntax, typing and evaluation unchanged.

**Reproduction.** The isolated [experimental-elaboration recipe](../formal/experimental/f0029/justfile)
takes the absolute lane runner and an empty scratch directory. The base
was checked module by module in that order with the pinned 4.37.0 runner,
six TypedTLA dependencies and four experiment modules. The 11 executable
examples and guard mutation passed. The three transitive axiom reports
listed only `propext`, `Classical.choice` and `Quot.sound`. These are
local theorem checks. No corpus, production frontend or Rust claim follows.

## Experiment 2. A flattened assignment with a recorded conversion

Base frozen at [2dda29f0](https://github.com/vrai-lang/vrai/tree/2dda29f0/formal/experimental/f0029).
Add [a declaration](../formal/experimental/f0029/Assignment.lean)
`let n : Nat = if p then a else if q then b else c` followed by a
body, also permitting an Int destination. Arbitrarily many rows are
allowed. The source computes the whole RHS, checks the chosen value
once and installs it in the body as an Int. The name is unavailable
to the initializer unless an outer binding supplies it.

[`checkRows`](../formal/experimental/f0029/Rows.lean) consumes the raw
else spine directly. It checks each guard and arm in the same incoming
scope and produces a source-indexed list ending at the fallback. It
records `keep` or `narrow` on each result edge. There is no mark on
a skipped accumulator and no final lookup. Emission builds nested
TypedTLA conditionals, moving the conversion **inside** each arm.
Narrowing binds the result once and tests nonnegativity, using an
empty choice to fault as in [`Tr.toNat`](../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L436-L445).
Only the selected conversion runs. This is a different placement
from one outer check and needs a semantic proof.

### Extension cost

Five new named proofs excluding controls. Zero existing Lean declarations,
signatures or tests edited, zero assumed child results and zero table
transport lemmas. The recipe adds the four modules. Count the new
recursive checker and row induction as work even though the base survives.

| New proof | Obligation discharged |
|---|---|
| `rowsComplete` | Produce every row and the terminal from `Valid Γ e .int`, using the frozen producer for each operand. |
| `Mark.correct` | Identity or typed, checked narrowing preserves values and faults, including negative inputs and temporary shadowing. |
| `Rows.correct` | Reconstruct validity and target typing and prove first-true selection, guard failure and distribution of conversion through all suffixes. |
| [`Assignment.accepted`](../formal/experimental/f0029/Extension.lean) | Every returned term preserves the initializer and continuation under the extended environment, including a failed unused binding. |
| `Assignment.endToEnd` | Produce that term from source typing alone, including the body. |

[The twelve controls](../formal/experimental/f0029/ExtensionControls.lean)
inspect the two-row marked form, evaluate all three exits, distinguish
Int from Nat at −1, accept zero, and check guard overflow, unused faults,
invalid dead arms, sibling leakage and guard type. `droppedConversion`
proves that substituting the well-typed Int output for the Nat request
violates agreement. All passed on the pinned runner. The two headline
theorems and mutation have only the same three standard axioms.

### Comparison with the paused lanes

For this construct the [statement proof](https://github.com/vrai-lang/vrai/blob/e8ece2df3/docs/research/induct-stmt.md#L2641-L2677)
needs `Conditional.fromBody` for schedule recovery, `Schedule.layouts`
for the join, `Conditional.closeWrites` and `Retained.read` for the
nested type slots and `callableArms` or `assignmentArms` for the row
callbacks. [Assignment recording](https://github.com/vrai-lang/vrai/blob/e8ece2df3/docs/research/induct-stmt.md#L1662-L1690)
also needs `stamped` and `stampRead`. The [expression proof](https://github.com/vrai-lang/vrai/blob/e2c395894/docs/research/induct-expr.md#L693-L706)
can supply vacancy directly at statement boundaries, with transport
under enclosing expressions still open. The shared row theorem already
avoids duplicate suffix traversal. These dependencies are not a count
of new proofs for one patch.

The closest measured increment is [scoped guards and final alternatives](https://github.com/vrai-lang/vrai/blob/e8ece2df3/docs/research/induct-stmt.md#L1803-L1835).
Extending that statement proof cost two new proofs and eight edits,
including carrying the operand unit and exit interval. The corresponding
Bool and Int local reads in `request` need **zero** additional proofs
or edits here. Every child is already checked in its own lexical scope.
Earlier local reads in then-blocks cost three semantic obligations,
six new proofs and fifteen edits over `1923b6103..1de3fabd3`, including
transport through a tuple and projection. Do not sum the overlapping
ranges or charge their full cost to conversion.

This demonstrates less recovery work for the shared subcase. It does
not measure a whole-frontend speedup. The new form is a declaration
over base expressions. It does not permit nested annotated declarations,
later inference seeds, generic instances, peeled blocks, or replicate
the #440 scanner and fuel. Its structural termination and checked Int
arms do not discharge those obligations. Existing zero-edit cases remain
a competitive baseline. The independent challenge should try swapping
same-typed fields, losing a mark, using the wrong scope or admitting
a bad dead branch, and check that no theorem requires checker success
as a source premise.

### Challenge follow-up. Misplaced conversion at a shared key

[Recording](../formal/experimental/f0029/Recording.lean) connects the
preservation experiment to a specific obstacle in recovery. Consider
`let n : Nat = if positive(x) then x else 7` with an incoming Int.
At −1 the test must run without narrowing and the fallback must return 7.
When the Int read is instead selected for the Nat binding it must fault.
Both are executable checks on translated code. The distinction matters
even with identical intrinsic types and identical target layouts.

* `sharedKey` proves equations for production
  [`expectedV`](../formal/Surface/Surface/Check/Expr.lean#L213-L240)
  on an arbitrary ordinary recording state, name and span. For a
  nonliteral Int the Int expectation leaves the state alone. The Nat
  expectation returns Nat and the final ordinary conversion lookup is
  Nat. No assumption about prior occupancy is needed.
* `misplaced` proves that narrowing the guard input as well as the arm
  has the correct target type and contradicts source observation. The
  experiment's marks distinguish the visits structurally. Recovery at
  [expression checkpoint 589](https://github.com/vrai-lang/vrai/blob/e2c395894/docs/research/induct-expr.md#L781-L789)
  needs both surrounding intervals and still needs preservation inside
  the block. Direct evidence avoids this lookup. Compatibility with
  [`wantAtRec`](../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L92-L93)
  still needs a proof, including instance precedence.
* Five executable controls run the **actual** `Surface.Check.expr`.
  With the helper expanded as `0 < x`, both plain and recording runs
  accept separate keys and an artificially shared key. Only the shared
  key puts Nat at the guard read's span. In a flattened Nat/Int/Nat
  chain, inference gives Int at the root and nested stamp. A Nat hint
  gives Nat at both and a conversion on the Int arm only. These are
  observations on supplied ASTs. Parser reachability, scanner acceptance
  and a production mistranslation do not follow. Apply F0028's independent
  conflict and first-reason tests before counting any such input.
* One control checks rejection of syntactic `-1` under a Nat hint.
  [Rust](../spock/crates/spock_types/src/lower.rs#L3112) also checks
  negative literals. Pilot `num` carries a signed value and has no
  unary-negation syntax or expected-type inference. Its negative
  examples exercise dynamic conversion. Production can also retype
  nonnegative literals in place. The incoming-local controls above avoid
  relying on either literal rule.

This follow-up adds two audited proofs and two pilot examples alongside
the five Surface controls. No existing Lean proof changed. The production
equations and executable checks are separate from the assignment theorem.
In particular, the mixed join has been exercised in the production checker
but has no heterogeneous preservation proof here. There is no theorem
connecting arbitrary Surface expressions or final tables to the pilot.

## HANDOFF before deliverable 4

Historical checkpoint at `6ead7f4d6`. The subsequent sections record
the extension review, production experiment and decision.

**Next task at that checkpoint.** Assess migration to the *present* #440 proof frontier.
Keep the experiment isolated. No architecture switch has been authorized.
Continue on `codex/f0029` from the current remote head. Original base
`fe7348d005f4c8db5fe1cef3a6aa2bace1b0bb71`. The handoff commit is
documentation only. Refresh branch status and diffs, read
[#543](https://github.com/vrai-lang/vrai/issues/543) and check for new
challenge results before editing. Push only this branch. Do not open
issues or PRs, push main, change `Reached` or the frozen #440 interface,
or resume any paused lane. Report HANDOFF 4 with the pushed SHA,
checks and gaps. End each turn with a STATUS line.

### Evidence already delivered

| Revision | Result and review boundary |
|---|---|
| [44a35d8ba](https://github.com/vrai-lang/vrai/commit/44a35d8ba) | Design, literature and source inspection, F0028 obligations and decision rule above. |
| [2dda29f09](https://github.com/vrai-lang/vrai/commit/2dda29f09) | Frozen base. Independent challenge READY for feasibility at this SHA only. No arithmetic operators, declaration search, specialization or production depth argument. Base working within the 40-checkpoint stop rule. |
| [70d3ab968](https://github.com/vrai-lang/vrai/commit/70d3ab968) | Held-out flattened conditional assignment. Five proofs, no base proof edits. The input fixes the destination. Its arms all have intrinsic type Int. |
| [732819eb7](https://github.com/vrai-lang/vrai/commit/732819eb7) | Challenge follow-up with real recording equations, a typed misplaced-conversion counterexample, open inputs and mixed join checks. Include this revision in the separate extension challenge. No extension verdict recorded here. |

All pilot code is in [formal/experimental/f0029](../formal/experimental/f0029).
Read `Source` and `Assignment` for the independent semantics,
`Elaboration` and `Rows` for the producers, `Base` and `Extension` for
emission and the proofs. `Controls`, `ExtensionControls` and `Recording`
hold the challenges. The key contracts use the following indices.

```lean
elaborate (Γ : Scope Kind) (e : Term) : Option (Σ t, Evidence Γ e t)
checkRows (Γ : Scope Kind) (d : Destination) (e : Term) : Option (Rows Γ d e)
endToEnd (h : Valid Γ e t) :
  ∃ code, translate Γ e = some (t, code) ∧
    HasType (liftScope layout Γ) code (layout t) ∧ Agrees e code
Assignment.endToEnd (h : Assignment.Valid Γ s t) :
  ∃ code, s.translate Γ = some (t, code) ∧
    HasType (liftScope layout Γ) code (layout t) ∧ s.Agrees code
```

Each `accepted` goes back from an arbitrary returned pair to validity,
typing and agreement. Both `Agrees` predicates quantify over every value
environment, with faults collapsed. The first client extends a let scope.
The second keeps every guard, arm and fallback in the input scope and
exports only the selected checked binding. A shared key cannot identify
the right visit, as `Recording.sharedKey` and `misplaced` illustrate.
Neither assuming a vacant table nor deriving success from an already
translated child solves completeness. No production theorem has changed.

**Checks to date.** Use the `experimental-elaboration` recipe with the
absolute delivery-v2 lane runner and a fresh empty absolute output
directory. The recipe records the exact invocations, pinned Lean 4.37.0,
one job and a 16 GiB limit. Its commands ran directly through the runner,
module by module. The recipe itself was dry-run and shell syntax checked.
Six TypedTLA modules, five Surface dependencies and nine pilot modules
checked. Existing unused-binding warnings in Surface's generated mutual
block remain. The last module also passed with warnings as errors.
There are 25 examples and five Surface guards. Eight axiom reports
cover both pairs of headline theorems, three semantic mutations and
`sharedKey`. Only `propext`, `Classical.choice` and `Quot.sound` appeared.
No full Pipeline build, corpus run, generated-module audit, CI verdict
or model-level proof. Use Lean core only, no Mathlib or SMT. Lean runs
only through `delivery-v2/lane_lean.py`, single-crate Cargo only through
`delivery-v2/cargo_guard.py`. Keep repeatable commands in recipes.

### Resume the comparison

Read [F0028](F0028-translation-completeness-plan.md) and
[F0020](F0020-lowering-validation.md) alongside the three pinned resume
notes linked under **What can survive**. The checkout owner's local
fleet notes are in `.codex-fleet/research` at the primary repository
root (`abstraction-audit.md`, `scoped-sound-440.md`,
`lean-skills-eval.md`) and `.codex-fleet/briefs/proof-architecture.md`.
Treat historical estimates as calibration. Keep distinct units for
focused hours, proof checkpoints and model counts.

1. Inventory what survives unchanged, what needs a new caller or proof
   and what can retire **only after the final read disappears**. Check
   whole bodies at proof head `6c17a694b` (last READY `adc383abd`, 32
   later proof commits unreviewed). `declarationFirstWrite` localizes a
   visit. Computed endpoints, `Expressions` and `Remainder` still block
   `BodyLayout.families`. Expression head `b99137748` at checkpoint 602
   has ten open cases. `VisitPath.joinReads` still needs nested vacancy.
   Statement head `3444d35ea` has seven inputs to `statementCases`,
   including `OtherRhs` and both branch providers. Include the records
   and quantified children. Do not charge work already outstanding
   against either architecture twice.
2. Measure actual executable costs separately for Rust and Lean.
   No timing or retained-memory results exist at this checkpoint.
   Preparation verified the guarded single-crate `spock_types`
   `surface_ast_dump` example build and decoded the dump as JSON for
   `hour_clock`, `lost_update` and `btree`. Rust reported successful
   lowering for their six models. Surface `Check/Model` and `Json`
   compiled through the lane runner. Regenerate fixtures in scratch.
   No branch code depends on those files. Compare opt-in capture to
   the same workload without it, check equal outputs and exclude
   parsing when timing checking. Separate a compact Rust trace from
   a full tree and existing Lean recording from constructing actual
   pilot evidence. Report sample counts, spread, payload or peak
   memory, interpretation mode and unmeasured costs. Preserve the
   ordinary Rust path.
3. Estimate work to reproduce the **same conditional results and
   outstanding premises**, then separately identify work to finish
   `checkedSound`, #248 and #249. Include the producer, call and
   specialization environments, heterogeneous joins, alias policy,
   fuel, compatibility with current recording and the legacy
   translator, regression tests and independent review. Give ranges
   and assumptions. The audit's 250–450+ checkpoint analogy concerns
   a universal simulation and migration. It is not a measurement of
   this prototype.
4. Apply the decision rule above. A zero-edit extension in a smaller
   grammar cannot justify a rewrite. State which unresolved result
   would change the recommendation. Keep every F0028 guarantee,
   opt-in certification and source independence explicit.

## Deliverable 3b. Evidence in the production checking pass

**The copied checker can produce and use evidence for the hard cases
without changing the observed checker answers.** This is a bounded
result. The independent challenge at `732819eb7` accepted step 3 on
that basis and found insufficient evidence for migration. It predates
3b. [Recording](../formal/experimental/f0029/Recording.lean) now also
checks the root type and absence at the fallback.

[The patch](../formal/experimental/f0029/producer.patch) applies to a
scratch copy of [Surface.Check](../formal/Surface/Surface/Check).
Both builds use the same Syntax, Effects, Pure, Model and Json sources.
The copy adds a plan to `V` and per-visit data to `St`. It still
calls production `exprInnerAt`, `expectedV`, `lookup`, `blockAt`,
`sameTypeAt` and `ifExprAt`. There is no call to the step 2 elaborator.
The existing recording tables remain to permit comparison. Only the
copy incurs these allocations, including when `record = false`.

* `exprAt` returns the plan after the actual expected-type check.
  A rejected negative literal emits nothing. At successful visits,
  `capture` classifies the conversion from the intrinsic value,
  literal fact and expectation. The test for retyping is duplicated
  here and must stay aligned with `expectedV`. Store unit, instance
  key when present, span, intrinsic and returned types, hint, absent,
  retyped or narrowed edge, optional prechecked seed index and plan.
  An absent edge says nothing about a previous visitor at this key.
* Local evidence is created at a successful lexical lookup.
  Simple let initializers wrap the tail in reverse binding order.
  Production computes the joined Surface type. Both Int and Nat
  inhabit the Int core layout. The arm array keeps a prechecked
  operand at its source index. Guards are retained in order. Folding
  the completed rows from the right emits a nested conditional.
  The last alternative is a possible seed. Skipped nested stamps
  remain in the production type table, outside the visit array.
* [Plan](../formal/experimental/f0029/Slice.lean) is indexed by core
  shape. Missing children propagate absence of a plan. Unsupported
  inputs may still check successfully. A plan exists for some proper
  subexpressions even when the root has none. Emission reads no final
  span table. The extra sequence cases are empty and singleton
  `Seq<Int>`, needed to make later inference observable.

### The precise proof boundary

Seven new named theorems, zero edits to existing proof declarations.
[Plan.typed and Plan.preserves](../formal/experimental/f0029/SliceProof.lean)
prove core typing given lexical scope agreement and outcome equality
for every environment. `narrowResult` instantiates step 3's
`Mark.correct` with a variable returning the child outcome, including
failure. Leaves reuse step 2's `Evidence.preserves`. Binder transport
reuses `lift_put`. The independent `Input.eval` uses source values and
explicit Nat boundaries. It reads neither tables nor emitted code.

[Boundary](../formal/experimental/f0029/Boundary.lean) supplies four
proofs. `noConversion` proves both conversion maps unchanged for Nat
meeting Int, with an explicit absent visit. It preserves any existing
vacancy, including inside instances. `specialized` proves the actual
first-write update for Int meeting Nat in an instance. `negative`
proves refusal at −1 for every incoming state. These concern the
post-intrinsic boundary, not a descent through arbitrary parent runs.
`compiled` proves evaluation agreement with an independently supplied
source expression when the emitted plan matches it, and typing under
the scope condition. The executable checker and emitter need no such
input. Only the comparison client checks it. The proof does **not**
derive this source match, scope or production of a plan from arbitrary
raw Surface syntax. Direct definitional reduction of the whole run
did not establish even the literal example. Full-run fixtures below
are executable checks. No new trusted axiom was introduced.

[19 controls](../formal/experimental/f0029/Challenge.lean) exercise
a Nat/Int/Nat chain both inferred and hinted, exact absence including
the fallback and nested stamp, a shadowing Bool guard over an Int,
negative literal rejection including dead code, zero retyping and two
instance keys at one span. Empty sequences force a later then-arm
or the final alternative to be checked first. Controls check exact
visit order, one visit to the seed, source-order results, and refusal
of swapped seed placement and dropped or spurious narrowing.
The instance test sets up two contexts directly. It does not construct
generic specializations from declarations.

### Differential and cost

The [experimental-study recipe](../formal/experimental/f0029/justfile)
takes the absolute delivery-v2 directory and a fresh absolute scratch
path under `/private/tmp`. It builds both module trees, uses the guarded
`spock_types` example to export parser trees and recompiles the same
[Study](../formal/experimental/f0029/Study.lean) against each tree.
The corpus is the [pipeline file set](../.github/workflows/pipeline.yml#L165-L181)
at the branch base. The generator is [ci/fuzz/gen.py](../ci/fuzz/gen.py),
seeds 1 through 200, followed by 64 focused programs with seeds 0–63.
Every fourth focused program puts a forbidden negative literal in a Nat
arm. No graph was dropped.

| Inputs | Model selections | Accepted / rejected per mode | Differences, plain + recording | Accepted models with visits | Visits | Conditional roots / late seeds / dynamic narrowings / retypes |
|---|---:|---:|---:|---:|---:|---:|
| Corpus, 166 files | 294 | 274 / 20 | 0 / 588 | 252 | 6,496 | 2 / 0 / 0 / 4 |
| General fuzz | 200 | 113 / 87 | 0 / 400 | 113 | 12,170 | 0 / 0 / 0 / 0 |
| Focused fuzz | 64 | 48 / 16 | 0 / 128 | 48 | 1,056 | 144 / 48 / 48 / 48 |

Byte-identical snapshots across **1,116 comparisons** cover the verdict,
complete error on failure, and state type, ordered typed stream, ordinary
and instance type, conversion, resolution and pattern maps and both
conflict sets on success. This compares old and new Lean. It does not
assert Rust parity, equality of all caches, or whole-model preservation.
[Coverage](../formal/experimental/f0029/Coverage.lean) emits each retained
plan and counts its outer constructor. All three samples had zero
instance-keyed visits. The separate instance control matters. The zero
branch count in general fuzz is why focused generation is necessary.

Five paired runs per mode, alternating order, separate guarded Lean
4.37.0 processes on arm64. Time covers all 294 checks once after decoding.
Keep all results alive through timing. RSS is the runner's peak for the
entire process, including imports and graph decoding. Each cell reports
median and range. Changes are medians of paired changes.

| Mode | Original ms | With evidence ms | Paired time change | Original peak MiB | With evidence peak MiB | Paired peak change MiB |
|---|---:|---:|---:|---:|---:|---:|
| Plain | 568 (563–570) | 613 (607–640) | +7.6% (7.0–12.6) | 334.8 (333.9–335.9) | 339.2 (338.8–339.6) | +4.5 (3.7–4.9) |
| Recording | 960 (951–964) | 1,009 (1,007–1,012) | +5.1% (4.9–6.0) | 353.3 (352.8–353.8) | 357.2 (356.8–358.4) | +4.2 (3.0–5.1) |

These are interpreter timings with the old tables plus a sparse plan.
They exclude translation, source comparison and proof checking. They
cannot predict a native, complete replacement. The copied Base adds
19 lines, Expr adds 68 and removes 11. The plan and emitter take 49
lines, source and proofs 134, boundary 86, controls 113, differential
and coverage 87, excluding recipes. Six transitive reports for the
seven proofs (including `narrowResult` through `Plan.preserves`) list
only the three standard axioms above. The guarded commands ran
individually. The recipe passed dry-run and shell syntax checks.
Reapplying the patch recreated all three measured checker sources
byte for byte. No full Pipeline build or hosted differential was run.

## Deliverable 4. Migration assessment

**Historical recommendation for #543, superseded by the decision above. Resume the existing #440, expression and
statement lanes at their recorded heads.** Leave the checker and public
contracts in place. If another pilot is funded, choose route A for one
pair of real consumers before committing to replacement. Do not count
a new admitted model or close a paused obligation on the strength of
3b. The challenge found a real limitation of step 3. Step 3b now runs
the difficult paths, but proving that the right evidence always exists
and corresponds to the independent source is still open.

### Two ways to make evidence authoritative

**A. Keep a separate source relation.** Define a derivation over the
actual Surface input, entry scope, expectations, limits and ordered
observations. Give the evaluator a separate raw-source definition.
For every well-formed entry state and mode prove both directions of

```text
the production run accepts with observations O
    iff there exists a source derivation with observations O
```

Here O includes the intrinsic and returned types, unit and resolved
binder or instance, visit and source orders, every conversion **including
absence** and the relevant exit state. Require the same observations
from every derivation, or prove uniqueness. Matching a final map loses
the shared-key example. Plain mode needs a shadow history or an
instrumentation erasure proof because it never stored those decisions.
The proof must also distinguish the first static error from an F0028
refusal and preserve diagnostics. Proving existence in Prop alone cannot
supply executable data. Produce the derivation in the opt-in path and
prove that its executable projection realizes the relation.

Start with the two clients in 3b, the mixed row with and without a
hint and the row with a later sequence seed. Induct over actual
`exprAt`, `blockAt`, `ifExprAt` and `expectedV` calls and their store
effects. Then connect pending bodies and the complete model run.
On each enlargement compare old checker, derivation producer and Rust
on the corpus and seeded fuzz, with forced positive and negative
examples for underrepresented rules. Compare *ordered* observations
where both sides expose them, shrink mismatches and keep regressions.
3b compared two Lean builds on the existing outputs. It has no full
derivation oracle and is not this three-way check.

**B. Replace the production Lean checker.** Define checking as erasure
of one evidence-producing elaborator. Its successful runs give evidence
by construction. There is no second Lean relation whose acceptance
needs a case-by-case iff proof **if the new definition is authoritative**.
That premise matters. Changing the meaning of `Check.checkModel` under
an unchanged theorem name would silently move #440 and F0028. Preserve
the old observable contract by construction, prove a compatibility
result for legacy clients, or obtain explicit review of a new boundary.
Differentials catch drift but cannot justify changing a quantified
claim. This investigation authorizes no such change.

Both routes still owe independent source semantics, total production
and translation on the F0028 domain, original diagnostics and limits,
retention, preservation and replay. A newly defined checker could
reject every difficult input and still return perfect evidence for
each success. Requiring the old plain domain, positive witnesses and
breaking controls prevents that escape. Record and plain mode must
agree where promised, including the conflict exceptions. The old
`trFull` result remains an obligation while that is the stated endpoint.

| Decision | A, separate relation | B, one production elaborator |
|---|---|---|
| Engineering cost | Keep two rule descriptions synchronized. Prove both directions and agreement of observations. A second traversal is possible in certification. | Implement all checker clients and modes together. Rework consumers of the old recursion equations, structure literals, state updates and proofs. No extra relation traversal is inherent. |
| Main failure risk | The relation becomes a restricted success predicate, silently omits effects, or assumes a child derivation that the checker cannot produce. | A changed admission, error order or limit changes the language and can make old proofs appear stronger. A default data field does not preserve equations about state. |
| #440 during rollout | Old run, statements and checked lemmas stay usable on their original revisions. Add an adapter or consume evidence directly in a parallel proof. | Keep source requirements and mathematical invariants. Port proofs involving checker reduction, table updates, or exact contexts, and re-audit callers. Projected old state alone does not reconstruct old execution equations. |
| Lean execution | Leave the plain path unchanged. Budget for two runs or justify instrumentation erasure. Two runs holding both results can retain both trees. | One pass is plausible. A checker allocating as in 3b also charges plain callers. Separate an erased or disabled path and test its agreement before rollout. |
| Rust execution | Keep Rust lowering unchanged and export syntax only for opt-in certification. A trace from Rust would be untrusted hints. | Same Rust boundary. Replacing Lean does not verify Rust. Retain Rust differentials for both acceptance and typed outputs. No reason to add evidence to normal Rust execution. |

### Rule differences and omissions

This inventory compares the step 2/3 grammar against the production
Lean checker at `fe7348d00`. There is no input-preserving embedding of
the full language in `Term`. The first table accounts for every pilot
constructor and the cross-cutting rules it bypasses. The last column
distinguishes running the old rule in 3b from certifying that rule.
There were **zero observed checker-output differences** in 3b. Absence
of evidence is a separate outcome.

| Surface rule | Step 2/3 divergence | Production-copy boundary |
|---|---|---|
| [Literals and unary negation](../formal/Surface/Surface/Check/Expr.lean#L854-L858) | `num` is a signed mathematical Int. No width or contextual `bvWant`, no separate unary node, no distinction between `lit` and `negLit`. Pilot checks the signed 64-bit bound on observation. An ordinary Int checker success alone is no such bound. `flag` agrees on the unconstrained Bool type. | Production checks expected widths and [unary operands](../formal/Surface/Surface/Check/Expr.lean#L965-L979). Plans cover Int and Bool plus direct negation of a nonnegative magnitude below 2⁶³. In particular the unary spelling of the signed minimum is outside that negation plan. No bit-vector or general arithmetic plan. |
| [Expected values](../formal/Surface/Surface/Check/Expr.lean#L214-L239) | Kind equality replaces bidirectional checking, compatibility, hints, range erasure and nested coercions. A signed negative value under Nat faults dynamically in the pilot. Production rejects negative literals statically, including unselected arms. Production retypes nonnegative literals in place and dynamically checks other Int values. Step 3 marks **every** Nat edge for narrowing. | Actual rejection runs first. Distinct absent, retype and narrow decisions. A nonliteral negative input faults only on selection. No general compound conversion proof, literal boundary equivalence or proof for all wrappers. |
| [Names](../formal/Surface/Surface/Check/Expr.lean#L1119-L1152) | Arbitrary string lookup only. Nearest local shadowing agrees. Missing local means failure, without path qualification, imports, lazy constant lookup, context-sensitive atoms, constructors, callable diagnostics or resolution facts. | Evidence only on a successful single local lookup at supported scalar types. The plan retains a name and layout, without a proof of correspondence to the original binding site. |
| [Blocks and let patterns](../formal/Surface/Surface/Check/Expr.lean#L2187-L2263) | One name per `bind`, no statement list or empty wrapper. Step 3's annotated binding is a separate outer form. Reads widen to Int even after Nat assignment. Production binds the returned type, including Nat, and opacity. A nonempty block loses literal facts. Production pushes the expected type to the tail. No wildcard, tuple, struct pattern, action or try binding in the pilot. | Simple lexical bindings only. The checker keeps exact types and scope. The plan uses Int layout for both types. Unsupported destructuring drops the block plan. No general statement, pattern or scope correspondence theorem. |
| [Construction](../formal/Surface/Surface/Check/Expr.lean#L1276-L1344) and [projection](../formal/Surface/Surface/Check/Expr.lean#L942-L954) | Fixed positional Window with two Int fields. No nominal owner, Self, generics, variants, inferred or explicit type arguments, field-name order, shorthand, duplicate or missing keys, base update, opaque field or derived projection. Fixed labels map to pair slots. | Original rules execute. There is no production record plan. The Window proof cannot validate a production field selection. |
| [Calls](../formal/Surface/Surface/Check/Expr.lean#L1387-L1517) | A hardwired one-argument `positive` is always declared and inlined. No declaration lookup, argument list checks, parameter hints, role restrictions, builtins, constructor priority, opaque result, references, receiver, dispatch, recursion or substitution. A real graph must define that helper. | Original rules execute. No call plan. Testing two instance contexts exercises keyed writes only. |
| [Flattening and joins](../formal/Surface/Surface/Check/Expr.lean#L2090-L2144) | Every conditional has an else. Step 2 demands identical branch kinds, visits the guard first and recursively checks the suffix. Step 3 flattens only the initializer, requires Int leaves and an external destination. Neither computes a contextual seed, peels empty alternatives, tracks a skipped stamp, passes sibling hints, rejoins, widens mixed integer types or propagates first-arm opacity. | Actual checker computes all these decisions. Plans fold the source-indexed rows using checked children. No derivation of all scan or nested stamp facts, or proof that inferred joins always yield a plan. |
| [Sequences and inference](../formal/Surface/Surface/Check/Expr.lean#L903-L912) | No context-dependent empty value or collection. | Empty and singleton Int sequences only. Production can infer other sequences, expect another type for an empty expression, or reject a context-free empty sequence. Those successes need not yield plans. |
| [Recording and ownership](../formal/Surface/Surface/Check/Base.lean#L299-L357) | No file, unit, byte range, instance or synthetic context. No intrinsic stream, resolution, pattern, conflict or conversion tables. No overwrite, first-write, absence, alias or rollback policy. The source index in a tree does not ensure legacy read agreement. | Old tables preserved alongside successful visits. No event for every speculative, skipped, failed or intrinsic-only check. No proof of exit-store correspondence or absence through arbitrary siblings. |
| [Depth and diagnostics](../formal/Surface/Surface/Syntax.lean#L366-L370) | Structural recursion and undifferentiated refusal replace `checkDepth` 100,000, loop bounds, source diagnostics and first-error order. Value errors collapse. No scanner, translation fuel or first-refusal classifier. | Original checker bounds run. The emitter has no production scan or fuel theorem. A missing plan is neither a checker error nor an authorized F0028 refusal. |

**Outside the pilot grammar altogether.** The copy still runs the
[model pipeline](../formal/Surface/Surface/Check/Model.lean#L1324-L1422).
There is no pilot rule for parsing or graph identity, units and givens,
model selection and inheritance, pure and effect rewrites, interfaces,
contracts, declarations, type aliases, constants and computed bounds,
pending generic bodies or recursion marking. Nor for self, qualified or
generic paths, holes, strings, characters, floats, fixed widths, tuples,
sums, matches, guards and coverage, sets, maps, ranges, comprehensions,
iteration, indices, operators, derived fields, methods, quantifiers,
binders, closure captures, draws, steps, action calls or branches.
No specification settings, requests, constraints, assumptions,
refinements, history, temporal operators or fairness. Static-only and
experimental modes are outside the measurements. These are absent
rules, not observed disagreements. The [production checker's own
Rust exclusions](../formal/Surface/Surface/Check/Base.lean#L23-L30)
also survive either route.

### What carries over to the present #440 frontier

Use the three parked revisions in **What can survive**, without
combining their file counts. The target is their existing conditional
results at the same premises, including negative cases. It is neither
a completed `checkedSound` nor the classifier for the 264 historical
identities. [F0028](F0028-translation-completeness-plan.md#problem)
counts two concrete record witnesses. The 294 selections in 3b include
failures and come from a different checkout. No new record witness
was constructed.

| Work | Retain | Re-establish or port | Retire only on the direct path |
|---|---|---|---|
| [History](https://github.com/vrai-lang/vrai/blob/af584076f/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean#L43-L81) | Keep `Reached`, `checkedReached` and the distinction between every actual position and a committed entry. Preserve declaration coverage and two pending drains. | A connects derivations to those visits. B must recover setup, visit and lowering effects, resolved-input stability and the committed projection across ordinary and specialized jobs. 3b's visit array is no substitute for this history. | Backwards search for an operand owner or first writer, only if the occurrence and commitment are supplied at construction. |
| [Layout](https://github.com/vrai-lang/vrai/blob/af584076f/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean) | `selectedCases` takes recording success, selected roots and nullary init and unary next signatures. It gives a state layout and successful scan or a named scan failure. Keep source limits, negative controls, layout and generated checks. | Reconnect `declarationFirstWrite` or a forward equivalent for lazy, fallback and folded endpoints. Keep `Remaining` at 400, `Expressions` and `Remainder` as the same open inputs to `families`. | Inverse dispatch to recover how a type slot was filled. Never discard bound occurrence identities or source charges. |
| [Expressions](https://github.com/vrai-lang/vrai/blob/e2c395894/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprIfRows.lean#L85-L110) | Keep `IfRows.translate` on the legacy path, its suffix induction, frame, `valueBudget`, layout and child obligations. Keep existing local, record and binder semantics. | The row callback still owes `NumericRead`, layout of every present destination, guard and block translations and the next invariant at the charged fuel. Reuse these conclusions on the new consumer. Supply actual seed and probe order, skipped accumulators, wrappers and substitution. | Committed interval transport, nested vacancy and repeated table lookup lemmas **for reads no longer made**. 3b proves a local no-write rule, not vacancy from entry through a whole enclosing expression. |
| [Statements](https://github.com/vrai-lang/vrai/blob/e8ece2df3/docs/research/induct-stmt.md#resume-after-the-f0029-investigation) | `valueInduction`, `actionInduction`, `LocalBindings`, ordered let extension, action probes, continuation and scope invariants. | Connect child evidence without adding hypotheses to `statementCases`. Keep its current `OtherRhs`, `Expressions`, both Picks inputs, `Invoke.Cases`, `Branches.Forks` and `Branches.Leaves` open. Keep draw, key ordering, empty tails and call fuel. | Replay solely to find a binder, recover sibling intervals or establish that an assignment stamp survived. Action semantics and transactional probes remain. |
| #248 and #249 | Retain [frame splits](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointSplit.lean), independent observations, [builder](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/BodyBuilder.lean) lemmas and [F0020](F0020-lowering-validation.md) at their existing premises. | Supply the old recorded body and layout or port the builder. Derive recording, request order, role and retention from plain inputs. Prove both directions of load, action, error and verdict correspondence and finite replay. | No independent source rule, refusal proof, validator check or replay obligation disappears. |

With either route, a consumer still using the final span tables keeps
the corresponding recovery work. With A, existing proofs continue to
apply to the untouched production run. With B, even a judgment whose
statement is unchanged can stop reducing under an old proof.
For scale, a whole-word search in Lean files under
`Pipeline/Surface/Tr/Whole` for `exprAt`, `exprBodyAt`, `exprInnerAt`,
`expectedV`, `blockAt` or `ifExprAt` hits 219/515 files on the whole
branch, 437/850 on expressions and 416/828 on statements. These are
overlapping lexical hits, including comments. They are not measured
breakages. The experiment compiled no paused proof tree against the
modified checker.

### Rust execution cost

Neither option needs Rust to construct evidence. The branch changes
no Rust checker source, enabled feature or normal data layout. Keep the
[existing typed IR](../spock/crates/spock_ir/src/lib.rs#L458) and rerun
Lean only for opt-in certification. If an extra trace is proposed,
this is a measured starting point.

The [experimental-rust recipe](../formal/experimental/f0029/justfile)
takes the delivery-v2 path and a new scratch directory. It applies
[a test-only patch](../spock/bench/f0029.patch) to an archive and
uses the guarded Rust 1.97 `spock_types` release library test
`f0029_probe`. One test passed, 14 filtered out. The recipe passed
dry-run and shell syntax checks. Its patch recreated the measured
Rust source byte for byte. All six compared
`Program` values were equal with capture disabled and enabled.
Parsing occurs once. Each timed iteration calls the real lowering
path through `lower_prepared`, constructs and drops its program and
optional trace. Nine paired batches per model alternate the first
mode. Batches use 500 iterations except 50 for `mc`. Times are medians
in microseconds per lowering. Compute ratios within pairs before taking
the median, so the displayed times need not give that exact ratio.

| Model | Off µs | On µs | Paired change, median (range) | Visits | Used / reserved bytes |
|---|---:|---:|---:|---:|---:|
| hour_clock hc | 23.46 | 24.12 | +0.63% (−9.77 to +4.20) | 31 | 1,240 / 1,280 |
| hour_clock hc2 | 23.19 | 23.29 | +0.99% (−3.22 to +4.82) | 31 | 1,240 / 1,280 |
| hour_clock live | 28.30 | 28.80 | +1.66% (−4.02 to +4.14) | 47 | 1,880 / 2,560 |
| lost_update one_proc | 37.21 | 37.59 | +0.55% (−2.88 to +3.05) | 63 | 2,520 / 2,560 |
| lost_update two_procs | 37.51 | 37.74 | +0.56% (−1.03 to +3.24) | 63 | 2,520 / 2,560 |
| btree mc | 270.19 | 271.68 | +1.06% (−2.12 to +3.49) | 801 | 32,040 / 40,960 |

One 40-byte row per successful `expr` return stores the start of the
child interval, unit, span, intrinsic type, expectation and final type.
Counts concern executed calls, including repeated visits. The trace
is a cost proxy. It lacks resolution proofs, branch schedules and
instance provenance. Bytes exclude allocator overhead, the vector
header and any transient reallocation. Both modes use the same
instrumented binary. Every timing range crosses zero. No claim of
negligible overhead, an uninstrumented baseline comparison, a full
Rust corpus run, or the cost of serializing a full certificate follows.

### Planning estimate and decision threshold

Use **expression-equivalent checkpoints** for relative planning, not
hours or counts of theorem declarations. A checkpoint here represents
one focused proof increment with its local checks. The observed row
pilot, the local abstraction audit's 20–40 checkpoint allowance for a
shared suffix pilot, 30–60 for record traces and 100–200 for replay
set the scale. The estimates below are judgment ranges, not elapsed
times. The low end assumes shared providers work in both expression
and statement contexts. The high end assumes another pass for probes,
specializations and effects. Review and integration are explicit.

| Work to regain today's conditional results through the new path | A | B |
|---|---:|---:|
| Shared decisions, lexical and layout invariants, consumer interface | 30–60 | 30–60 |
| Derivation producer and two-way simulation for the covered checker families, or integrated production rules with erasure and compatibility | 110–220 | 80–160 |
| Selected history, declarations, instance and endpoint dispatch | 40–80 | 70–140 |
| Port existing expression, statement, record and quantified consumers and their budget proofs | 80–160 | 120–240 |
| Controls, differential, audits and independent integration review | 30–60 | 40–80 |
| **Incremental planning total to parity** | **290–580** | **340–680** |

A costs zero to leave the old proofs running while the relation is
partial. The estimate is for exercising equivalent consumers, not
wrapping the old result. B saves the second rule-by-rule proof but
changes more proof dependencies at once. If the entire old checker
must be simulated separately under B, budget that work again before
considering replacement. Neither estimate includes finishing the ten
open expression families, outstanding statement inputs or endpoint
descent, every rule outside today's covered families, a full Rust
producer, or stages after #440. The audit's independent 250–450+
simulation estimate is a cross-check, not an additional line item.

[#543](https://github.com/vrai-lang/vrai/issues/543) reports 600–1,000
further expression checkpoints and 83–152 focused hours for the whole
lane to reach `checkedSound` on the current route. These overlap and
use different units. Do not add them. The ten open families still
include `branchJoin`, `constReplay`, `effectiveMeet`, `derivedField`,
`callableIdentity`, `methodDispatch`, set, map and sequence binders and
`quantifierBlock`. The estimates to parity require saving at least
290 or 340 later checkpoints at the low end to pay back on expression
work alone. Two full corpus conditional plans and no observed
specialized visit are inadequate evidence for that bet.

The decision would change if one producer, used at both a callable
and a constant assignment, **derived** the source match, scope,
ordered children and fuel from actual checker runs and supplied the
existing row conclusions without additional premises. Require a new
held-out specialization or probe case, fewer new semantic obligations
at equivalent coverage, an independent challenge, equal corpus and
fuzz outcomes including active hard cases, and a measured disabled
fast path. Until then retain the existing source-only F0028 gates
above. No lane was resumed or public checker switched by this study.
