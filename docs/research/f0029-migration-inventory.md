# F0029 G0. Migration inventory and costs

[Graduation order](../F0029-evidence-producing-elaboration.md#implementation-plan) · [#568](https://github.com/vrai-lang/vrai/issues/568) · [G1](https://github.com/vrai-lang/vrai/issues/569) · [G4](https://github.com/vrai-lang/vrai/issues/549)

**Recommendation.** Start G1 with a single opt-in certification request
and verifier interface. Replay, finite certification, induction and
parametric induction can share the same selected graph. The largest
production gap is proving which raw inputs must reach that interface.
The experimental checker can produce evidence given a derivation in its
fragment. We still need to derive coverage from plain checking. Keep the
current public frontend authoritative until G4 and the recovery lanes parked.

**Snapshot.** This inventory covers [`f37b3ccdb`](https://github.com/vrai-lang/vrai/tree/f37b3ccdb/formal/experimental/f0029)
on `codex/f0029`. The branch base is `fe7348d00`. The production Surface
trees and review manifest match [`origin/main` at `cd6d7eb87`](https://github.com/vrai-lang/vrai/tree/cd6d7eb87).
The [strict CLI from #566](https://github.com/vrai-lang/vrai/blob/cd6d7eb87/spock/crates/spock/src/certified_strict.rs)
is on that main revision and absent from this branch. Integrate against
that interface before connecting the driver. This inventory changes no
code or reviewed statement. scalar35 confirmed the census at `cf51ec4b9`
and requested the retirement corrections recorded below. Recheck pending.

## Cost and decision

A checkpoint means a focused implementation or proof increment with its
local checks. These are judgment ranges for one team, including integration
and review work, excluding queue time. They are alternatives with shared
work, so do not sum the rows. The safety and liveness estimates assume
experimental scope and user-supplied proof annotations.

| Direction and stopping point | Estimated checkpoints | What drives the cost |
|---|---:|---|
| Production graduation through G4 and the first G5 safety capability | **680–1,530+** | G1 request, identity and four outcomes 40–80. G2 driver-first expansion 80–200. G3 blind round and generalization 40–100. G4 production rules, #248/#249, SI-05, compatibility and review 500–1,100+. First G5 controls, performance and CI 20–50. Additional public capabilities and repeated failed challenge rounds can raise this. |
| Broader every-N safety, one second family such as [two-phase commit](../../spock/specs/two_phase.spock) | **80–180** | Family and multi-field state 20–40, message membership and quantified updates 30–70, user strengthening, progress, replay and review 30–70. Require one all-size proof and a failing obligation. Its decision, votes and message history need a stronger relation than exclusion of opposite outcomes alone. |
| First every-N fair leads-to proof on a safety family | **180–420** | Exact source fairness and property binding 40–100, symbolic ranking, enabledness, descent and stuttering 80–180, closure, transfer, controls and review 60–140. Assumes a valid supplied rank and supported safety semantics. Full fair refinement or a new language family adds work. |

**G4 cost risk.** Treat 500 for G4 and hence 680 overall as optimistic.
The [earlier 340–680 range](../F0029-evidence-producing-elaboration.md#planning-estimate-and-decision-threshold)
covered parity with conditional #440 results only. G4 also owes completeness
and compatibility proofs. The low end assumes the same evidence serves
contracts, projected fairness, ledger coverage and the root proof audits
with little additional work. No migration has measured that reuse. Budget
above the low end and re-estimate after porting the first shared reader
through its independent gates.

**Basis and uncertainty.** The [M4a rebuild](../F0029-evidence-producing-elaboration.md#m4a-single-revision-rebuild-for-548)
checked 25 full verdicts out of 26, all with some hand-written Lean.
Its differential covered 28 of 294 current selections and 28 of 264
pinned selections, with zero hits in either fuzz suite. These are
historical baselines, not G2 automated coverage. The [M7 pilot](../F0029-evidence-producing-elaboration.md#m7-safety-pilot-result-and-handoff-517)
needed three symbolic returns for one uniform table. It proved no
ranking. Re-estimate after the first new state representation, refusal
family or fair-action obligation. Repeated attempts without new evidence
trigger the [F0029 stopping rule](../F0029-evidence-producing-elaboration.md#technical-gates-and-measurements).

For a cheaper test of generalization, try two-phase commit first. A
state with one Committed manager, one Working manager and an Abort
message satisfies `consistent`. Delivering Abort to the Working manager
breaks it. This is a preservation counterexample for the bare predicate,
without a reachability claim. The user strengthening must rule out that
combination. It exercises the link from message history to manager state
that the first pilot never needed.

For liveness, bind an actual requested property and declared fairness.
The current [transaction commit](../../spock/specs/tcommit.spock) input
requests neither. Use [`SafeCertC.leadsToFC`](../../formal/Pipeline/Pipeline/ProofCert.lean)
with an [`ExitRep`](../../formal/Pipeline/Pipeline/Fair.lean), prove
nonvacuous fair continuation and exercise a broken rank and a missing
fairness condition. `LiveCertC` adds simulation, exit obligations for
the abstract fairness conditions and a sub-action obligation for fair
refinement. [EWD998](../../spock/specs/ewd998.spock) also needs integer
domains, constraints and refinement. The leads-to estimate excludes
that whole bundle.

## 1. Modules that can move directly

**Eight modules.** Direct means keep the definitions and proofs in their
present scope. Relocate imports, namespaces and build targets as needed.
The source helpers require the same definitions of values, outcomes and
collection operations. A change to those definitions requires rechecking
the dependent proofs. No relocation or rebuild has been attempted.

| Module | Reusable contract |
|---|---|
| `SurfaceQuote` | Quote decoded `Surface.Graph` values. Keep file and import identity checks outside quotation. |
| `CertificateTree` | Propose a literal `VTree` from bounded search. Treat the result as untrusted data. |
| `CertificateChunks` | Retain `checkList`, `checkParts` and the P5 scheduler. Membership is against the entire tree even across chunks. Require the global check and discharge the residual suffix. |
| `CertificatePaths` | Retain `closed`, `paths_sound` and `certifyPaths` for self-loops and finite paths to permitted terminals. A depth miss proves nothing. |
| `SourceBool` | Keep `andR`, `orR`, `impR` on `EvalRes` with the same short-circuit and fault behavior. |
| `AllResults` | Compose fault freedom and the postcondition for every return under choice, guards and collection. Empty output still requires a separate progress check where enabled. |
| `InductionProgress` | Use `enabledCollect`, `emptyDraw` and `can_of_enabled` with `AllResults`. An evaluation fault alone never proves a successor exists. |
| `ParametricMap` | Use `Table`, `initialTable`, `Table.read` and `Table.store` for the exact atom domain, unique keys and untouched indices under sorting. This is a lemma library for one key representation. |

In particular, `CertificateTree` and `CertificatePaths` import
`ModelVerdicts`, `AllResults` imports `MapWitness`, `InductionProgress`
imports `InductionSteps`, and `ParametricMap` imports `InductionRules`.
Move only after narrowing these imports or moving their prerequisites.
Keep quotation and scheduling out of the trusted verdict. No direct
candidate implements production acceptance.

## 2. Modules needing generalization

**64 modules** in the [experimental directory](../../formal/experimental/f0029).
The rows name the missing work. A group may contribute reusable lemmas
even where its executable path must be replaced. Extend the shared
producer once per language family. Keep the source interpretation
independent of the evidence and lowering.

### Expressions and declarations

| Modules | Missing piece |
|---|---|
| `Source`, `Elaboration`, `Base` | Extract the scope, layout, observation and typing lemmas needed by `SliceProof`. The fixed `Window` and `positive` language stays a regression. Replace those fixed names and layouts with resolved declarations. |
| `Assignment`, `Rows`, `Extension` | Extract `Destination.meet` and `Mark.emit`. Replace the supplied destination and all-Int rows with inferred joins, actual conversions or their absence, and both declaration contexts. |
| `Slice`, `SliceProof` | Keep `Plan`, `Scoped` and preservation. Replace `Input.base` over toy `Term` and the two sequence forms with a direct connection to arbitrary covered raw occurrences and their real layouts. |
| `Raw` | Widen `Reads`, `Fits` and `Observes` beyond three scalars and `seqInt`. Include resolution spans, aliases and the production expectations for every covered form. |
| `Producer`, `Production` | Keep `Checked.origin`, `produce_iff` and `compiled`. Derive complete production scheduling, fuel, errors and erasure for the widened raw rules. Test the local `None` seed, negative Nat, dead arms and shadowing. |
| `RowAccount` | Link flattened order and stamps to the actual producer, including probe rollback, shared spans, skipped prefixes and specialized suffixes. Preserve the #550 discriminator and the Int root with two Nat suffix arms. |
| `Provider`, `Callable`, `Constant` | Generalize selector provenance from restricted scalar formals and bodies to distinct declaration owners, receiver and action modes, full lexical scopes, closed assignments and dependent constants. Keep the two consumer tests. |
| `Specialization` | Replace the single-parameter case with a declaration and substitution graph, dependency-sensitive caching and SI-05. Prove unrelated well-formed additions preserve translation semantics for unchanged dependencies. Test wrong owner, order, repeated instantiation and conflicts. |

### From requests to a checked model

| Modules | Missing piece |
|---|---|
| `Frame`, `ModelInputs` | Unify `Header` and `Input` parsing. Carry all legal settings and their order, bindings, duplicate request occurrences and indexed refusals, including settings outside the current tail grammar. |
| `ModelResolve` | Derive raw occurrence to resolved term correspondence independently of the resolver. Cover full layouts, dispatch, binder domains, actual arguments, probes, resource limits and refusal positions. |
| `ModelDeclarations` | Replace restricted environments, payload tests and constant lookup with full declaration order, owner, type arguments, dependency and cycle checks. Preserve nominal identity for equal layouts. |
| `ModelBlocks` | Supply value and action block coverage, ordered pattern alternatives, aliasing, draws, invocations, returns and effects with before and after scopes and charged fuel. |
| `ModelLink` | Replace single-file and constrained two-file projection support with the actual import graph, aliases, unit identity, binding substitution and cross-unit failure order. |
| `ModelScalar`, `ModelPiece` | Extend the raw scalar evaluator and site proof to all expression contexts. Establish conversions and fault agreement on arbitrary environments at the exact use, including bad values. |
| `ModelSource` | Extend independent term and action execution to the widened language. Relate the resolved plan to raw syntax, state the shared value and collection assumptions, and account for recursion, effects and constrained behavior. |
| `ModelEvidence`, `ModelCheck` | Extend `ValueIn`, `Body`, `Derivation` and request indexing. `produce_complete` starts from a `Checked` witness. Derive that witness from in-scope plain success or give the independent first exclusion, with full diagnostics and handle discipline. |
| `ModelLower` | Extend the typed emitters, `ValueIn.preserves` and `Body.preserves` with each new constructor. Preserve substitutions, evaluation order, errors and the exact successor list under the production configuration. |
| `ModelMeaning`, `ModelLoad` | Extend `safe_iff` and `load_eq` to the complete ordered checks, constant and assumption failures, configured limits, terminal settings and attached requests. Connect that same instance to the reviewed meaning. |
| `ModelConstraintInput`, `ModelConstraints` | Replace the last-entry filter split with general state and step constraints. Bind admission, excluded transitions, terminal policy, nonempty initialization and machine closure to the same request. |
| `ModelVerdicts` | Carry `Clean`, `Violation`, `trace_iff` and reachability to constrained and mixed requests. Include the actual generated or declared origin and distinguish predicate faults, action faults and deadlock. |

### Finite certification and replay

| Modules | Missing piece |
|---|---|
| `FiniteFiles` | Version and bind the candidate to the exact export, selection, request inventory and lowered program through #566. Cover or explicitly refuse unsupported encodings such as bit vectors. |
| `FiniteSearch`, `FiniteGenerate` | Separate strategy selection from file IO and the restricted header checks. Return indexed refusals and named budget failures, including an oversized initial frontier. Keep search outside the proof. |
| `FiniteVerdict` | Extend `Certified` and `diagnose` beyond plain safety and the optional single generated slot. Bind the first fault or false occurrence and remaining siblings to the report. Preserve nonempty initialization. |
| `FiniteVerify` | Replace fixed filenames and summary promotion with a fresh, isolated verifier invocation and typed checked results. Require successful exit, identity and axiom checks even if an earlier command printed success. |
| `MapWitness` | Extend the partial map-draw witness reader to other draws and compositions if needed. Require complete consumption. A miss cannot justify rejection or prove absence of faults. |

### Fixed-size induction

| Modules | Missing piece |
|---|---|
| `Induction` | Separate `Result`, `conclude` and `counterexample` from file IO and command auditing. Give user strengthening and requested safety distinct roles. Prove the link for each policy. |
| `InductionRules` | Retain the column and subset lemmas. Extend representation, domain and reflection rules to every new shape and obligation, including error results and progress. |
| `InductionColumns` | Replace fixed key, cell and arithmetic patterns with schema-driven symbolic values and checked integer operations. Preserve overflow and missing-key controls. |
| `InductionClaims`, `InductionSteps` | Replace partial string-based proof generation with compositional obligations carrying stable source locations, branch paths and unsupported reasons. Keep the kernel equations against actual observations and steps. |
| `InductionSelect`, `InductionInput`, `InductionBase` | Bind selection and invariant identity to the shared request. Prove complete start coverage without materializing infeasibly large start lists. Keep dropped-row rejection. |
| `InductionSafety`, `InductionAdvance` | Generalize totality, enabledness and named-field preservation beyond current branch and draw shapes. Return each unresolved obligation with a substitution when available. |
| `InductionSample`, `InductionSubstitution` | Check arbitrary initial sets and schema-typed substitutions. A noninductive unreachable row refutes the proposed invariant proof only. |
| `InductionReject`, `InductionFault` | Support any failing initial occurrence, generated slot and reachable fault site. The fault template currently tests the first start and an empty successor list with an error. |
| `InductionRefute`, `InductionBound`, `InductionReplay` | Replace first-row, first-successor or slot-zero assumptions where present. Unify witness ingestion and check the exact ordered occurrence, fault freedom and clean reachable prefix before reporting a violation. |

### Parametric induction

| Modules | Missing piece |
|---|---|
| `ParametricInput` | Take the parameter, carrier, naming rule and admissible domain from a family description. Replace the one-header label rewrite and fixed-plan transport when a parameter changes declaration bodies or dependencies. |
| `ParametricLogic` | Retain `Reflect` and `actors`. Generalize the single observation, uniform start and deadlock-off `advance` to multiple predicates, relational starts and quantified progress obligations. |
| `ParametricGenerator`, `ParametricBase` | Generate over multiple tables, richer keys and quantifier shapes. Check all generated equations against the symbolic source at arbitrary size. Refuse unsupported expressions explicitly. |
| `ParametricStep` | Replace the binary exclusion tactic and positional guard projection with rules selected from the generated invariant and guard structure. Handle multi-key updates and preserve the arbitrary-size and original-instance conclusions. |
| `ParametricWitness`, `ParametricRefute`, `ParametricBlocked` | Replace the list of single-table tag writes with typed family witnesses, arbitrary failing slots and general traces. Keep same-prefix rejection on the unmodified protocol as a regression. |

### What stays in the test and research suite

These **155 Lean files** are outside the migration set. Keep them as
fixtures, reference results and regression tests. A trailing star covers
the whole filename prefix at this revision. In this table only, counts
refer to Lean files. Do not let an automatic driver import a solved
model's proof.

| Files or prefixes | Count | Disposition |
|---|---:|---|
| `Boundary`, `Challenge`, `Coverage`, `Recording`, `Study` | 5 | Keep the checker-copy experiments, projection comparisons and corpus reader. Only move a comparison harness to CI after isolating the copy from proof imports. |
| `Controls`, `ExtensionControls`, `ProducerControls`, `ProbeControls`, `RowControls`, `CallableControls`, `ConstantControls`, `SpecializationControls`, `LayoutControls` | 9 | Keep rejection, seed, scheduling, conversion, binding, specialization and layout discriminators for G4. |
| `FrameControls`, `ModelSourceControls`, `ModelResolveControls`, `ModelEvidenceControls`, `ModelLowerControls`, `ModelMeaningControls`, `CertificateControls`, `FiniteReject` | 8 | Keep boundary, negative and corruption tests. `FiniteReject` checks that a semantically corrupted candidate fails on a ready input. |
| `ModelCensus`, `ModelDifferential`, `DrawSamples` | 3 | Keep the census, differential and sampled states in the test suite. Expand comparison to the complete production request and both modes. Remove fixture imports from any shared test harness. |
| `Integrated*`, `LostUpdate*`, `Handshake*`, `TCommit*`, `Cohort*` | 22 | Keep #548 verdicts, #551 controls, raw inputs, replays, selection and production comparisons. `LostUpdateDifferential` imports the old translator. Never import it to justify a verdict. |
| `Bakery*`, `Bosco*`, `Btree*`, `Cham*`, `Ewd*`, `Fifo*`, `Life*`, `Nbacc*`, `Queens*`, `Regular*` | 53 | Keep the model proofs, projections, comparisons and counterexamples. B-tree is still partial. Promote a proof rule only after removing concrete input dependencies and testing another case. |
| `Snap*`, `Store*`, `Substring*`, `TwoPhase*` | 55 | Keep path partitions, model invariants, storage benchmarks, certificates and controls. `SnapshotPages` and `SnapshotWorker` would need a general lossless codec and a checked closure handoff. `TwoPhaseCompiled` and `TwoPhaseCompiledControl` use native decisions and stay outside the kernel route. |

The seven other tracked files are `Integrated.spock` and `producer.patch`
(fixture and checker-copy experiment), `finite_cases.py`, `signed_cases.py`
and `induction_control.py` (test setup), `snapshot_storage.py` (untrusted
storage benchmark) and the [justfile](../../formal/experimental/f0029/justfile).
Keep the recipes reproducible. Extract common orchestration for G1
without importing case tables, expected outcomes or the patched checker.

### The first G1 change

* Give replay, finite search, fixed induction and parametric induction
  the same request identity. Include source and import graph, selection,
  lowered program, ordered request inventory, supplied invariants and
  parameter domain where applicable. Bind the proof to the exact object
  checked. Preserve the distinction between a typed-model verdict and a
  theorem about the selected raw graph.
* Choose a strategy or honor an explicit one. Keep proposals untrusted.
  Gate the typed report on successful kernel verification, coverage of
  the requested scope and a successful verifier process. A failed tactic
  can leave later output in the log. Do not promote it. No silent fallback
  to recovery or to a smaller instance.
* Return certified, certified counterexample, unsupported with first
  reason, or inconclusive with an open obligation or exhausted budget.
  Preserve #566's separate evidence failure path. Its exits are 0 and 1
  for certified outcomes, 15 for unsupported or incomplete, and 150 for
  evidence or tool failure. A noninductive witness alone leaves safety
  unresolved. It takes a genuine reachable violation to certify a counterexample.
* Exercise corruptions, generated and declared slot mixups, a substitution
  without a reachability proof, a bad import edge, a switched size, a dropped start and
  the M7 blocked trace. Ordinary Rust checking stays unchanged. Keep the
  [blind protocol](../F0029-evidence-producing-elaboration.md#technical-gates-and-measurements),
  independent author, frozen commits and separate G3 generalization tests.

## 3. Legacy modules and proofs to retire conditionally

**Retire the dependency only after its replacement earns the same
claim.** The production path runs [`Front.run`](../../formal/Pipeline/Pipeline/Surface/Front.lean)
with recording, then [`accept`](../../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean)
requires `trFull` and handle discipline. The signed links are in
[`Reading`](../../formal/Pipeline/Pipeline/Surface/Tr/Reading.lean) and
the [C1/C4 register](../F0029-evidence-producing-elaboration.md#review-and-compatibility-register).
The experimental recovery families below have separate coverage and
regression gates. Their existence does not make every helper a signed
dependency. All paths under `Tr` below are relative to
[Pipeline.Surface](../../formal/Pipeline/Pipeline/Surface).

### Production readers and their replacements

| Retiring implementation or dependency | Last claim or gate to reconnect |
|---|---|
| [`Check.Base`](../../formal/Surface/Surface/Check/Base.lean) recording fields and specialized tables, [`Check.Expr`](../../formal/Surface/Surface/Check/Expr.lean) writes and instance replay in [`Check.Model`](../../formal/Surface/Surface/Check/Model.lean) | #248 plain-success classification, diagnostics, `checkModelInfo`, `checkModel`, static checking, typed output and C4 `Front.run`. Replace ordinary and specialized type, resolution, pattern and conversion writes with occurrence evidence. Preserve recording conflicts as refusals, spans, substitution and order. Keep static and diagnostic clients working before removing storage. |
| `Front.tyAt`, `Tr.Cx.tyAtRec`, `resAtRec`, `patTyRec`, `wantAtRec` and conversion re-entry | #440 layout, init, next and tests, #550 suffix behavior, #551 SI-05. Every read gets an indexed witness, including absence. Prove layout and conversion agreement and resolve the known #550 difference explicitly. |
| Table-driven parts of `Tr.Expr`, `Pattern`, `Fuel` | #248 lowering completeness and #249 source correspondence. Replace `trBlock`, `trBlockA`, `trMethod`, `trCall`, `matchPat`, `bindPat` consumers. Retain successful and refused fuel stability, name freshness, search order, overflow and first-match guarantees. |
| Recorded-state arguments of `Tr.Model`, `Props`, `Full`, `Refine`, `Sym` | C4 `trModel`, typing, `entriesOf`, `trFull`, `trRefine`, properties, ignored keys and fairness. Recheck constraints, duplicate requests and failure positions. C2/C3 need temporal, fairness, closure and refinement transfer. Account for `fairOf` falling back to `[]` and `ignoredOf` marking the gap. Block dependent certification without erasing an unaffected sibling or a valid safety result. Review any change to that behavior. |
| State-dependent `Tr.Fx`, `FxRefine`, `Accept`, `Reading` | C4 `accept_iff`, `accept_typed`, `Frontend.tr`, `tr_meaning_of_accept` and C6. Preserve model enumeration, bindings, effects, discipline and the exact accepted model. Port `check_of_accept` and the effect typing links. Keep `Handles` and erasure until every required use has a replacement. |
| Old frontend applications in `Surface.Verify`, census and comparison paths `Tr.Census`, `IRDiff` | Reconnect C1 `OfElab`, `ElabSafe`, `ElabUnsafe`, `ElabSafeC` and C4 `ElabProps` and its checker. Keep C5 and [F0020](../F0020-lowering-validation.md) validation, source-to-IR agreement and replay. Retain comparison capabilities after removing the old production call. |

Keep typed builders in `Tr.Base`, renaming results in `Alpha` and
`FxAlpha`, the `FoldOverflow` controls, source limits, handle rules,
core typing, evaluation, search, tree soundness and replay. Audit their
call sites and move the necessary definitions without changing the
guarantees. No approval to replace a signed statement follows from this list.

### Other readers that block retirement

**F0026 contracts.** Before removing `tyAt` and `resAt`, migrate
[`Contracts.eval`](../../formal/Surface/Surface/Check/Contracts.lean#L138-L155).
Supply the contextual byte type at the literal (the whole expression for
a signed literal) and resolve local versus constant at the path span.
Losing either lookup can turn an evaluated contract into an unsupported
one. Reconnect [`byte_provider_sound`](../../formal/Surface/Surface/Check/ContractEnumeration.lean#L89-L92)
and [`check_providers_sound`](../../formal/Surface/Surface/Check/ContractAggregation.lean#L57-L64)
to the replacement evaluator. Preserve nonempty selection, feasibility
per contract and every provider duty over all 256 bytes for the selected
model and initialized constants. Require the [F0026](../F0026-contracts.md)
release inventory and Rust/Lean controls in [`contracts.yml`](../../.github/workflows/contracts.yml#L32-L33)
(`corpus` in `research/contracts`). For [`corrupt_frame`](../../research/contracts/corpus.py#L79-L80)
feasibility must still pass. Both providers must reject the postcondition
at input 255, result `0u8`, span `404-420` (exit 1).

**Projected fairness.** [`Tr.FairViews`](../../formal/Pipeline/Pipeline/Surface/Tr/FairViews.lean#L131-L139)
is outside C4's `Reading` import graph. Replace its recorded reads in
both [`Main`'s `FairViews.checked` path](../../formal/Pipeline/Main.lean#L136-L141)
and [`ObligationReport`'s `requests` and `validate` path](../../formal/Pipeline/Pipeline/ObligationReport.lean#L250-L262).
Preserve `checkedAt_sound`, including definedness, successor order and
multiplicity, nonstuttering membership and enabledness. Change only
fairness, leaving Next and reachable states intact. Require both
[`pipeline.yml` checks](../../.github/workflows/pipeline.yml#L261-L265)
for labels, closure and trigger evidence (`obligations_test.py`) and
projected translation on controls and matching models (`fairness_views_test.py`).

**Ledger.** Reconnect [`Ledger.checkModel_sound`](../../formal/Pipeline/Pipeline/Ledger.lean#L199-L204)
to the same resolved requests and accepted translation. Retain mandatory
checks, the `view` exclusion, exact coverage, conditional `ElabProps`
and satisfaction of every claim. Preserve both [request](../../formal/Pipeline/Pipeline/Ledger/Requests.lean#L240-L247)
and [expectation](../../formal/Pipeline/Pipeline/Ledger/Expectation.lean#L142-L150)
`projection` theorems. Discarding classification must recover exactly
`Front.run g m >>= trFull` or its reviewed replacement on failures as
well as successes. Classifying a setting cannot discharge its obligations.

### Experimental proof families on the reference branch

The [Pipeline recipes](../../formal/Pipeline/justfile) reach **185 of 189**
`Preservation` modules by static imports. The [`Pipeline` root](../../formal/Pipeline/Pipeline.lean#L41-L44)
imports `ModelBodies`, `ModelControls` and `ModelLayout`, each of which
imports `ModelExtension`. It also imports `Tr.ConstantOrder` directly.
Require the [root build and axiom audit](../../.github/actions/pipeline-build/action.yml#L29-L41)
for both groups before retiring the old dependencies. Keep the audited
results and negative controls in the replacement audit.

The counts partition the 706 tracked Lean files under `Tr`, including
21 ordinary top-level files. Count `ConstantOrder` only in those 21.
**Counts describe the review surface, never a bulk deletion target.**

| Family | Retirement boundary and dependent check |
|---|---|
| `Fragment*` (355) | Retire the recording loop, vacant slots, write survival, positional read and witness scaffolding in `FragmentRecording`, `FragmentMixedWrites`, `FragmentMixedReads`, `FragmentParamReads`, `FragmentReferenceWrites` and their consumers only after the `FragmentComplete` cases can prove coverage and retention from checked syntax. Keep the `experimental-fragment` controls. |
| `Tr.ConstantOrder` (one of the 21 top-level files) | Replace the old constant dependency and recording premises only after the root build and [`scripts/axioms.lean` audit](../../formal/Pipeline/scripts/axioms.lean#L132-L221) cover declaration order, both value sources, completed visits, budgets, inline agreement and [repeated-edge rejection](../../formal/Pipeline/scripts/axioms.lean#L213-L221). |
| `Preservation/*` (189) | Replace old checker-state premises such as `Recording`'s `Slots`, `strictWrites` and `mixedWrites` in the #249 composition and witness proofs. Preserve the source semantics, both directions of the scalar IR bridge, choice, scope, ordering and fault results under `experimental-preservation`. Keep semantic replay even when recording replay disappears. Require the root build and [extension axiom audit](../../formal/Pipeline/scripts/axioms.lean#L110-L133) for the four additional modules, including inherited state, selected bodies, mixed layouts, `rejectOld` and `rejectDropped`. |
| `Whole/*` (72) and `Whole2/*` (10) | Replace the selection and table reconstruction behind `Whole.Model`, `Whole2.Model`, `Records.Model.completeWithAssumptions` and `completeOfReadings`. In `Records`, retire `BodySites` old reads and the table-dependent parts of `JointSites`, `JointReach`, `JointTrace`, `JointLocal` and `AssumptionReads` only after reproducing first conflict, occurrence order, closed assumptions, bounds, constraints, temporal expansion and paired refinement. Preserve `JointSplit` reconstruction and the four `Records.Sound` results. Gates include `experimental-whole-model`, `experimental-whole-batch`, `whole-model-census` and `whole-model-refusals`. |
| `Binders`, `Calls`, `Collections`, `Domains` (17) | Replace translator context and history premises where they exist. Keep visit, domain, binding, aliasing, quantification and collection semantics. Reconnect `experimental-binders`, `experimental-calls`, `experimental-collections` and the domain controls in `experimental-preservation`. |
| `Families`, `RangeState`, `CarTalk`, `SumsEven`, `TideFerry`, `LiveClock` (42) | Retire per-model routes through the old checker only when the corresponding #248/#249 result or explicit exclusion is recorded. Keep model inputs, source results and family controls including `experimental-sums-even`, the whole-model comparisons and temporal tests. A new generic success cannot stand in for an untested old case. |

### Parked #440 work

The [M0 inventory](f0029-proof-inventory.md) identifies the preserved
results and six regression groups. These are branch-only references
outside the 706 files counted above. The following dependents are proof
obligations, including unfinished ones. No parked proof supplies a
missing production premise.

| Snapshot under `Whole/Records` | Recovery proof to retire | What must replace it first |
|---|---|---|
| [Whole bodies](https://github.com/vrai-lang/vrai/blob/6c17a694b/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointDispatchWrite.lean) | `declarationFirstWrite`, endpoint dispatch and first-write search | #440 selected declaration, actual endpoint, unit, layout, generated tests and budget. Derive closed init, unary next and each Boolean request. Keep `BodyReached.checkedReached` and the frozen `Reached` interface in the reference. |
| [Expressions](https://github.com/vrai-lang/vrai/blob/b99137748/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprVisitEdges.lean) | `VisitPath.joinReads`, cache survival and vacancy proofs | `BodyExpr.IfRows.translate` needs actual seed and suffix order, conversion presence and absence, type, scope and fuel for callable and constant consumers. |
| [Statements](https://github.com/vrai-lang/vrai/blob/3444d35ea/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtDefinitionIf.lean) | `stamped`, `stampRead` and `BodyStmtIfWrites.closeWrites` | `valueInduction`, `actionInduction` and `statementCases` need the checked RHS in the old scope, exports to the new scope, fork, draw and invoke child evidence and empty-tail charge. |
| [Quantifiers](https://github.com/vrai-lang/vrai/blob/affb52a04/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantBinderPath.lean) | `Path.atDomain` prefix recovery and `BodyNameBlock.PartSlice` history | #440 domain quotation needs each domain before its binder, probe isolation, field order, uniqueness, cardinality and exact enumeration limits. |
| [Records](https://github.com/vrai-lang/vrai/blob/2fa906187/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordBranchScan.lean) | `PatternPath.tupleReplay` and `BodyRecordRoles.Visit.shortRole` interval recovery | #440 pattern typing and #249 first-match semantics need constructor and payload identity, testing versus binding, sibling scopes and tuple-prefix charges. |

**Deletion test.** For each row, locate the last reader in the production
and experimental import graphs, replace its proof obligation, rerun the
corresponding controls and compare refusals as well as successes. Keep
the [F0028 gates](../F0028-translation-completeness-plan.md) including
plain-success completeness, ordered retention, two-way preservation
through IR, and fair runs and outcomes in scope. Repeat the pinned and
current corpus and per-family fuzz differentials with no unresolved
differences. Recheck claim dependencies, full build, axiom audit and
disabled-path Rust performance. Require human review **before** changing
C4 and fresh sign-off for affected claims under [REVIEW.md](../../REVIEW.md).
Then retire only the unused implementation. Preserve the frozen reference.
Per-capability graduation still needs its own breaking test and clean
full-corpus CI.

## Inventory checks and handoff

The file census covered all **227 Lean files and seven other files** in
`formal/experimental/f0029`. Following local import statements from
`FiniteGenerate`, `FiniteVerify`, the seven induction leaves
(`Advance`, `Bound`, `Fault`, `Refute`, `Reject`, `Replay`, `Substitution`
with prefix `Induction`) and the three parametric leaves
(`Step`, `Blocked`, `Refute` with prefix `Parametric`) found 68 modules.
Adding `Constant`, `CertificatePaths` and `ModelConstraints` brought in
four more, including `ModelConstraintInput`. Lists 1 and 2 partition
those 72 without duplicates. In particular the constrained frontend is
outside the current automatic paths. The 155 remaining Lean files match
the test and research groups exactly. This is a static import census,
not evidence that every imported declaration is used.

**Recheck after scalar35's review of `cf51ec4b9`.** The corrections
add the contract and ledger dependencies, separate projected fairness
from C4 and distinguish recipe coverage from the root build. The
185/189 count follows local imports from modules named in the Pipeline
justfile and imports in the Lean scripts it names. Adding the `Pipeline`
root reaches all 189 and `ConstantOrder`. No Lean or Rust runs, proof
edits, new verdicts or performance measurements in this docs-only checkpoint.
