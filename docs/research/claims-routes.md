# Which claims can leave the execution path?

Design only, based on `origin/main` at `32eb6f732690a699022187942e58013575cc1a0e`.
The fleet research index was absent in Cloud. This reading uses
`docs/HANDOFF.md:175–187` and `spock/docs/rfds/RFD0009-contracts-and-proofs.md` (RFD).
Paths below use R = `spock/crates` and P = `formal/Pipeline/Pipeline`.

**Choose the proposition before choosing the method.** A proof may replace a
particular assertion only if every execution that would reach it would evaluate
it successfully to true, with no other observable work lost. Keep the claim and
its evidence visible even when its runtime cost is zero.

## What each route buys today

RFD lines 13–35, 96–131 and 224–244 distinguish these **proposals**.
`with` is an unsettled spelling in the handoff. There are no two implemented
contract semantics to choose between.

- `where P` on an alias or field would assert P at type checks on bound
  constants, initial values and successor values, including nested values.
  Prove establishment at each introduction before assuming P downstream.
  Restricting successor generation to P would hide the very violation sought.
  Today's analogue is range checking (R/spock_engine/src/types.rs:1–27,
  P/Surface/Tr/Model.lean:295–303). No contract code exists to erase.
- `requires R` would assert R at each demanded call under its actual path
  condition. `ensures Q` would check Q on return. The draft deductive goal
  quantifies over **all** typed arguments satisfying assumptions and R and
  proves Q of the body result. It needs separate definedness and call-site
  proofs. A successful reachable-call check cannot supply that universal lemma.
  Neither clause has a current runtime or Lean discharge route.
- Existing action `require g` selects branches. False yields no result, an
  error sets the error flag, true continues (R/spock_types/src/lower.rs:5167–5177,
  P/Surface/Tr/Expr.lean:1229–1238, formal/TypedTLA/TypedTLA/Mode.lean:385–389).
  It asserts no theorem that g always holds. It remains executable.

| Route and evidence | Proposition and execution |
| --- | --- |
| Complete explicit `spock check` (R/spock_engine/src/compile.rs:440–516, search.rs:416–462,510–531) | For the bound instance and selected settings, the Rust engine found no violation of the checks it completed. Separate safety, deadlock, temporal and refinement coverage. Trust lowering, VM, state identity, reductions and search. Checks run, with local reuse for unchanged reads. No imported proof skips them. |
| `check --symbolic --depth k` (R/spock_smt/src/symbolic.rs:289–331,355–420,992–1030) | No encoded initial, state, step or evaluation failure through k transitions for admitted bindings. Check the boundary before constraining further expansion. Trust the encoder and solver. No assertion removal in explicit search. A prefix needs an independent completeness bound to imply unbounded safety. |
| `prove` (R/spock_smt/src/prove.rs:1–14,381–388,988–1018) | Under assumptions, for every admitted valuation of the parameters actually left open, establish initiation, preservation on admitted steps, implication of safety and step obligations, including separate excluded-state duties. Record whether nonvacuity was checked. Trust Rust VC generation, reductions and deciding backend. Failed induction can give an unreachable pair. No runtime discharge. |
| Ranking and refinement obligations (R/spock_smt/src/prove/liveness.rs:1–30, P/ProofCert.lean:10–25,113–146) | Step simulation allows stutter. Fair refinement additionally needs progress and closure. Credit only named certified goals. SMT rankings retain solver trust. Lean's `LiveCertC` implies constrained refinement, with simulation out of bounds separate. Neither removes guards. |
| Lean enumeration (P/Verify.lean:26–37, Constrained.lean:94–132,331–345) | A true verified check entails `Safe` or `SafeC` for the translated instance. This covers evaluation and applicable terminal duties. Admitted init existence merits its own witness. A kernel proof, a native decision and observing a compiled checker return true have different trust. No Rust execution changes. |
| Lean deductive certificate (P/ProofCert.lean:33–67, Proofs/Ewd998/Four.lean:10–20,235 and Live.lean:559–575,597–621) | Supplying the invariant and global, init, step and local proofs entails `SafeC` without graph enumeration. EWD998 `four` has concrete elaborated theorems and a native translation dependency. No generic import into check. RFD lines 201–212 propose Lean export only. A stub proves nothing. |
| Graph certificate (R/spock_engine/src/cert.rs:1–14, formal/Cert/TlcMain.lean:5–13) | The old direct Spock checker was retired. TLC transport checks refinement for the supplied explicit world, including nonvacuity and closure. Bind the world independently and account for extraction. Emission alone establishes nothing and erases nothing. |
| Trait laws (R/spock_types/src/pure.rs:779–844, formal/Surface/Surface/Pure.lean:509–559, P/Surface/Tr/Census.lean:24–55) | The generated child checks all tuples for each emitted finite case under that model's bindings. Trust the generator and respective checker. Omitted cases remain open. Actual sampling would establish only the recorded inputs. Neither licenses assuming a generic law or skipping parent checks. |

Abstract interpretation is a proposed method here. A sound overapproximation
would need a checked inclusion of every demanding context and proof of truth
and definedness throughout it. No route above gives a general Lean certificate
for a Rust run. Account for source extraction and correspondence to the executed
IR even when the theorem about a translated model is kernel checked.

## Erasure test

For each occurrence e, take all prefixes of the **original** execution reaching
its evaluation point, with bindings, current and next values, locals and branch
choices. Require evidence accepted at the requested trust level for

    for every such prefix p, eval_checked(e, p) = success(true)

and show that deleting just the assertion preserves the continuation, including
effects, choices, enabledness, first failure and trace. Replace one occurrence
at a time by a silent success. Induction over the unchanged prefixes then gives
the same observations. Keep source provenance. Fail closed on any missing link.

1. Bind the evidence to the exact graph, instance, translation, occurrence,
   arithmetic, constraints, fairness and settings. A stronger theorem needs a
   checked specialization. Prove or retain checks of all premises independently.
   No circular use of the assertion, successful return or eventual successor.
2. Cover constants, excluded initial states and successors, changing steps,
   attempted branches that later stop, and calls in guards. Only **earlier**
   successful demands dominate. Preserve short circuiting, ordered constraints,
   match arms, quantifier traversal, arguments and intermediate results.
   Require termination and freedom from errors including missing keys, empty
   choice, division, conversions, depth exhaustion and every checked partial sum.
   See R/spock_smt/src/encode.rs:89–95,115–118,3037–3060,3302–3341 and
   P/Proofs/Mode.lean:81–110. RFD lines 336–348 still describe mathematical
   integers. The current encoder adds i64 bounds VCs. A final in-range value
   cannot justify deleting `(MAX + 1) - 1`.
3. Separate checking a predicate from computing its value. Conservatively keep
   every direct or transitive guard dependency, shared binding, effect and
   diagnostic producer. A proof about successful steps cannot justify changing
   which steps exist. Never drop a call body just because its postcondition holds.
   Preserve the inputs to deadlock, fairness, coverage and reduction decisions.

**Must erase in the proposed optimized path.** On the true branch of a retained
`require x != 0`, a dedicated pure entry assertion `requires x != 0` on the same
immutable checked integer repeats a total, already true comparison. Given the
matching dominance proof, emit zero extra comparisons. Retain argument evaluation
and the guard. This is a performance acceptance test, not a soundness requirement.

**Must keep.** Removing that guard admits x = 0. Likewise, a later guard cannot
protect an earlier division. At x = 5, testing `x <= 4` before `12 / (5 - x) > 0`
stops safely, while reversing them errors (R/spock_smt/tests/constrained.rs:65–74,133–149).

**Current audit.** No proof-driven runtime deletion found for these obligations.
The engine builds checks from the model even for extra `inductive` entries.
The unchanged-read shortcut above relies on prior success. Enabledness slicing
requires both totality and error freedom (R/spock_engine/src/compile.rs:1079–1096).
Operation marks disappear inside prove only when commit obligations are empty
(R/spock_smt/src/prove.rs:224–236). None is a contract proof consumed by check.
This source audit does not certify those optimizations.

Two concrete traps for a future dispatcher deserve Advisor review.

- P/Surface/Tr/Full.lean:178,207–209 separates `inductive` from the invariants
  in `SafeC`. Rust checks their union, including in bounded search. Add an
  inductive-only `x <= 3` to `cut` in R/spock_smt/tests/constrained.rs:36–62.
  At excluded x = 4 the declared `x <= 4` holds but the extra check fails.
  A proof of the former cannot retire the latter. Decide whether to require
  the extra boundary check or classify it as an engine-only diagnostic.
- In `ci/rank/en.spock:1–13,29–32`, the only increment at zero crosses the
  cut. Engine fairness counts it enabled, constrained fairness does not
  (P/Constrained.lean:470–482). Waiting forever can thus disappear from the
  engine's fair behaviors. VC 6 reports agreement independently of ranking
  success. Require agreement or an explicit implication for cross-route reuse.

## Reader report and handoff to ledger-build

Use F0023 and the open implementation PR #198 for #167, inspected at
`394cb504eb0d2e67a57f378b85842ae196726185`. Reuse its rows unchanged
(`ci/ledger.py:24–58,126–154,270–290,342–365,400–425` and
P/Ledger.lean:181–204 on that head). Render each row with its run context.

- Show entry, model and bindings, kind, qualified name, spelling and span,
  requested proposition and domain. Include effective constraints, fairness,
  reductions, arithmetic and bounds. Distinguish source versus subset scope
  from logical quantification. Link graph and tool digests to the run.
- Print `lean` and `rust` status and reason independently, alongside mandatory
  dependencies. Identify executable observation, theorem with axioms, solver
  result, checked certificate or samples explicitly. Reserve `proved` for
  complete evidence in that tier and scope and `refuted` for a validated
  negative. Use `unsupported` for missing semantics, `unchecked` for omitted
  work and `unknown` for inconclusive attempts. Preserve errors and disagreements.
  No upgrade from exit status, expected failure, a CTI or an unreplayed report.
- Keep route details absent from the schema in a linked human report keyed
  by run digest and claim key. Include bounds, sample inputs or seed and count,
  theorem or certificate identity, premises and runtime disposition. Never
  parse reason prose to authorize erasure. Leave unrepresentable routes outside
  the aggregate and disclose missing requests before claiming completeness.

**Example reader output** from `docs/pure-traits.md:77–99` and
R/spock/tests/pure_traits.rs:32–51, historical Rust evidence only.

> Garage, two replicas. Engine reported mc OK on 61,952 distinct states.
> mc_laws checked 433,483 inputs across emitted cases. Three associativity
> cases and one commutativity case went unchecked because they exceeded
> the cap of 1,000,000 inputs per case. Associativity for Params alone needs
> 54,010,152 inputs. No conclusion for those cases or other replica counts.
> No Lean result supplied by this observation.

Example projection of the existing evidence value for an omitted case,
`{"status":"unchecked","reason":"enumeration limit"}`. Join to the parent's
law key with `emitted=false`. Produce one such row per omitted pair even if
there is no child. For emitted aliases require exact child coverage and
successful child safety in the same tier. With parent safety proved and
these gaps, expect `partial_safety`, never complete. A subset run remains
incomplete at source level. The historical counts alone cannot fill a ledger.

**Handoff.** Keep the pre-limit census, alias reconciliation and child join
already in #198. Add rendering of per-case attempted cardinalities, cap,
warning totals and provenance from validated inventory or run artifacts.
If counts are unavailable say so. Test four omitted keys independently of
warning text. Keep bounded, sampled, solver and certificate evidence separate
until ledger-build has an agreed representation and validators for the
requested domain, route, premises and artifact binding. New contract kinds
need inventory before lowering, stable occurrence identities, matching Lean
meanings and mandatory coverage checks before they can affect success.
Do not overload today's invariant keys or the two checker tiers.

## Smallest sequence and decisions

1. Pin the guarantee and inventory first. Test the excluded-state and fairness
   examples above, empty admitted init, a depth k pass failing at k+1, a stale
   binding, and Garage including the broken tie and an all-oversized child.
   Require no false completion or transfer across tiers.
2. Start with one pure alias or field predicate, always checked. Compare Rust
   and Lean on a bad constant, initial value and excluded successor. Measure
   unused and always-on cost against baseline. Keep contracts out until call
   demand and return semantics are specified.
3. Prove the local deletion lemma and connect typed obligations to executed
   code. Enable only the duplicate case first. Compare optimized and reference
   successors, enabled sets, errors and traces on both guard orders, overflow,
   missing key, stutter and disabled branches. Require zero redundant checks
   on the positive case and fallback on stale or incomplete evidence.

**Josh** decides whether the default promise is instance safety or universal
under assumptions, which constraint and fairness semantics govern, whether
nonvacuity is mandatory and whether solver trust can ever authorize deletion.
Recommend explicit scope, admitted init, retained guards and checked proof
of correspondence before deletion. Choose spelling and performance budget
separately. Advisor should resolve the two semantic mismatches above and
whether diagnostic order is part of equivalence before widening the rule.

## Shortcuts

Research limits include the missing fleet index and source-only review of
checker behavior. The Garage numbers are fixture expectations. No new run or
human claim sign-off is implied.

Deliberate implementation deferrals are syntax, VC generation, the Lean
preservation proof, optimizer, performance measurements and ledger integration.
They depend on the guarantee choices above. Until the acceptance cases and
correspondence proof land, retain runtime checks and report open evidence.
