# F0029. Evidence-producing elaboration and compositional verification

Experimental investigation for [#543](https://github.com/vrai-lang/vrai/issues/543).
Base `fe7348d00`. **Test a Lean elaborator before changing the production
frontend.** Keep the Rust fast path, the independent source semantics,
the frozen #440 interface (including `Reached`) and the existing F0020
validator. Leave the architecture decision open for the extension,
migration estimate and independent challenge.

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
  for every value environment. The fragment has no recursive calls.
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
