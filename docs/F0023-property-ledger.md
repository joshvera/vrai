
# F0023: Property status ledger

Status: Accepted 2026-12-12 (see "Decisions"). Author: Josh Vera. Nothing here is built beyond what PR #127 landed.

Builds on [F0019](F0019-surface-semantics.md), against `5a7939af`. The acceptance changes described below refer to PR #127, merged at head `2e0fa9a0`; citations marked "on #127" refer to that head.

**Model-wide success requires every requested claim to have a meaning, including its applicable fairness and settings, and a completed successful check.** Acceptance establishes that Lean has a typed reading of the model. A model may establish safety while temporal claims remain open. Report that result as partial safety.

Lean remains the dependent core. Construct the ledger from translation and checker evidence outside Spock's search loop. Require no extra exploration, instrumentation or allocation in the Rust engine.

Paths below abbreviate `formal/Pipeline/Pipeline/` as `P/`, its `Surface/` directory as `S/`, and `spock/crates/` as `R/`.

This is a vrai-only layer. It reads spock's reports but does not change spock's language, output, JSON or exit codes; spock keeps promising that its search matched the model's `expect`, and the ledger adds vrai's larger promise that every requested claim has a Lean meaning and a completed check.

## 1. Identity and requests

Inventory the effective source model before translating its claims. Resolve inheritance, overrides, `spec` entries and instance bindings using the language's rules (`formal/Surface/Surface/Check/Model.lean:86–129,1058–1090`, `S/Tr/Model.lean:186–212`).

A claim key is the tuple

```
(entry path, model instance, kind, qualified claim name)
```

Use the normalized entry path relative to the source root, declared model name and concrete bindings, and resolved defining module, owner, type arguments and member. Retain source spelling and span for diagnostics. Record the source graph digest, effective settings and checker revision with each run so evidence cannot migrate between different inputs.

| Kind | Requested by |
|---|---|
| `invariant` | Each effective `invariants` entry |
| `step_property` | Each `step_properties` entry |
| `temporal` | Each `properties` entry, regardless of checker support |
| `law` | Each applicable finite trait, law and concrete instance for the parent model |
| `refinement` | Each `refines` entry, identified by qualified target spec and mapping |

Generated `M_laws` is a separate model linked to `M`. Record the generated invariant name as an alias of the law key. Inventory cases before the enumeration limit, including `unchecked` cases when no model is emitted (`R/spock_types/src/pure.rs:355–405,779–844`, `formal/Surface/Surface/Pure.lean:551–572`). A whole-source run includes these models.

Record refinement index `k` as a locator, together with both instances and the mapping. Match Rust's synthesized name to that key (`S/Tr/Refine.lean:66–78`, `R/spock_types/src/lower/refine.rs:66`).

Reject duplicate keys before constructing lookup tables. Show both locations. Preserve unresolved references by source location as unsupported requests pending resolution. Never join by suffix. Today's translator returns short names and can report `?` on failure (`S/Tr/Props.lean:94–104`, `S/Tr/Full.lean:44–47,140–146`).

The full request includes all five kinds and mandatory model checks. `expect` describes an anticipated answer and never creates, removes or proves a claim.

## 2. Status and evidence

Keep one status per key, checker and run. Proof and refutation are incompatible conclusions. The three remaining statuses distinguish why a conclusion is unavailable.

| Status | Producer and required evidence | Promise |
|---|---|---|
| `proved` | Lean checker with a soundness theorem, or Rust adapter with affirmative, complete coverage | The claim holds within the recorded semantics and evidence tier |
| `refuted` | Sound negative checker or independently validated counterexample | The identified claim is false within that tier |
| `unknown` | Checker attempted the check without decisive evidence, including timeout, failed induction or `not shown` | Neither answer established |
| `unsupported` | Translator or checker identifies missing semantics, an incompatible setting or an unsupported procedure | This route cannot decide the requested claim |
| `unchecked` | Inventory or runner records deliberate omission, earlier stop or unavailable prerequisite | No check completed for this request |

Distinguish unsupported reasons `translation`, `shape` and `setting`. A translated formula without a checking procedure still has a meaning. `checkPropIn` returns false for absent goals and unsuccessful checks alike (`P/Props.lean:562–585`).

### Evidence tiers

- **Lean-backed.** Record the soundness theorem and evaluation route. Distinguish kernel evaluation, native evaluation and executable observation. Native proofs additionally trust compiled evaluation (`P/Proofs/ElabPropsNative.lean:22–39`). A CLI report records an observed checker result. It does not itself constitute a kernel proof.
- **Engine-reported.** Record Rust's actual report, checker mode, scope and any independent replay. Rust evidence never acquires Lean theorem status through agreement.

Require replay against the same model, settings and named predicate before promoting a reported violation to `refuted`. Validate reachability and the violating state or step, or the fair infinite continuation for a temporal claim. Branching and probability witnesses need their own semantic validators (`R/spock_report/src/json.rs:216–228,327–365`). Preserve an unvalidated violation as `unknown` with the raw report. Existing Lean negative routes include fair lassos for stabilization and refinement (`S/Verify.lean:318–347`).

The experimental `just experimental-temporal-replay` captures fresh Rust
reports for the [21 inventory requests](https://github.com/vrai-lang/vrai/issues/177).
It binds each to its source file, selected model and qualified property.
Lean checks seven lassos (initialization, edges, closure, fairness and
formula) and one initial predicate against the translated source model.

For the other 13, the experiment requires the recorded Lean refusal and
independently evaluates the checked IR exported by the same Spock binary.
This trusts Spock's front end. The validator reconstructs reachable states
without using the engine's search results. It rejects unsupported settings,
actions and formulas, or a graph exceeding 64 states.

- Five past-time reports require a legal prefix whose final state violates
  the implication, including the history of that particular path.
- Five branching reports require a progressing cycle avoiding the goal,
  a missed deadline counted in state changes, an unreachable exit, or an
  absorbing target with no fair continuation.
- Three probability reports identify an initial state. To refute positive
  reachability under every scheduler, one scheduler must be able to stay
  in a target-free trap. To refute almost-sure reachability, a positive
  chance of reaching such a trap before the target suffices. Keep all
  outcomes of each random draw together when testing closure.

The workflow retains the reports, checked inputs, Lean replies and control
results. Only the fresh requests appear as `refuted` in `validated.jsonl`.
The original inventory stays unchanged. This executable evidence covers
states and predicates. It gives no theorem or validation of action labels.

For inline refusals the producer returns the effective property position
and source byte offset together. The comparison requires a bijection with
the resolved requests. `just experimental-temporal-controls` accepts reversed
replies with intact identities and rejects crossed reasons even when those
reasons arrive in request order.

A failed induction step can start in an unreachable state (`R/spock/src/suite/assess.rs:315–336`). An aggregate safety refutation establishes `¬ SafeC` without identifying every failed predicate (`S/Cli.lean:150–165`). Never distribute either result across individual claims.

## 3. Dependencies

Record each effective setting as applied, irrelevant with reason, or unsupported for each affected claim. An unclassified setting prevents completion.

- **Safety.** Use `SafeC`, including assumptions, non-erring initialization with an initial state, declared types, state and step constraints, invariant checks on excluded successors, non-stuttering step properties, deadlock and terminal handling (`S/Tr/Model.lean:352–372`, `P/Constrained.lean:97–132`). Record mandatory checks separately from named requests.
- **Temporal.** Require the actual fairness, state coverage, safety and machine closure. The current aggregate excludes both kinds of constraints (`S/Verify.lean:519–545`). Mark constrained temporal claims `unsupported` until a matching semantics and checker exist. Preserve constrained safety.
- **Refinement.** Require both fairness translations, the mapping and applicable plain or constrained refinement obligations. Keep the constrained certificate route distinct (`S/Tr/Refine.lean:42–48,67–71`, `S/Verify.lean:132–150`).
- **Symmetry and view.** An unreduced full-state check can establish a symmetry-independent claim. A reduced check needs justification that it preserves that claim. Record Rust's incompatible combinations separately (`R/spock_engine/src/properties.rs:169–195`). Treat an unapplied `view` as unsupported for state-based checks. Rust explicitly refuses views because they change which states count (`R/spock_engine/src/compile.rs:438–441`).
- **Other settings.** Account for `properties` individually. `inductive` and `rankings` affect proof routes using them. Record assumed constraints, certified targets and enabledness agreement before comparing ranking proofs with search (`R/spock_report/src/smt.rs:37–90`). `hidden`, `inputs`, `environment` and `log` concern trace interpretation. They do not gate ordinary model checking. `expect` belongs to suite reporting (`S/Tr/Full.lean:129–160`).

### Fairness fallback

`fairOf` returns `[]` both when fairness is absent and when translation fails. `ignoredOf` records the latter. On the base revision the aggregate omits that distinction (`S/Tr/Model.lean:302–310`, `S/Tr/Full.lean:148–160,196–208`, `S/Verify.lean:519–545`).

- **Absent.** Empty fairness is the requested semantics.
- **Present and translated.** Use exactly the translated conditions, including a legitimately empty expansion.
- **Present and failed.** The requested proposition `∀ σ, FairBehavior F σ → φ σ` cannot be stated in Lean through this translation. Its dependent claims are `unsupported`, regardless of the fallback answer. Use no fallback result as claim evidence.

For unchanged transitions, fair behaviours are a subset of all behaviours. A universal proof over all behaviours would imply the universal obligation restricted to `F`. The reverse implication fails, and an unrestricted counterexample may be unfair. This monotonicity argument cannot supply the missing Lean meaning of `F`. It also does not justify dropping fairness from existential obligations.

Machine closure requires every finite behaviour prefix to extend to a fair behaviour (`P/MachineClosure.lean:42–47`). Closure with empty fairness establishes nothing about extension under the requested fairness.

Require closure whenever the model declares fairness, including fairness-only models. Failed translation leaves independent safety available. Failure to establish closure gives `unknown` for dependent translated claims. A demonstrated closure violation refutes the closure obligation itself. The negative direction of `closedB_iff` requires exact reachability and indexing premises (`P/MachineClosure.lean:414–430`).

## 4. Aggregation

Compute outcomes **separately for each evidence tier**, using the same function. Call the Lean result `outcome` and the Rust result `engine_outcome`. Reserve `complete` as an unqualified user-facing claim for the Lean result. Render the corresponding Rust result as `engine_complete`.

For a given tier let:

- `R` be the independent inventory of requested claims.
- `base` mean acceptance and establishment of every mandatory safety obligation.
- `covered` mean exactly one result per requested key, matching input and settings, with every required dependency discharged.
- `failed` mean validated refutation of any requested claim or mandatory obligation.

Apply the first matching row within that tier.

| Model condition | Outcome | Run condition |
|---|---|---|
| `failed` | `failure` | Any model fails |
| `base ∧ covered ∧ ∀ p ∈ R, status(p) = proved` | `complete` | Nonempty full inventory, every model complete |
| `base` with remaining obligations open | `partial_safety` | Every model establishes safety, at least one partial |
| Otherwise | `incomplete` | Otherwise |

Missing inventory, malformed evidence and contradictory decisive results are run errors. Preserve established findings and prohibit success.

A refuted temporal claim makes the model fail even when safety is proved. Continue displaying safety. An unknown mandatory safety obligation makes the model incomplete even if independent temporal proofs exist.

A stateful model without temporal requests can complete through its actual safety checks and other applicable obligations. A genuinely stateless model requires its nonempty assumptions to hold. A stateful model with no initial states cannot use this exception (`S/Tr/Model.lean:312–341`, `S/Cli.lean:166–171`).

Filtered runs may report complete individual models. Their run scope is `subset`, their run outcome cannot be `complete`, and they cannot certify the source or corpus.

The future Lean theorem should have this shape, with `requests` derived from the source graph and `Satisfied` indexed by claim kind.

```lean
checkModel g m = true →
  ∃ t, accept g m = .ok t ∧ Mandatory t ∧
    ExactCoverage (requests g m) t ∧
    ∀ p ∈ requests g m, ∃ q,
      TranslatesWithDependencies t p q ∧ Satisfied t q
```

Prove the temporal projection through strengthened `checkElabProps_sound`. Rust reports cannot discharge any premise.

## 5. User-facing results and compatibility

### Text and exits

Print the evidence tier, scope, outcome and unresolved names with reasons. Reserve `model complete` for Lean-backed success. Distinguish expectation matching from claim truth. An expected violation may satisfy a suite while the model fails.

Spock currently prints actual results alongside expectation assessment. Default exits are 0 for matched expectations, 1 for mismatch, 15 for incomplete work and 150 for errors. `--ignore-expect` uses actual outcome exits (`R/spock/src/suite/report.rs:162–207`, `suite/mod.rs:121–140`, `suite/assess.rs:98–112,156–163`). Preserve these contracts.

Keep `pipeline props` at 0 for its strengthened Lean temporal aggregate and 1 otherwise. Preserve `pipeline verdict`'s diagnostic exit convention (`formal/Pipeline/Main.lean:112–122`).

The new ledger command exits 0 only for full Lean-backed completion, 1 for failure, 15 for partial, incomplete or subset results, and 150 for input or execution errors. Engine success cannot turn an incomplete Lean run green.

### Legacy `pipeline props`

PR #127 owns the following compatibility change. Preserve the existing fields, property order and error envelopes. Add an optional top-level `why`. `ok` remains the Lean temporal aggregate.

For ignored fairness, the `ignored` fixture prints:

```json
{"model":"ignored","ok":false,"properties":[{"property":"stays_off","verdict":"not shown"}],"states":1,"why":"fairness not modelled"}
```

For failed machine closure, the `unclosed` fixture prints:

```json
{"model":"unclosed","ok":false,"properties":[{"property":"stays_off","verdict":"not shown"},{"property":"turns_on","verdict":"not shown"}],"states":1,"why":"machine closure not shown"}
```

These are the contracts on #127 (`S/Cli.lean:101–123`, `S/Verify.lean:523–539`, `formal/Pipeline/scripts/temporal.lean:30–43`). A shared blocker suppresses every translated property's `holds`. Retain individual `not modelled: …` diagnostics for translation errors. An unsupported sibling alone leaves supported results available.

The ledger adapter reads `why` before interpreting `not shown`. Ignored fairness and unsupported constraints become `unsupported`. Unproved closure and unsuccessful proof attempts become `unknown`. `not a checked shape` remains `unsupported`.

### Structured ledger

Use an opt-in, versioned report. Example with one request:

```json
{
  "schema": "vrai.property-ledger/1",
  "source": "specs/example.spock",
  "model": "live",
  "bindings": {},
  "scope": "model",
  "accepted": true,
  "safety": "proved",
  "outcome": "partial_safety",
  "engine_outcome": "engine_complete",
  "claims": [{
    "kind": "temporal",
    "name": "State::progress",
    "lean": {
      "status": "unsupported",
      "reason": "fairness_translation",
      "dependencies": {"fairness": "unsupported"}
    },
    "rust": {
      "status": "proved",
      "evidence": "rust_report"
    }
  }]
}
```

Include run provenance, mandatory checks, evidence references and raw outcomes. Omit `engine_outcome` when Rust comparison was not requested.

Spock version 1 reports one actual outcome, `unchecked` and suite metadata. Proof reports include obligation counts, failures, unknowns, assumed constraints and optional liveness evidence (`R/spock_report/src/json.rs:183–234,316–325,752–785`). Require explicit coverage before attributing success. `proved` with zero obligations is possible (`R/spock/tests/suites.rs:134–150`). A first failure leaves other claims unchecked unless independently established.

### Consumers

The direct reader, `ci/elabdiff.py:325–367`, tolerates additive fields. Migrate it with `ci/props_expected.txt:1–88` and `.github/workflows/pipeline.yml:202–205`. Update `formal/Pipeline/README.md:523–540` and `docs/F0019-surface-semantics.md:455–472,877–881`. Recheck native proofs and the axiom list (`P/Proofs/ElabPropsNative.lean:22–39`, `formal/Pipeline/scripts/axioms.lean:278–279`).

Preserving default Spock output avoids breakage in:

- Vrai's differential, counts, determinism, negative fixtures, operator and proof checks (`ci/{elabdiff.py:829–858,counts_spock.py:44–60,determinism.py:85–86,wrong_answers.sh:13–21,diffo/ops/driver.py:50–64,proof_certs.sh:24–37}`).
- The oracle, CLI tests and Wasm parity (`R/spock_oracle/src/{main.rs:698,smt.rs:192–210}`, `R/spock/tests/{golden.rs:39–65,check.rs:197–229,prove.rs:56–59,suites.rs:52–92,check_suite.rs:163–169,branching.rs:17–38,probability.rs:9–29,trace.rs:290–314}`, `R/spock_wasm/workerd/test/reports.test.mjs:83–94`).
- Release checks, benchmarks, redteam, Vitest, npm and site tests (`spock/{.github/scripts/verify_release.py:225–230,bench/run.ts:169,bench/features/verdict.ts:25–29,redteam/common.py:126–146,npm/vitest-spock/src/node/runner.ts:200–243,npm/e2e/run.mjs:106,sites/spock.leostera.dev/test/unreleased.test.ts:252–272}`).

Even additive default fields would change exact golden comparisons. Preserve the documented contract (`spock/docs/migration.md:54–87`).

## 6. CI and inventory

At the original design baseline, the expected file omitted slow models and contained 25 translation failures across 20 rows plus four unsupported shapes (`ci/props_expected.txt:3–88`). The differential iterates expected rows and can miss absent Rust results (`ci/elabdiff.py:325–367`).

A read-only `pipeline trcensus` against exported `5a7939af` graphs found 264 accepted models, including all 83 expected rows, and zero ignored fairness settings. The existing binary came from `24563fb9`, whose Pipeline and Surface translator sources matched the base. No row change is indicated by the fairness guard. Census does not check closure (`S/Tr/Census.lean:45–56`). Verify remaining verdict changes with the post-#127 differential at `.github/workflows/pipeline.yml:202–205` before updating expectations.

1. Enumerate corpus paths independently using the workflow's `specs` and `examples` selection (`.github/workflows/pipeline.yml:104–113`). Require one graph or explicit failure per entry. Graph splitting and census currently skip errors (`ci/elabdiff.py:184–197`, `S/Tr/Census.lean:30–46`).
2. Reconcile effective source requests, pre-limit laws, rewritten Rust models and Lean inventory. The exporter reads rewritten model names while `graphModels` reads parser items (`R/spock_types/examples/ast_dump.rs:62–99`, `S/Tr/Reading.lean:37–43`).
3. Store one model record, including zero-request models, and one expected record per key with status, stable reason and search policy. Slow exclusions require explicit `unchecked` records. Attempted timeouts become `unknown`.
4. Require exact identity equality between inventory, expectations and observations. Fail on duplicates, missing graphs, missing required Rust reports, stale rows, unexpected status changes or conflicting decisive answers. Compare actual Rust outcomes with `--ignore-expect --no-cache`. Unvalidated contradictions still fail the differential pending investigation.

CI success means complete accounting and agreement with reviewed expectations across both tiers. Reviewed partial results may pass this regression check. Print unresolved counts and both outcomes separately. A subset cannot certify full accounting.

### Pinned redb and raft-rs requests ([#191](https://github.com/vrai-lang/vrai/issues/191))

The pinned property inventory workflow reads the C8 and C9 models and revisions
from `docs/review/items.toml`. It expands known historical abbreviations
to full SHAs. Use full SHAs for new pins. The workflow builds the locked
Spock CLI at `57e2bbf3`, which accepts the legacy effect syntax, and exports
each bound model with `--ir-json`. Each inherited invariant counts once per
model. A refinement counts once under its target file, after matching its
generated initial and step properties. Unmatched properties or fairness fail
the check. The current five models yield eleven requests. The three redb
models each inherit one refinement. Each of the two raft-rs models contributes
three invariants and one refinement. Export alone leaves both Lean and Rust
omitted.

With the workflow's `legacy`, `C8` and `C9` checkouts, use the `write` recipe
in `ci/experimental/pinned-requests/justfile` to regenerate the testbed section
of `ci/props_expected.txt` and the headline snapshot in `ci/props_inventory.txt`.
Review both diffs. The `control` recipe checks both files, deletes an inherited
invariant in scratch, updates the counts, and requires the check to reject
that exact omission. Regeneration must then restore both files byte for byte.
The existing base comparison still requires explanations for losses.

### Temporal inventory on pull requests ([#175](https://github.com/vrai-lang/vrai/issues/175))

The property inventory workflow runs `just temporal-inventory` with the release
dumpers from `spock-bins`. It enumerates `spock/specs` and `spock/examples`,
checks inherited source requests against Rust lowering, and matches every model
to `ci/props_expected.txt`. A lowering refusal needs a matching reason and a
source model with no possible temporal requests. The check rejects missing,
duplicate or stale entries in `ci/temporal_inventory.txt`. Run
`just temporal-inventory-controls` to exercise the failure cases. After reviewing
a corpus or ledger change, use `just temporal-inventory-write` and inspect the diff.

The first snapshot covers 294 models across 166 files. Of 155 explicit C2
requests, 106 have policy `run`, 25 have `slow` and 24 have `blocked`.
Another 60 predicates come from C3 refinements (37 initial-state checks and
23 fairness checks). Each carries its parent's disposition outside the temporal
comparison. Only the exact generated names and multiplicities qualify.

The snapshot records the operator tree and branch bounds, omitting predicate
bodies and domains. Both result columns come from the reviewed ledger. This
check performs no search and establishes no new verdicts.

### Experimental search for [#176](https://github.com/vrai-lang/vrai/issues/176)

The issue counts 25 explicit requests with policy `slow` (12 models). The 22
constrained models mentioned in the issue add 24 requests with policy
`blocked`. Both sets were already present in the original ledger at
`7c84579e`. The four Rust omissions in the `run` group are outside this cohort.

Dispatch the property inventory workflow with `temporal_search` enabled.
It runs `just experimental-temporal-search-controls` and
`just experimental-temporal-search temporal-search`. The artifact includes
one raw report per model, the source tree and binary identities, and
`results.txt` with one row per request. Each run checks the inventory first.
The runner preserves constraints, bindings and fairness. It ignores `expect`
and disables the cache. It uses two workers, a 5G memory limit and a five
million distinct state limit checked at frontier boundaries. Each invocation
has 120 seconds. An incomplete search cannot establish a property.

The results describe this experiment. They leave the default differential
and its reviewed expectations unchanged. In the report, `holds` and
`violated` refer to the evidence listed in that row. An `unsupported` reason
describes the limit of the procedure. A budget stop alone remains unknown
under §2. None of these results is a Lean theorem.

* A completed explicit search needs a positive state count and no unchecked
  requests. For the three large EWD998 models, `spock prove` instead checks
  the supplied F0017 rankings. Require all obligations proved, a certificate
  naming `State::liveness`, the original constraint as the only assumption,
  and agreement on enabledness.
* For `replicated_log`, replay every edge of each reported lasso including
  its closing edge. Check the initial state, log length and node offsets,
  each possible write or execution with optional prefix reduction, and the
  absence of a fully executed state throughout the loop. For each weakly
  fair action the loop must disable it somewhere or take a changing step
  of that action. Enabledness is evaluated before the state constraint.
* Two large searches also get the following source arguments. These rely
  on a human reading of the pinned model semantics. The controls in
  `ci/temporal_cases.py` check the finite cases and the counterexample
  schedule. They do not prove that the reductions preserve the source.
  A changed source digest requires renewed review.

#### Asynchronous Byzantine agreement, four processes

A process can only advance from an initial value to Byzantine or through
echo, ready and accept. Each changing step advances a location or increases
a bounded message count. Thus every infinite behavior has a constant suffix.
Weak fairness of `correct_step` implies that no changing correct step is
enabled there. In particular each process has received at least as many
echoes and readies as honest processes have sent.

With all zeros, before the first honest send each process can receive at
most one Byzantine echo and one Byzantine ready. Neither reaches the guard
of three echoes or two readies, so the first send and acceptance are
impossible (`unforg_ltl`). With all ones, at least three non-Byzantine
processes must echo by the constant suffix. That forces three readies and
then acceptance (`corr_ltl`). From any initial distribution, acceptance
requires at least two honest readies among the three received. Those two
enable every remaining correct process to echo and send ready by the
suffix, forcing every correct process to accept (`agreement_ltl`).
`aba_terminals` checks the progress implications over an overapproximation
of terminal location multisets. It counts sent messages from the locations
that have passed the corresponding send.

#### Reachability, graph 7

The only initial vertex is 1. Until `done`, each vertex enters the frontier
at most once. An exploration removes one vertex and creates a finite batch
of successors outside `explored`. Each processing step removes one member
of that batch before another exploration can start. No removed vertex can
be rediscovered. Thus only finitely many changing steps precede completion.
While work remains and `done` is false, initial checking, exploration or
successor processing enables a changing step. Weak fairness of `next` rules
out waiting forever there. This proves `termination` for every order.

For `live`, check 1 and explore in order
`1, 35, 3, 34, 9, 49, 22, 4, 18, 21`, processing every new successor
between explorations. No batch discovers 50. Vertex 21 has no successors,
so `done` becomes true. The predecessor steps build a path from 1 ending
at 21. Only the terminal self-loop remains, which satisfies weak fairness.
The path never ends at the required vertex 50, so the eventual permanent
counterexample predicate fails. An attempted jump straight from 1 to 21
fails the frontier check.

## 7. Split of work

**PR #127 (acceptance).** Land one-pass acceptance and typing (`S/Tr/Accept.lean:24–36,53–60` on #127), plus:

- Strengthen `propsOn`, `propsOn_sound`, `ElabProps` and `checkElabProps_sound` with temporal coverage and translated fairness.
- Share the fairness, constraint, initial-condition (`checkGlobalC`), coverage and closure prerequisites with `propsLine`. A failed invariant makes the aggregate `ok` false with `why` "safety not shown" but does not suppress an individual `holds`, since `checkPropIn_sound` needs only reachable-state coverage. Own the legacy JSON changes above.
- Verify supported, mixed, ignored-fairness, closure-failure, unproved, safety-only, fairness-only and unsafe fixtures (`formal/Pipeline/scripts/temporal.lean:33–43` on #127). Refresh affected review statements.

**Property inventory PR.** Start after #127 and the CI evidence work land. Own inventory, law provenance, census and exporter coverage, expected records, differential and existing workflow invocation. Test deletion of each required input, duplicates, mixed requests, empty models and slow models. Inventory all kinds and mark work outside the temporal comparison explicitly.

**Later.** Implement the full typed ledger, model theorem, tiered CLI, Rust evidence adapter, replay validators and additional operator semantics.

## 8. Decisions

Accepted by Josh on 2026-12-12.

1. **Legacy `ok`.** `pipeline props` keeps `ok` as the strengthened temporal aggregate. Model-wide completion is the separate ledger outcome `complete`.
2. **Exit compatibility.** Strict exits belong to a new ledger command. Existing spock suite exits and `pipeline` diagnostic exits are unchanged.
3. **Partial safety.** The ledger command exits 15 for partial safety, never 0.
4. **CI expectations.** A corpus model may pass with a reviewed partial result. CI fails on missing accounting, regressions and disagreements, and shows semantic completion separately.
5. **Refutation threshold.** An engine-reported violation becomes `refuted` only after it replays against the same model and settings. Until then it is `unknown`, with the original violation shown prominently.

Accepted by Josh on 2026-12-13.

6. **Reusable function proofs.** Give each requested function summary
   its own ledger entry under the model, following
   [F0026](F0026-contracts.md#4-one-ladder-in-f0023). Record the resolved
   function instance and bindings, input domain, assumptions, precondition,
   postcondition, source graph digest, effective settings, evaluation mode,
   checker revision, proof evidence and dependency keys. Link each caller
   duty to its enclosing instance and call site. Record dependencies on
   callees, including calls inside predicates.

   Require a matching Lean proof for every summary a modular proof uses.
   A missing, stale or refused callee proof entry blocks every claim that
   depends on it, directly or transitively. Reject circular discharge.
   Record a dependent check blocked before it runs as `unchecked`, with
   the unavailable prerequisite identified. Preserve independent results
   and the existing rules for missing or malformed evidence.

   This decision adds no implemented request kind, changes no existing
   ledger row or claim, and leaves standalone checking experimental.
   The function-summary pilot follows the contracts work and the bounded
   source-fragment proofs.

## Shortcuts

Deliberately deferred work. Each one has an open [`shortcut`](https://github.com/vrai-lang/vrai/issues?q=label%3Ashortcut) issue that says what was skipped, why, the risk and what closes it.

- [#259](https://github.com/vrai-lang/vrai/issues/259) awaits human review of C8. At testbed `890601b`, `cert_noevict`, `cert5` and `cert_strict` each inherit one refinement from `cert`. The full protocol excerpt supplies the inheritance chain. Only the three entry declarations count as models. The recorded certificate runs are separate evidence.
