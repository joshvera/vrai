# Proof roadmap after the headline claim review

Proposed 2026-12-12, against main `b6941261`.

Start the proof work now with small counterexamples and precise statements.
Give it the next available sustained Lean implementation capacity after the
current contracts proofs. Do not wait for the engine experiments to succeed.

The first milestone is one independently defined source fragment for which
we can establish translation completeness, semantic preservation and the
connection to an actual checker result. Expand from there.

## 1. What the review raised

Three general proof objectives emerged from reviewing C1 and C4.

- [#248](https://github.com/vrai-lang/vrai/issues/248) Translation completeness. Every valid input within independently specified bounds translates, including its requested properties and fairness conditions.
- [#249](https://github.com/vrai-lang/vrai/issues/249) Semantic preservation. Relate independently specified source behavior to the typed model and IR, including errors and both directions of verdict transfer.
- [#273](https://github.com/vrai-lang/vrai/issues/273) Released-binary verdicts. Establish what connects an answer from the distributed executable to the source-level guarantee.

The review also identified concrete gaps and a separate case-study decision.

- [#255](https://github.com/vrai-lang/vrai/issues/255) Support weak and strong fairness with a `changes:` view, including its effect on enabledness.
- [#163](https://github.com/vrai-lang/vrai/issues/163) Establish machine closure under constraints and distinguish unreachable property antecedents.
- [#259](https://github.com/vrai-lang/vrai/issues/259) Reconcile the historical C8 review pins with the corrected redb store and the narrower certified configurations.

Two existing workstreams affect the eventual scope.

- [#158](https://github.com/vrai-lang/vrai/issues/158) Extend the Lean checker and translator to the selected 0.16 language features.
- [#40](https://github.com/vrai-lang/vrai/issues/40) Consider making proved lowering the production front end. This remains an architectural option.

The first three objectives are the main proof program. The remaining issues
should have their own acceptance tests and schedules.

## 2. Starting evidence and dependency order

The [translation inventory](../../research/translation-gaps/README.md)
merged in #271 establishes the current baseline.

| Observation | Result |
|---|---:|
| Lean-accepted transition systems | 264/264 |
| Unsupported temporal requests | 41/151 across 33 models |
| Passing proved lowering checks | 188/264 |
| Exploratory lowering matches without a passing proved check | 45 |
| Successful exploratory normalizations among eight failed proved comparisons | 6 |

These are observations on a pinned corpus. They establish neither general
translation completeness nor source preservation.

### First, define the source fragment

Write down the valid syntax, typing rules, resource bounds and operational
meaning independently of translator success. Start with finite state,
initialization, guarded actions, ordered pattern matching, checked arithmetic,
state constraints and one invariant.

Include a disabled action, an evaluation error, an invalid initial state,
a deadlock and a genuine invariant violation. Preserve the distinction
between a false guard and an error.

[F0019](../F0019-surface-semantics.md#translation-proof-commitments)
records the two commitments. The existing `accept_iff` assumes successful
translation and cannot discharge completeness.

### Then pursue two proofs in parallel

1. **Completeness (#248).** From independent validity and bounds, construct
   a well-typed translation and account for every request. Expand one
   construct family at a time.
2. **Preservation (#249).** Prove agreement on initial states, steps,
   constraints, evaluation failures and property outcomes. Establish which
   simulations suffice for safety and which additional direction permits
   counterexample transfer.

Extend [F0020](../F0020-lowering-validation.md) alongside this work.
A successful lowering check currently transfers IR safety to typed safety
conditionally. It does not establish IR safety or validate a Rust violation.

### Then connect one actual answer to the proofs

Begin the design of #273 immediately. Establish its first executable
milestone once the fragment and its proof obligations are stable.

Use the existing [witness replay](../witness-replay.md) work for negative
answers. For positive answers, investigate an external check of initial
coverage, successor closure and the requested predicates against the exact
exported IR.

Bind the evidence to the source graph, settings, property identity, binary
and report. Exercise altered inputs, stale caches, incomplete exploration
and incorrect reports. Keep validation outside ordinary search.

Record separately what remains trusted in parsing, export, compilation,
execution, optimization and reporting. A validated invocation establishes
a narrower result than correctness of every released binary invocation.

## 3. When to do the work

**Now.** Finish the temporal-gap and lowering-six fixture investigations.
Reconcile their results against #271. Select one missing normalization rule
and one recurring temporal construct. Draft the independent source fragment
and the end-to-end evidence requirements.

**After the current F0026 proofs.** The byte-enumeration proof landed in
#267. Finish its aggregation follow-up, then give the first sustained Lean
slot to the selected lowering lemma and the source-fragment definitions.
Start the completeness and preservation proofs as their shared definitions
stabilize.

**After the factored experiments.** Use the available engine capacity for
#273. Preserve exact explicit search as the reference. A successful
factored experiment adds an implementation requiring separate evidence.
A failed experiment leaves the proof roadmap unchanged.

**Next.** Address #255 and #163 before broadening temporal guarantees.
Treat fairness translation, machine closure and antecedent reachability
as separate obligations. Failure to establish closure is inconclusive.

**Later.** Resume #158 against a pinned integration branch. Establish exact
CLI defaults, raw AST coverage and explicit release exclusions first.
Then add patterns, guards, closures and subsequent feature families in
dependency order. Keep floating point a separate decision. F0016's TLC
certificate checks remain independent differential evidence.

## 4. Reviewable work packages

Sizes estimate focused engineering days for one implementation, including
ordinary review corrections. General theorem completion remains unestimated.

| Work package | Routing | Size | Acceptance |
|---|---|---:|---|
| Temporal and lowering fixtures | Research fixtures, high | 1–2 each | Minimized pairs, negative controls and reconciled identities |
| Source fragment and binary guarantee | Design, medium | 1–2 | Independent validity definition, trust inventory and explicit exclusions |
| First proved normalization | Lean, high | 2–4 | Previously rejected equivalent pair passes, inequivalent neighbor fails |
| First temporal family | Lean, high | 3–5 | Translation and semantic tests on positive and breaking cases |
| Fragment completeness | Lean, high | 5–10 | Constructive translation result without assuming translation succeeds |
| Fragment preservation | Lean, high | 5–10 | Initialization and step correspondence, including error behavior |
| Fairness views and non-vacuity | Lean, high | 3–7 each | Distinguishing models for enabledness, closure and unreachable triggers |
| Binary evidence binding | CI and harness, medium | 2–4 | Altered, stale and missing evidence rejected |
| First positive-result validation | Engine and Lean, high | 5–10 | External closure check on a real result with failing mutations |

Keep the two proof branches independent after their shared definitions land.
Give each a separate reviewer and a specific theorem or observable result.

Use the Mac for focused module checks, small Rust tests and fixture reduction.
Use free GitHub-hosted runners for `lean-full`, generated-input checks,
axiom audits and full differentials. Inspect the actual jobs and tested SHA.
A passing required check alone does not establish that those jobs ran.

## 5. Stop and park rules

- Reject a completeness proof whose validity premise assumes translator success.
- Reject preservation defined by comparing the translator with itself.
- Stop on missing properties, ignored fairness, hidden evaluation errors,
  weakened assertions, new trusted axioms or unexplained corpus losses.
- If a first theorem exceeds its estimate, publish the smallest unresolved
  lemma and counterexample before expanding the fragment.
- Keep new checks experimental until a breaking model and clean full-corpus
  CI establish the release prerequisites.
- Stop any approach that slows ordinary Rust search. Keep #40 parked unless
  distribution and performance evidence justify changing the front end.
- Keep redb step 5 deferred. No certificate emission or C8 expansion is
  required for the general proof program.

Follow the [review guide](../review/review-guide.md). Record deliberate
deferrals as linked shortcuts in the affected design.

## 6. Claim wording and decisions for Josh

| Claim | Decision boundary |
|---|---|
| C1 | Preserve the selected-model safety claim. Extending it to arbitrary binary verdicts requires #273 evidence and explicit trust assumptions. |
| C2 and C3 | Revisit the wording when the supported fairness, constraint or non-vacuity conditions change. |
| C4 | Preserve the typed translator as the current formal meaning. State any independently proved completeness or preservation result with its exact fragment and bounds. |
| C5 | Preserve conditional safety transfer. Stronger equivalence or counterexample transfer requires its own theorem and review. |
| C8 | Keep the historical pins and current narrow wording pending #259. Corrected evidence covers three configurations. Eviction-enabled reordering remains excluded. |

Josh decided on 2026-12-13 to adopt the bounded first fragment in
[proof-fragment.md](proof-fragment.md), widening it one construct at a time
with proof cases for each. For #273, record the residual trust explicitly
for each invocation and discharge the trusted links one by one. Fold the 0.16
release scope into the 0.17 integration using freeze-and-exclude. Redb step 5
remains deferred. Any incompatible semantic correction still needs a decision.

On 2026-12-13 Josh decided that reusable function proofs get their own [F0023 ledger entries](../F0023-property-ledger.md#8-decisions). Missing, stale or refused callee proofs block dependent claims. The pilot follows the contracts work and the bounded source-fragment proofs.

No milestone automatically changes a headline claim. Update the reading
packet and follow [REVIEW.md](../../REVIEW.md) when a reviewed statement,
its sources or its wording changes. Only a human reviewer signs it.
