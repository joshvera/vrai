# Bringing upstream Spock 0.17 into Vrai

Proposed 2026-12-12.

Start the integration now. Give it the next engine slot after the current
factored experiments. Land a limited, verified 0.17 release before starting
arm S or committing the new translation proofs to a particular parser AST.

Keep the proof program moving on definitions and fixtures in parallel.
Full coverage of the new language can follow the integration.

## 1. Start fresh

Vrai currently vendors Spock 0.15.0. The proposed upstream target is
[leostera/spock at 53d7304](https://github.com/leostera/spock/commit/53d7304).

The 0.16 draft [#131](https://github.com/joshvera/vrai/pull/131) was
parked on December 12 at `1c62661`, 157 commits behind main with failing
checks. Reviving it would require reconciling two rounds of upstream
changes and much of Vrai's recent development at once.

Create `integration/upstream-017` from a pinned current main. Use #131
and the subsequent `d51c6c10` integration work as references for conflict
resolutions, regression cases and known gaps. Recover useful changes
individually. Close the old draft once its useful work is accounted for.

## 2. When to land it

**Now, in parallel.** Inventory the upstream changes, prepare the
compatibility fixtures and establish the performance baselines.
Continue the independent source-fragment design, temporal and lowering
fixtures, and proof work that does not depend on the concrete AST.

**Finish the current experiments.** Let factored-spike and factored-step0
finish against their pinned 0.15 inputs. Preserve the results and exact
reference measurements. Keep one writer on the engine during integration.
Port any retained experimental implementation separately.

**Settle contracts.** The F0026 byte proof landed in #267. Review the
aggregation follow-up and include it in the integration base if accepted.
Repeat the contract regressions and proofs against the integrated
implementation.

**Then integrate 0.17.** Pause arm S and changes to the parser, lowering,
IR and exporters outside the integration. Hold the representation-dependent
parts of #248 and #249 until the new interfaces stabilize.

**After landing.** Resume those proofs against the new interfaces.
Repeat step 0 against the integrated exact engine before deciding whether
arm S is worthwhile. Keep the 0.15 measurements for comparison.

This advances the integration prerequisite of #158 in the
[proof roadmap](proof-roadmap.md). The broader language expansion keeps
its place behind the first source-fragment proofs.

## 3. Merge procedure

1. Resolve and record the full upstream SHA, version, toolchain and lockfile.
   Inventory the changes through 0.16 and 0.17, including `spock test`,
   its inputs, dependencies, outputs and exit behavior.
2. Verify the common upstream ancestor. The current performance reference
   is `e8cf7034b34d8b755793f15f5ba43c8313d893c9`. Compare both upstream
   and Vrai against that ancestor before merging into `spock/`.
3. Preserve Vrai's effects, handler checks, trait resolution and laws,
   contracts, generated-name hygiene and import behavior. Audit their
   interaction with new patterns, closures, generics and method lookup.
   Preserve checked arithmetic, evaluation order and failure behavior.
4. Reconcile the CLI, suite runner, cache identities, trace formats,
   test generation, workspace dependencies and toolchain. Update the
   vendoring record and notices.
5. Repair the raw syntax, source graph and IR exporters together with
   their Lean decoders. Include the exporter copied into the crate by CI.
   Update the grammar, oracle inputs and generated proof artifacts.
6. Integrate the release restrictions and run the complete gates.
   Incorporate any intervening main changes and repeat the affected
   checks on the final candidate SHA.

Every Rust rewrite that decides acceptance gets an independent Lean
implementation. Preserve the original source graph so Lean can check
the rewrite, including binding, type resolution and evaluation order.
A Rust-produced desugaring alone cannot establish source agreement.

## 4. What the first release supports

Preserve the existing verified language, including its predicate closures
in the new canonical spelling. Require exact explicit exploration by
default. Keep cone-of-influence reduction (COI) and partial-order
reduction (POR) opt-in pending a separate decision.

Build a feature inventory from upstream tests, examples and negative
cases. Record stable identities, Rust acceptance, Lean acceptance,
requested properties, unsupported settings, verdicts and IR comparisons.

The earlier 0.16 investigation found 20 refusals among 22 extracted
Rust-accepted cases. Reproduce that sample and extend it to 0.17.
It is separate from the [existing corpus](../../research/translation-gaps/README.md),
where Lean accepted 264 of 264 transition systems but 41 of 151 temporal
requests remained unsupported.

Resolve or explicitly refuse the known problematic cases before release.

- Action match guards must be checked and respected in source order.
- Ghost fields require an independent non-interference check.
- Generic declarations must be checked even when unused.
- Predicate closures must respect pattern arity and return annotations.
- Fairness with a `changes:` view must retain its meaning or report the
  unsupported temporal request explicitly (#255).

Apply exclusions before a verdict across imports, suites, alternate
backends and other source-loading commands. Use resolved declarations
so existing user-defined names remain usable. Keep unrestricted upstream
behavior available in a separate development build for comparisons.

### Subsequent Lean coverage

| Order | Features | Rough elapsed time |
|---|---|---:|
| 1 | Struct patterns, guards, pattern closures, `Result`, then `?` | 4–8 working days |
| 2 | Relations, ghost restrictions, characters and strings | 5–10 working days |
| 3 | First-class functions, generic functions, higher-order methods and fairness views | 7–14 working days |
| 4 | Floating point, starting with exact `f8` semantics | 2–5+ weeks separately |

Plan on four to eight weeks for broad non-floating-point coverage,
including review. Re-estimate after the 0.17 inventory.

## 5. Work packages

Sizes are focused engineering days. Parallel work assumes separate file
ownership and a single integration owner.

| Package | Routing | Days | Depends on |
|---|---|---:|---|
| Upstream inventory and merge | Engine, high | 2–4 | Engine slot |
| Compatibility and breaking fixtures | Fixtures, high | 1–3 | Pinned inputs |
| Exact defaults and fork behavior | Engine, high | 2–4 | Initial merge |
| Exporters, syntax and Lean compatibility | Lean, high | 3–6 | Stable AST |
| Release exclusions | Engine, high | 1–3 | Feature inventory and frontend |
| CI, differential and performance gates | CI and harness, medium | 2–3 | Pinned inputs, then candidate |
| Upgrade guide and support matrix | Documentation, medium | 1–2 | Release decisions |

Budget roughly one to two working weeks for the limited candidate,
subject to the upstream inventory and integration failures.

Use the Mac for conflict resolution, focused builds, fixture reduction
and small Lean checks. Use free GitHub-hosted runners for full Rust and
Lean builds, oracle runs, TLC, corpus comparisons and performance jobs.

## 6. Landing gates

- Preserve the existing corpus by identity, including expected failures,
  unsupported requests, empty initialization and NV0 regressions.
- For each admitted feature, demonstrate a passing example, a genuine
  violation and an invalid input. Compare underlying verdicts separately
  from expectation grading. Check pointwise IR agreement where applicable.
- Compare ordinary invocation with explicit exact search on distinguishing
  cases. Check states, generated states, depth and verdicts across the
  default backend, VM and suite runner. Exercise reductions separately.
- Run Gate, the full Lean build, generated proofs, `Pipeline.Proofs.Big`,
  the axiom audit, the complete pipeline differential and the
  [F0016 TLC checks](../F0016-tlc-certificates.md).
- Require independent review of the integrated candidate. Allow no new
  trusted axioms, silent exclusions or unexplained changes in verdicts.

Update the [performance reference](../../.github/workflows/spock-perf.yml)
to the exact upstream revision being integrated. Compare both builds with
equivalent exploration settings and workloads. Retain a separate comparison
against Vrai 0.15 to identify regressions inherited from upstream.

Keep the 14-model corpus, one and four workers, alternating builds on one
runner and medians of three runs. Preserve the existing limits of 15% and
0.25 seconds per case, 10% and 16 MB for peak memory, and 5% geometric
mean slowdown. Investigate repeatable slowdowns even below those limits.
Use a quiet Mac window to resolve noisy measurements.

If the limited candidate cannot preserve existing behavior within two
weeks, identify the blocking upstream changes and reconsider the scope.
Resume blocked proof work on a pinned 0.15 interface if necessary.
Do not relax the correctness or performance gates to meet the estimate.

## 7. Decisions for Josh

| Decision | Recommendation |
|---|---|
| COI and POR | Keep exact search as the default. Offer reductions explicitly. |
| Release surface | Ship verified existing features first. Admit further 0.16 and 0.17 features individually after evidence. |
| `spock test` | Inspect upstream semantics before enabling it. Preserve `check` expectation grading and `generate` for test generation. Document distinct purposes and migration behavior. |
| CLI compatibility | Preserve existing scripts and machine-readable results where possible. Approve incompatible changes explicitly. |
| Scope and timing | Approve the limited integration ahead of arm S and AST-dependent proofs. Keep floating point separate. |

**Decisions: defaults taken per Josh 2026-12-13 01:12Z.** Josh asked to run
this plan. Each decision above takes its recommendation. Stage 1 starts now
as a read-only inventory and diff against `53d7304` (procedure steps 1 and
2). Engine integration waits for factored-spike, step 0 and the contracts
follow-up, as section 2 says.

Vrai currently rejects `spock test` and directs users to `spock check`.
Any change to that behavior needs explicit CLI and exit-status tests.
Reconcile it with the existing
[test generation design](../../spock/docs/rfds/RFD0016-test-generation.md).

The upstream version alone changes no reviewed guarantee. Keep the
translation, lowering and released-binary limitations explicit.
Follow [REVIEW.md](../../REVIEW.md) for affected statements and evidence.
Only a human reviewer signs a claim.
