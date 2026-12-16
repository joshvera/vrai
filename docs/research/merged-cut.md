# Merged cut: e820678..22d2153

## Verdict

Keep the constrained-safety correction, effect-checking repairs, symmetry oracle and alias theorem.  
Cut historical research artifacts, machine-specific replay infrastructure and redundant experimental interfaces.  
The biggest correctness concern is CI accepting stale or overwritten evidence. The biggest performance concern is unconditional work added to Rust lowering.  
Freeze additional experimental features until the existing ones demonstrate their value against the documented language semantics.

## Scope and evidence

Reviewed all 48 first-parent changes between `e820678ab84490817c1c2cb0f92d60f94db8b0dd` and `22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d`. Confirmed the merge base and local `origin/main`. Read the previous theater-design report first.

The range contains **396 changed files, 37,254 additions and 1,402 deletions**. Research directories account for 275 files and 25,914 additions, approximately 70% of all added lines.

GitHub was unreachable through `gh run list` and `gh run view`. Actual CI wall-time changes, runner-minute changes and Rust performance deltas are **unmeasured**. Historical timings below are attributed to their recorded sources. No Rust or Lean builds ran. I tested selected Python checks in memory against the reviewed Git objects.

## Removal rule

**Remove (a)** means dead, duplicate or superseded. Delete it once its
replacement covers any remaining obligation. Keep unique regression cases,
historical references and signed evidence.

**Remove (b)** means the benefit is unproven. Before removing it from main,
add an entry to the [removal ledger](removed.md) and publish the archive
tag named there. Record the hypothesis and the cheapest experiment that
would justify bringing it back.

A (b) item returns only when its experiment meets the recorded threshold.
Restore the smallest useful part. Existing correctness and performance
requirements still apply.

Neither class permits dropping a required check before its replacement
works. In particular, preserve replay controls, conservative CI coverage
and every symmetry comparison.

## In-flight rule

Nothing is cut out from under a running or queued lane, an open PR, or a
decided plan. The cut table describes the reviewed snapshot. Later decisions
take precedence.

- **Apply now** means the recommendation is compatible with current work.
  The removal rule still applies.
- **Apply after X lands** means X owns the affected boundary. Recheck the
  recommendation against the landed result before acting.
- **Drop** means another change or decision already addresses the proposal.
  Do not open a competing implementation.

A paused experiment keeps its checkpoint and required inputs. A dropped
workstream gets no new implementation work through this cut. If a dependency
is closed without landing, reassess the affected rows before proceeding.

The current ordering puts arm S before the 0.17 engine integration.
The factored spike is closed with its measurements retained. BDD work,
temporal calls and the function-summary pilot remain deferred.

Refresh this column against current branches, open PRs and decisions before
starting a removal. Preserve unique regression coverage and reviewed claims
throughout.

## Cut table

Paths and line numbers refer to `22d2153`. Research results are historical observations unless explicitly identified as fresh probes.

### Rust engine, frontend and verification

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal | In-flight |
|---|---|---|---|---|---|
| Generic and imported trait effect checks | #70 | **Keep** | Previously bypassed Vrai's full checks. Generic, imported and per-key handlers need the same guarantees. | Preserve the semantic repair. | #128 merged. Restrict F0014 checks to explicitly declared effects. **Drop: effect-optin already changes it** |
| Unconditional operation return-type map | #70 | **Remove (a)**. No consumer when the operation-site list is empty. | `spock_types/src/lower.rs:285-297` collects every action's return type before iterating operation sites, even when there are none. Added work on ordinary loads. Cost unmeasured. | Collect return types alongside actual sites, or skip the map when sites are empty. | effect-optin changes lowering and operation selection. Recheck empty-site work before 0.17 integration. **Apply after effect-optin lands** |
| Repeated handler and reachability analysis | #70 | **Slim** | `effects/typed.rs:22,252,507,948,1139`. Three handler scans, two `Check::new` constructions and repeated reachability traversal. | Share computed handler information and reached actions. Preserve distinct checks. | effect-optin changes typed checks and handler eligibility. Share analysis against the narrowed rules. **Apply after effect-optin lands** |
| Implementation-name scanning and read-set construction | #70 | **Slim** | `lower.rs:303-332` clones reads and scans program types even for ordinary programs with empty implementation sets. | Borrow existing reads when no new ones exist. Skip empty implementation lookup. | effect-optin changes lowering and resolved effects. Preserve plain-trait compatibility. **Apply after effect-optin lands** |
| Generic effect operation marking and commit instrumentation | #70 | **Keep** | `spock_engine/src/compile.rs:1448` can emit additional runtime commit accounting for newly marked operations. No applicable benchmark delta available. | Retain checks where obligations remain. Measure generic/imported workloads before additional instrumentation. | Plain traits lose extra operation marks. Explicit effects retain commit obligations. **Drop: effect-optin already changes it** |
| SMT committed-operation erasure | #70 | **Keep** | `spock_smt/src/commit.rs:21`, `symbolic.rs:83`. Restores optimization eligibility after operation marking. Commit records previous symbolic timeouts. | Keep the shared implementation. Avoid expanding the erasure condition without proof. | effect-optin updates SMT regression cases. #282 preserves checked semantics. Keep existing erasure conditions. **Apply now** |
| Trait compatibility changes | #70 | **Keep** | Helpers, property reads, per-key fields and concrete method selection close inconsistencies between frontend paths. Abstract lowering now refuses ambiguous bindings. | Keep compatibility cases together with their negative tests. | #128 and effect-optin distinguish plain traits from explicit effects. #282 carries both forward. **Apply after effect-optin lands** |
| Generic/imported twin generator | #70 | **Slim** | `effects/cases.rs:108-153`. Actual inventory is 136 files, 272 generated twins. Compares acceptance against another execution of the same implementation, with four exceptions. | Read expected acceptance from the existing pinned verdicts and retain explicit exception identities. | effect-optin changes generated declarations and expected differences. Reconcile the new exception identities first. **Apply after effect-optin lands** |
| `SPOCK_TWINS` diagnostic switch | #70 | **Remove (a)**. No repository caller. The test already reports mismatches. | Repository grep found only its explanatory comment and conditional in `effects/cases.rs:106,126`. | Print mismatches in test failures. | effect-optin edits the same test generator. **Apply after effect-optin lands** |
| Trait diagnostic wording and verdict churn | #70 | **Slim** | The only production edit under `spock_engine/src` changes “interface” to “trait” in `trace.rs:863`. The verdict fixture changes 256 lines. | Keep consistent terminology. Stop treating incidental prose as the entire semantic contract. | #128 and effect-optin change declaration spelling and expected diagnostics. Preserve migration diagnostics. **Apply after effect-optin lands** |
| F0014 performance warning | #70 | **Remove (a)**. Superseded by the actual eligibility rule in `Program::has_unreduced_hooks`. | `docs/F0014-effects-and-certificates.md:294` says generic/imported traits lose COI, SROA and POR via `has_unreduced_hooks`. `spock_ir/src/lib.rs:1119` expressly excludes operation marks from that condition. | Delete the blanket statement. Document actual eligibility and measured exceptions. | effect-optin revises F0014 but retains the blanket warning at the inspected head. **Apply after effect-optin lands** |
| Contract feasibility flag and model triples | #251 | **Slim** | `--experimental-contract-feasibility` introduces a separate loading path, AST clone, evaluation fragment and model selection. Outside generated test strings, only four tracked `.spock` fixtures declare contracts. | Keep a single experimental contract entry point with explicit modes. | #282 preserves contract CLI behavior and model selection. Consolidate against the integrated CLI. **Apply after 0.17 integration lands** |
| Contract provider flag | #262 | **Slim** | `--experimental-contract-provider` requires the feasibility flag. The provider already establishes nonempty admission on a successful full run. | One experimental mode selector, preserving admission-only checking where independently useful. | #282 reconciles CLI options and contract verdicts. Preserve admission-only checking during integration. **Apply after 0.17 integration lands** |
| `--contract-limit` | #251, #262 | **Remove (b)** | Only test callers found. Domain is fixed at 256 bytes. Partial checking deliberately produces `unknown`, including with a witness. | Retain bounded enumeration internally for regression controls. Remove the public CLI knob. | effect-optin edits contract tests. #282 preserves contract regressions and CLI behavior. **Apply after 0.17 integration lands** |
| Separate Rust contract interpreter | #251, #262 | **Slim** | `spock/src/contracts.rs`, 263 lines. Separate semantics for arithmetic, short-circuiting, constants and unsupported expressions. No ordinary state-search caller. | Freeze its supported fragment. Require differential evidence before adding operations. | #282 preserves contract semantics. Freeze expansion and retain differential coverage. **Apply now** |
| Contract-specific Rust and Surface model resolution | #251 | **Slim** | `spock_types/src/lib.rs:216-278` clones and modifies an inventory AST. Surface independently constructs a child model and resolves bindings. Two opportunities for selection drift. | Reuse the existing concrete-model inventory where semantics permit. Preserve independent Lean acceptance. | effect-optin changes source loading. #282 reconciles selection, imports and exporters. **Apply after 0.17 integration lands** |
| Lean byte-provider theorem | #267 | **Keep** | Seven controls include empty admission, false promise, overflow and truncation. The theorem establishes a meaningful conditional result. | Keep the theorem and minimal controls. | #282 requires contract proofs to survive integration. The deferred function-summary pilot depends on this boundary. **Apply now** |
| Lean aggregate-provider theorem | #278 | **Keep** | `ContractAggregation.lean` proves nonempty selection and every selected provider's obligations. This blocks dropping a failing sibling. | Keep the theorem. Combine the two research proof-control runners. | #282 requires provider aggregation to survive integration. Preserve every selected provider obligation. **Apply now** |
| Contract recipes and differential | #251, #262, #267, #278 | **Slim** | `research/contracts/justfile` has eight recipes. `CONTRACT_SURFACE` is set only by the research differential. Ordinary Rust tests omit Lean. No workflow caller found for that differential. | Keep one developer differential and one proof-control recipe. Drop redundant build, formatting and filtered-test wrappers. | effect-optin changes contract fixtures. #282 requires repeatable contract regressions and proofs. **Apply after effect-optin lands** |
| Runtime contract attachment map | #257 | **Slim** | 212 lines describing a proposed implementation. No engine instrumentation landed. | Reduce to mandatory evaluation boundaries, optimizer hazards and acceptance tests in F0026. | #282 changes engine evaluation paths. Preserve attachment boundaries and optimizer hazards until reconciled. **Apply after 0.17 integration lands** |
| Contract optimizer probes | #268 | **Slim** | 583 lines, six clean cases and eight seeded failures. They instrument private VM instructions in disposable historical checkouts. Native equivalence remains unverified. | Keep the three counterexample models and expected observations. Archive version-specific instrumentation until runtime checks resume. | effect-optin changes the constructor fixture. #282 changes optimizer paths. **Apply after 0.17 integration lands** |
| Constrained safety and admitted initial witness | #238 | **Keep** | `Constrained.lean:115,135,202` and `Lowering/Verdict.lean:130` require an admitted initial state. This eliminates a genuine vacuous safety result. | None. Preserve the witness through transfer and refinement. | fragment-preservation and #273 require nonempty admitted starts. Preserve the witness. **Apply now** |
| Empty-initial-state CLI status and differential | #238 | **Keep** | `Pipeline/Main.lean:115`, `ci/elabdiff.py:896-995`. Status mismatches cannot be excused through the ordinary disagreement allow-list. | Keep positive and negative process-level cases. | fragment-completeness, fragment-preservation and #273 depend on this refusal boundary. **Apply now** |
| Seven `init-constrained-*` recipes | #238 | **Slim** | Root `justfile:8-29`. `pair` is a subset of `diff`. `controls` and `pair` have no external repository callers. | Keep proof build, binary preparation and differential. Fold focused selectors into the differential recipe. | Fragment proofs need reproducible constrained-safety controls. Preserve their working entry points. **Apply after fragment-preservation lands** |
| Alias elimination theorem | #289 | **Keep** | `Lowering/Alias.lean`, 273 lines. Preserves complete ordered evaluator results and errors under the defined-variable premise. Directly addresses #249. | Keep theorem and semantic controls. | #287 and fragment-preservation depend on the established evaluator law. **Apply now** |
| Experimental alias comparison switch | #289 | **Slim** | `Compare.lean:233,267`. Only `research/alias-elim/Replay.lean` calls `compareModel` with the switch enabled. Ordinary CLI and proved `modelEq` are unchanged. | Keep experimental selection in the research harness until connected to proved lowering. | #287 requires independent lowering evidence. Preserve the comparison harness through the first preservation proof. **Apply after fragment-preservation lands** |
| Early alias fixture mode and historical runs | #289 | **Remove (a)**. Superseded by the corrected eight pairs and eight negative controls. | `--early`, `baseline-early`, `experimental-early`, tool manifests and original-run narrative preserve superseded fixture revisions. | Retain the corrected eight pairs, eight negative controls and historical commit references. | #287 and fragment-preservation use corrected pairs. Confirm historical modes have no remaining proof dependency. **Apply after fragment-preservation lands** |

### Trace, capture and replay

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal | In-flight |
|---|---|---|---|---|---|
| Streamed trace reply delivery | #241 | **Keep** | `trace/session.rs:151-168`. A lost divergence must never become a successful prefix. | None. Apply the same failure principle at remaining publication boundaries. | #299 tracks a possible race in the closed-reader regression. Preserve delivery failure semantics and investigate separately. **Apply now** |
| Hidden `--capture` | #233 | **Slim** | Capture is opt-in. Ordinary interactive drive now carries an optional capture and tests it on every interaction. Cost unmeasured. | Separate ordinary and capturing I/O implementations if profiling demonstrates a cost. | #282 changes trace and drive entry points. Profile the integrated implementation before splitting I/O paths. **Apply after 0.17 integration lands** |
| Snapshot import graph and embedded lockfile | #233 | **Keep** | `resolved_imports` has one production capture caller. `build.rs` adds Cargo workspace lookup at build time. Exact input identity is necessary for the approved replay design. | Retain one implementation. Avoid adding runtime provenance work to ordinary checking. | #273 needs independently bound inputs and executable identity. #282 changes imports and dependencies. **Apply now** |
| Hardcoded Cache and Tally projections | #233 | **Slim** | `trace/package.rs:350-500` contains product-specific handler names, fields, invariants and input alphabets. Three projection variants. | Isolate experimental mappings from the general trace implementation. Freeze further mappings. | #282 changes trace formats and handler observations. Preserve adapter behavior through compatibility testing. **Apply after 0.17 integration lands** |
| `experimental-finalize` publication | #233, #256 | **Slim** | `package.rs:870-885` publishes, removes pending state, then calls `println!`. The retained closed-reader experiment observed exit 101, a complete seal, zero received ID bytes and a failed retry. | Replace unchecked output with explicit delivery failure. Preserve independent identity requirements. | #299 concerns a separate streamed-reply failure. Preserve independent package identity while fixing publication. **Apply now** |
| Empty `saw` normalization | #243 | **Keep** | `package.rs:256-268` differentiates omission and `[]` from null, non-array or nonempty observations. | Keep the small typed rule and integration cases. | #282 preserves trace compatibility. Keep typed acceptance and refusal cases. **Apply now** |
| Capture-wire matrix | #243 | **Slim** | Integration tests now exercise omission, empty observations, invalid delivery and trailing replies. Historical matrix retains separate building and pinning machinery. | Fold unique malformed-wire cases into the integration suite. | #282 changes trace handling. Retain distinguishing malformed-wire cases through integration. **Apply after 0.17 integration lands** |
| Lost-ID research probe | #256 | **Slim** | 350 lines across four files, multiple historical binary pins and five finalization cases. The underlying failure is still visible in head source. | Retain a deterministic closed-reader regression and independent ID check. Retire historical build variants after repair. | #299 concerns a different delivery boundary. Retain the closed-reader reproducer until the finalizer regression passes. **Apply now** |
| `experimental-replay`, `--package-id`, `--checker` | #288 | **Keep** | `replay.rs:354-405`. External ID and exact checker identity distinguish original evidence from a rehashed replacement. This is Josh's approved boundary. | Keep all three capabilities hidden. Do not add fallback to a different checker. | #273 shares provenance requirements. Preserve the approved replay identity boundary independently. **Apply now** |
| Replay report validation | #288 | **Slim** | `replay/evidence.rs:228-268` checks schema and zero stutters, then compares reported misses. Coverage field lists are deserialized but not compared with fresh lists. | State exactly which fields are evidence. Either validate the remaining coverage claims or exclude them from the guarantee. | #273 binds raw reports and distinguishes trusted evidence. Keep package replay and released-verdict validation separate. **Apply now** |
| Corruption and rehash fixtures | #244, #258 | **Slim** | 816 added lines. Four of five original corruptions reproduced the batch failure. With replacement IDs, 23 of 24 edits passed internal digest comparisons. Strong independent-ID evidence. | Keep one original package and generate overlays from a single mutation table. | #273 needs stale and resealed evidence controls. Preserve reusable mutations before consolidation. **Apply after #273 lands** |
| Tally witnesses and sealed adapter | #247, #269 | **Slim** | 1,068 added lines. Seed 867 is useful. The sealed fixture uses recorded and synthetic Python playback, with no live Swift execution. | Keep the real trace and distinct failure causes. Consolidate adapter and batch checks. | #282 changes trace compatibility. Preserve seed 867 and distinct failure witnesses. **Apply after 0.17 integration lands** |
| M1 recipes | #233 | **Slim** | `replay-m1`, `-check`, `-package`, `-tally`. Package-layout testing exercises an actual lockfile boundary. Ordinary test execution is already available. | Keep package-layout and external-model coverage. Remove redundant lint and test aggregators. | upstream-inventory edits the root justfile. Preserve package-layout and external-model coverage. **Apply after upstream-inventory lands** |
| M2 recipes, environment variables and ignored tests | #288 | **Remove (b)** | Five root recipes, extensive `/private/tmp`, local mise and sibling-worktree dependencies. All nine internal replay-control tests are ignored by normal Cargo testing. | Replace host-specific orchestration with fresh local seals and table-driven integration tests. Archive historical comparisons separately. | #273 needs evidence-mutation controls. Preserve all nine groups and establish portable replacements. **Apply after #273 lands** |
| M2 acceptance matrix | #253 | **Slim** | 152 lines still saying “Pending Josh.” F0024 records the decision and the reader has landed. | Move remaining unique failure cases into tests. Keep one authoritative decision in F0024. | #273 records a separate invocation boundary. Preserve unique M2 cases and the existing F0024 decision. **Apply now** |
| Stable terminal-message test | #288 | **Keep** | Removes elapsed-time sensitivity while retaining semantic fields and original receipt. | None. | #299 concerns streamed reply delivery. Keep the independent terminal-message regression. **Apply now** |

### CI, performance and tooling

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal | In-flight |
|---|---|---|---|---|---|
| Shared `spock-bins` action and prerequisite job | #265 | **Keep** | Eight downstream consumers across six suites. Commit `8bfc4872` reports prior builds at 3–5 minutes each. That implies 24–40 gross runner-minutes of prior build work when all eight ran. Net savings and wall time unmeasured. | Retain sharing. Measure the added serial prerequisite before tuning further. | #282 CI and performance baseline depends on reproducible shared builds. **Apply now** |
| Separate discipline dumper build | #265, #70 | **Slim** | `ci/discipline.sh:14-16` still copies and builds `ir_dump` from the current tree. The shared action builds that same example. | Reuse the shared dumper when already available. Keep standalone fallback. | effect-optin changes discipline inputs. #282 reconciles copied exporters and shared builds. **Apply after 0.17 integration lands** |
| Runner migration and cache writes | #265 | **Keep** | GitHub-hosted defaults, main-only dependency cache saves and explicit overrides. No evidence of incremental runner-minute savings available. | Keep one documented override policy. | #282 baseline and testbed #48 sweep use GitHub-hosted runners. Preserve existing defaults. **Apply now** |
| Lean path filtering | #265 | **Keep** | Avoids unconditional Composed build and three interop matrix jobs on unrelated changes. Four avoided jobs when applicable. | Retain dependency coverage and filter validation. | ci-evidence-fix changes Gate coverage. Fragment proofs and #282 need complete dependency triggers. **Apply now** |
| Gate `--filters` memoization | #265 | **Remove (b)** | Fresh synthetic-key probe showed that changing `ci/rank/sfr.spock` leaves the Spock key unchanged. `ci/proof_certs.sh:77,153-172` reads those fixtures. | Restore conservative memo inputs for affected suites and include actual execution inputs in path filters. | ci-evidence-fix repairs missing Spock inputs while retaining filtered keys. Reassess the separate removal proposal. **Apply after ci-evidence-fix lands** |
| Duplicate path-matching semantics | #265 | **Slim** | `ci/memo.py:56-62` approximates GitHub glob semantics with `fnmatch`. `spock/test.spock` did not match `spock/**/*.spock` in my probe. `filters_check.py` still claims memo keys cover every file. | Avoid independently reinterpreting globs for correctness-critical cache keys. | ci-evidence-fix leaves the Python glob implementation unchanged at 020c7abc. **Apply after ci-evidence-fix lands** |
| Pinned upstream performance binary cache | #265 | **Keep** | Removes repeated compilation of an immutable upstream revision. Head still builds. No measured timing available. | Keep the cache and record compiler identity with artifacts. | upstream-inventory and #282 establish a new pinned reference. Preserve immutable binary caching. **Apply now** |
| Existing `spock-perf` comparator | #265 | **Keep** | 14 models × 2 worker counts × 3 engines × 3 repetitions = 252 timed commands, plus 84 warmups. Compares against upstream `e8cf703`, not against this cut's baseline. | Preserve the performance gate. Measure changed frontend paths separately. | #282 baseline and arm S require independent exact-engine measurements. Preserve the existing gate. **Apply now** |
| Unpacked diagnostic performance arm | #265 | **Slim** | `head-unpacked` accounts for 84 timed commands and 28 warmups. Only answers are gated for this arm. This workload predates #265. | Consider running full timing diagnostics nightly while retaining answer checks and normal-head performance on PRs. | #282 CI and performance baseline must establish comparable measurements before reducing repetitions. **Apply after the 0.17 baseline lands** |
| Symmetry refusal and missing-answer checks | #280 | **Keep** | Empty input failed in my probe. Checked expectation file contains ten good comparisons, one refusal and one capped model. | Retain exact outcome and backend checks. | ci-evidence-fix extends regression coverage. Preserve every refusal, missing answer and backend comparison. **Apply now** |
| Symmetry result aggregation | #280 | **Remove (a)**. Replace the lossy bare-name key with unique comparison identities. | `ci/symreach.py:70,106,121` keys by bare model name. Fresh probe made an unsound comparison disappear behind a later same-name good comparison. | Reject duplicate identities or key results by specification and model. | Specification and model now identify comparisons. Duplicate identities fail. **Drop: ci-evidence-fix already changes it** |
| Second symmetry unit-test invocation | #280 | **Remove (a)**. Duplicates Gate discovery on runs that already executed it. | `gate.yml:82` discovers `test_symreach.py`. `spockir.yml:237` runs it again. One test deliberately waits for a timeout. | Remove the second invocation when Gate already ran discovery. | ci-evidence-fix extends the suite. Retain standalone and nightly execution where Gate discovery is absent. **Apply after ci-evidence-fix lands** |
| Discipline sample expansion | #70 | **Keep** | Expected model count increases from 39 to 43. Generic log and imported ring exercise paths outside ordinary corpus selection. | Retain four new instances and explicit identity checks. | effect-optin changes benchmark opt-in and preserves explicit effect coverage. **Apply after effect-optin lands** |
| Effects-evaluation skip expansion | #70 | **Slim** | Four additional test names skipped under the walk-only mutation configuration. These depend on typed checks that configuration disables. | Group typed-only cases explicitly instead of maintaining test-name exclusions. | effect-optin changes mutation exclusions and adds swap controls. Consolidate the final set. **Apply after effect-optin lands** |
| README drift checker and `readme-check` | #279 | **Keep**. Josh kept it on 2026-12-13. Fix the comparator's empty-output and exit-status defects. | Nine marked blocks. Empty marked output passed. Matching text accompanied by exit 150 also passed. Neither README nor its JSONL fixture enters the Spock filter or memo key. | Keep executable examples in existing integration tests. Drop the prose comparator, or require nonempty bodies, expected status and complete triggers. | ci-evidence-fix adds README triggers. The comparator's empty-output and exit-status defects remain separate. **Apply after ci-evidence-fix lands** |
| OCaml replay workflow | #281 | **Slim** | Two builds × four modes × 20 repetitions = 160 executions per trigger. Two 45-minute job limits, not measured consumption. Recorded run `49044540463` reports deterministic outcomes. | Make it dispatch-only. Reduce routine repetitions to one per deterministic schedule. | #286 remains open. No further OCaml implementation or workflow tuning is scheduled. **Drop: the OCaml stop decision already changes it** |

### Research, evidence and documentation

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal | In-flight |
|---|---|---|---|---|---|
| S60 generation | #246 | **Slim** | Six clean frozen streams, 750 added lines. Later budget work incorporates the generation policy. | Keep policy-specific generation and golden inputs. Remove duplicate standalone orchestration. | None. **Apply now** |
| Walk-stream comparison | #252 | **Remove (a)**. Superseded by equal-budget comparisons after carrying over the prefix and zero-weight caveats. | 77 lines describing first-walk exposure. Later work measures equal 600-transition budgets. | Preserve the zero-weight and prefix caveats in the budget report. | None. **Apply now** |
| Guard-witness fixtures | #254 | **Keep** | Ten rows demonstrate that matching guard IDs can conceal different refusal causes. | Retain minimal model, expected witnesses and negative control. | #287 preserves guard semantics and distinguishing refusal cases. Keep the existing fixtures. **Apply now** |
| Equal-budget generator | #260 | **Keep** | Explicit seed, exhaustion, early-stop and clipping rules make policies comparable. | Use as the single walk generation entry point. | None. **Apply now** |
| Separate S60 clean replay | #264 | **Remove (a)**. Budget replay checks the same six golden walks and adds per-frame probes. | Six walks, 451 inputs. Subsequent budget replay checks the same first-walk hashes and adds per-frame probes. | Preserve golden rows. Retire its separate Rust driver after reconciliation. | None. **Apply now** |
| D60/W60 replay | #270 | **Slim** | Twelve walks, 325 inputs, 337 observations. Budget replay already reuses this adapter. | Promote it to the shared research adapter. | None. **Apply now** |
| Budget replay | #284 | **Keep** | Recorded 18 cells, 10,800 transitions, 869 resets, 305,712 probes and nine publication controls. No evidence yet of comparative mutant detection. | Retain shared runner and results. Defer more walk-policy machinery. | None. **Apply now** |
| Walk build, capture, verify, probe and control recipes | #246, #254, #260, #264, #270, #284 | **Slim** | Six directories, 39 changed files, 3,741 added lines. Repeated local testbed paths, binary pin checks and publication logic. | One generation recipe, one replay recipe, one negative-control recipe. Preserve independent evidence files. | Testbed #48 and redb-sweep have separate recipes. Preserve pinned external inputs. **Apply now** |
| Experimental-check inventory | #250 | **Remove (a)**. Superseded by the promotion rules and individual open issues once outstanding violations are transferred. | Snapshot ends at `caff28af`, before the reviewed baseline. Includes stale pending work. Promotion requirements already live in AGENTS.md. | Keep unresolved violations as issues and delete the snapshot. | None. Transfer unresolved violations before deleting the snapshot. **Apply now** |
| Factored transition design | #263 | **Slim** | 414 lines, zero implementation or measurements. Proposed half-memory target permits 1.25× experimental wall time. | Keep two benchmark cases, equivalence obligations, stop conditions and the prohibition on default slowdown. | #297 killed the spike. Preserve step 0, #296 limitations, arm S thresholds and deferred BDD rationale. **Apply after arm S lands** |
| Translation and lowering inventory | #271 | **Keep** | Pinned 264 accepted models. Only 188 pass proved lowering. Of 151 requested temporal properties, 41 fail translation. | Keep inventory, generator and negative controls. Remove repeated narrative tables elsewhere. | #163, paused temporal-calls, #287 and #282 consume the pinned census. Preserve its identities and controls. **Apply now** |
| Lowering-six investigation | #290 | **Slim** | Eight action pairs from six models. 1,380 additions including replay machinery and historical inputs. F0020 records deferred fresh coverage in #285. | Keep reduced semantic fixtures and two genuinely structural failures. Share replay with alias controls. | #287 and fragment-preservation depend on the reduced alias cases and structural failures. **Apply after fragment-preservation lands** |
| Temporal refusal inventory | #295 | **Slim** | 2,569 additions. Covers 41 refusals across 33 models plus five successful translations. Requires 23 fixture pairs and four independent probes. | Preserve named requests, boundary cases and dispositions. Reduce duplicate export snapshots and historical review replay. | Paused temporal-calls uses the request inventory. #163 and #282 need stable coverage accounting. **Apply after temporal-calls lands** |
| Temporal tree-sitter-scope and `check-older-once` recipes | #295 | **Remove (a)**. One-time migration checks with no continuing production or CI caller. | Historical checkout and pre-rename checks. No ordinary production or CI caller found. | Archive the migration evidence with the originating commit. | Paused temporal-calls uses the inventory independently. Preserve its checkpoint and historical references. **Apply now** |
| Proof roadmap | #275 | **Slim** | 190 lines overlapping F0019, F0020 and the subsequent fragment design. | Keep the ordering and explicit unresolved guarantees. | #287, #273 and #282 establish sequencing and release exclusions. Preserve the latest ordering. **Apply after #282 lands** |
| First proof fragment | #287 | **Keep** | Defines independent obligations for translation, preservation and released answers. Addresses the central trust boundary. | Remove repeated inventory prose. Keep acceptance criteria. | fragment-completeness, fragment-preservation and #273 implement its separate obligations. Preserve acceptance criteria. **Apply now** |
| Proof-roadmap decisions and function-summary ledger | #292 | **Slim** | F0023 contains the accepted dependency rules. Roadmap repeats them. No implemented request kind. | Keep decisions in F0023 and link from the roadmap. | Deferred function-summary pilot depends on F0023. Preserve missing, stale and refused callee blocking rules. **Apply now** |
| Unbounded inference and liveness archive | #151 | **Remove (b)** | 128 files, 13,062 additions, 35.1% of the entire cut. Includes 34 generated certificates totaling 6,155 lines. Explicitly unscheduled. No `--infer` implementation. | Retain a short decision record and immutable commit reference. Remove historical tables, certificates, scripts and extended plans from main. | #163 concerns current closure evidence. Preserve its inputs and the separate historical inference decisions. **Apply now** |
| Historical `engine_hot.py` and function inventory | #151 | **Remove (b)** | Regex-based function inventory, 335 recorded lines. The plan itself records deferred regeneration. No active CI invocation. | Archive alongside L0. Recompute against the actual implementation base if work resumes. | Arm S and #282 require fresh performance measurements. Neither depends on historical function locations. **Apply now** |
| OCaml weak-slot and blind ephemeron models | #272 | **Slim** | Two related investigations. Recorded cold medians of 77 and 68 ms for two blind counterexamples at `e711ec2`. Broader historical checks reached 31.48 s. These are workload timings, not performance deltas. | Keep the smallest demonstrators and unique mutator-side case. Archive the expanded study. | #286 remains open. Preserve existing evidence without restarting the investigation. **Drop: the OCaml stop decision already changes it** |
| OCaml real-runtime instrumentation | #281 | **Slim** | Real runtime reproduction adds evidence beyond model agreement. Two patches duplicate the pause mechanism. | Keep the hook and separate CAS delta. Retain one replay per schedule. | #286 remains open. No additional runtime instrumentation is scheduled. **Drop: the OCaml stop decision already changes it** |
| C4 sign-off, review cases and source obligations | #261 | **Keep** | Human verdict and explicit limits on translation and preservation. F0019 contains concrete fairness and guard-order cases. | Keep signed evidence and semantic examples. | #287, #282 and #300 depend on the current claim boundary. Preserve signed wording. **Apply now** |
| C1 sign-off | #274 | **Keep** | Human verdict explicitly limited to selected models and stated assumptions. | None. | #273 concerns invocation-specific evidence. #300 compares existing claims. Preserve the signed scope. **Apply now** |
| Review checklist | #266 | **Slim** | Mandatory 104-line guide overlaps AGENTS.md and REVIEW.md. Repeated “Why it matters” prose contributes little to execution. | Keep lane-specific counterexamples and acceptance criteria. Link shared policy once. | review-drift-2 matches merged #293. Preserve lane-specific controls and the adopted escalation rule. **Apply now** |
| Fix-round process | #291, #293 | **Slim** | Reviewer ownership of blocking decisions is useful. Automatic advisory intervention after two rounds adds coordination independent of remaining risk. | Keep blocker classification and escalation for disputed requirements. Remove fixed round counting. | review-drift-2 is already present on main. Retain reviewer ownership and the two-round scope check. **Josh decides separately** |
| Claim packet refresh and proposed public copy | #277 | **Slim** | `docs/review/findings.md:112` still calls M2 pending. The public draft remains pinned to `b6941261`. | Preserve reviewed excerpts, external pins and human explanations. Generate or delete parallel status narratives. | c8-pin verifies run 48711067069. #300 cites the packet. Preserve signed excerpts and C8 limits. **Apply after c8-pin lands** |
| Expanded root README and JSONL example | #279 | **Slim** | 340 added README lines. Repeats effects, agent-loop and proof-boundary documentation. | Keep installation, one runnable example, the guarantee boundary and links. | effect-optin, #300 and the 0.17 upgrade guide depend on examples and compatibility wording. **Apply after the 0.17 upgrade guide lands** |
| Historical handoff deletion | #154 | **Keep** | Already removes 508 lines. Three remaining Markdown references include `docs/review/findings.md:153`. | Keep deletion. Replace stale references with immutable historical links. | c8-pin edits findings.md. Preserve historical references when updating its remaining links. **Apply after c8-pin lands** |
| Fairness-view design | #294 | **Keep** | Four discriminating cycles plus evaluation-error examples. Explains why a list-only consumer can accept a failed view evaluation. No runtime cost landed. | Keep counterexamples and proof obligations. Fold implementation routing into F0019. | #163, paused temporal-calls and #282 require explicit fairness boundaries. Preserve evaluation-error cases and refusal requirements. **Apply now** |

## Top five removals by value

### 1. Remove unsound CI memo assumptions and symmetry-result overwriting

These can conceal exactly the defects Josh wants the checker to expose. I exercised the head's memo implementation against synthetic Git tree entries. Changing `ci/rank/sfr.spock` preserved the Spock key, while changing `ci/proof_certs.sh` changed it. The script reads that ranking fixture. Separately, the symmetry harness rejected an unsound `a__m.json` result alone, then exited successfully when `b__m.json` supplied a good result for the same model name. The latter used stand-in external replies through the actual Python comparison logic. Restore conservative cache coverage and reject duplicate comparison identities before optimizing runner consumption further.

### 2. Remove unconditional work from ordinary Rust lowering

The principal performance exposure is #70. Its semantic repair is necessary, but ordinary models now pay for collecting action return types, constructing merged read sets, inspecting implementation names and scanning for handlers repeatedly. The engine search implementation itself barely changed. The frontend determines the program that enters it, including which operations require runtime accounting. Preserve all opacity, linearity and commit checks while removing unnecessary work for models without effects. The existing upstream comparison cannot establish the incremental cost of this cut, particularly for small CLI invocations and generic trait models. That cost remains unmeasured.

### 3. Remove the unscheduled inference archive from main

`b78553ca` contributes over a third of the entire change by additions. Its own introduction says the work is unscheduled and may never resume. The repository now carries three generations of measurements, generated certificates, stale function inventories and detailed specifications for commands that do not exist. The 49 added `.spock` files also enter the repository-wide tree-sitter filter despite the archive's claim that CI does not run it. Preserve the decisions and historical Git object. Bring the relevant evidence back when an implementation has an acceptance test and an owner.

### 4. Remove host-specific replay infrastructure while preserving replay guarantees

The approved replay identity boundary earns its place. The verification machinery surrounding it is disproportionately specific to one machine and a sequence of historical worktrees. Nine important reader-control tests are ignored during ordinary Cargo testing. Meanwhile, the finalizer can publish successfully and lose delivery of the only independently communicated package ID. Spend the next replay effort on a portable negative-control suite and a deterministic publication failure test. Retain original package identity, exact checker matching, complete observations and witness multiplicity. Archive historical binary comparisons once equivalent current regressions exist.

### 5. Remove redundant contract interfaces and freeze runtime expansion

The 256-byte pilot already has meaningful non-vacuity and provider proofs. It also has two dependent CLI flags, a test-only truncation knob exposed to users, independent model-selection machinery, two restricted evaluators and several research runners. Its ordinary corpus adoption is effectively absent in the tracked models. The current theorem boundary leaves source resolution, Rust correspondence and caller obligations open. Consolidate the interface, keep truncation in tests and make the existing differential reproducible before expanding the language or introducing contract checks into optimized search.

## Verification limits

- **Fresh probes:** README empty-block acceptance, ignored subprocess exit status, memo-key sensitivity, symmetry empty-input rejection and duplicate-name overwrite.
- **Historical evidence:** Walk totals, translation inventories, OCaml timings and replay failure observations come from committed reports.
- **Unmeasured:** Rust performance regression, binary-size change, CI wall-time change, cache hit rates and actual runner-minute differences.
- **Unrun:** Lean builds, Rust builds, full corpus checks and live GitHub workflow inspection.
- **Workspace:** Final working-tree and staged diffs were clean. No files, commits, branches or GitHub records were changed.

## Measurement follow-ups

| Rank | Item | Expected value for cost | Decision | Estimated runner-hours | Estimated lane-hours |
|---|---|---|---|---:|---:|
| 1 | README drift checker | Kept on main by Josh on 2026-12-13, so no return experiment is needed. | Kept | 0 | 0 |
| 2 | Engine hot-path inventory | Cheap structural experiment protecting a hard Rust performance requirement. Its incremental coverage is uncertain. | Measure | 0.1–0.2 | 1–2 |
| 3 | Gate filter memoization | Potential recurring CI savings. Establishing complete input coverage costs more than measuring the savings. | Measure | 0.6–1.5 | 3–5 |
| 4 | Historical M2 replay | Valuable if it exposes a unique identity defect. Portable controls and reproducible historical inputs must come first. | Defer | 2–5 | 6–12 |
| 5 | Unbounded inference and liveness | Large potential gain in proof coverage. The archived learner is unavailable and fresh candidate generation needs implementation work. | Defer | 4–12+ | 16–40+ |
| 6 | Public `--contract-limit` | Cheap to time, but no demonstrated caller needs an incomplete byte-domain result. | Park | 0.2–0.5 | 1–2 |

These are planning estimates, not measurements. Lane-hours include harness
preparation and interpretation. Runner-hours exclude prerequisite work.
Run the three selected experiments on GitHub-hosted `ubuntu-latest`
runners only, with each job below six hours and 16 GB. Limit builds to
two concurrent compiler jobs. Use one dispatch-only workflow or existing
jobs where practical.

The [removal ledger](removed.md) sets the return thresholds. Freeze the
candidate, baseline, inputs and expected outcomes before running each
experiment. Record the commit IDs, commands, runner characteristics,
elapsed time and raw results. A missing prerequisite, incomplete run or
resource limit leaves the result inconclusive.

A passing experiment justifies retaining or restoring the smallest
demonstrated capability. A failed experiment closes the question until
a new workload or counterexample changes the evidence.

### 1. engine-hot-measure

**Question.** Can a structural check detect an otherwise permitted change
inside explicit search?

**Experiment.** Regenerate the archived inventory against the pinned
engine base. Identify the existing file-level policy before seeding edits
in the level loop, a worker, a transitively called evaluator and an
unrelated function. Compare both checks against the same four edits.

**Return threshold.** Flag all three search edits, accept the unrelated
edit and demonstrate at least one flagged edit that the existing
file-level policy would permit. If no applicable policy can be identified,
record the missing comparison and stop.

**Runner plan.** One job capped at 20 minutes. Use source inspection and
disposable Git trees. No Rust build or timing runs. Keep the ordinary
performance gate regardless of the outcome.

**Dependencies.** Recover `engine_hot.py` from the recorded source and
pin the proposed engine base. Run before arm S if the base is available.
Regenerate the inventory after 0.17 integration before adopting any check.
The separate #70 lowering benchmark remains independent.

### 2. gate-memo-measure

**Question.** Do narrower memo keys save meaningful runner time while
preserving every required invalidation?

**Experiment.** Freeze the last 30 merged changes and collect their
recorded job durations. Replay both conservative and proposed keys over
the same chronological sequence, with identical initial cache state,
suite eligibility and successful-run rules. Use a conservative baseline
that includes every actual input, including documentation consumed by
the Spock job.

Independently enumerate each affected suite's repository inputs from its
workflow, scripts and commands. Mutate each input in turn and verify both
scheduling and key invalidation. Include `ci/rank/sfr.spock`, workflow
files, README examples and root-level glob matches.

**Return threshold.** At least 10% fewer runner-minutes across affected
suites and zero stale hits. Report the numerator and denominator.
Missing duration records, unknown input coverage or unpriced skipped
jobs prevent a positive conclusion. Do not substitute zero for missing
costs.

**Runner plan.** Two sequential jobs capped at 45 and 90 minutes.
Collect history and replay keys first. Stop if the savings threshold
cannot be reached. Run the input mutation checks only for a candidate
that clears the savings threshold. Use Git objects and recorded timings.
Do not rebuild 30 historical revisions.

**Dependencies.** Land ci-evidence-fix. The README checker stays, so
its inputs belong in the conservative baseline. Require readable historical workflow records. Preserve
conservative invalidation until the candidate passes both tests.

### Deferred measurements

- **Historical M2 replay.** Reconsider after #273 and the portable
  replacement of all nine ignored groups. Require reproducible historical
  inputs before scheduling two independent hosted jobs. Restore only
  coverage that detects a genuine defect missed by the portable suite
  on both machines.
- **Unbounded inference.** Reconsider after the bounded fragment proofs
  and 0.17 integration, when a candidate generator is available.
  Rechecking archived certificates cannot establish fresh inference.
  Keep the separate Lean requirement for liveness.
- **Public contract limit.** Reconsider when a real caller outside the
  regression suite needs bounded diagnostics. Until then, retain internal
  truncation and failure-precedence controls without scheduling a benchmark.
