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

## Cut table

Paths and line numbers refer to `22d2153`. Research results are historical observations unless explicitly identified as fresh probes.

### Rust engine, frontend and verification

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal |
|---|---|---|---|---|
| Generic and imported trait effect checks | #70 | **Keep** | Previously bypassed Vrai's full checks. Generic, imported and per-key handlers need the same guarantees. | Preserve the semantic repair. |
| Unconditional operation return-type map | #70 | **Remove (a)**. No consumer when the operation-site list is empty. | `spock_types/src/lower.rs:285-297` collects every action's return type before iterating operation sites, even when there are none. Added work on ordinary loads. Cost unmeasured. | Collect return types alongside actual sites, or skip the map when sites are empty. |
| Repeated handler and reachability analysis | #70 | **Slim** | `effects/typed.rs:22,252,507,948,1139`. Three handler scans, two `Check::new` constructions and repeated reachability traversal. | Share computed handler information and reached actions. Preserve distinct checks. |
| Implementation-name scanning and read-set construction | #70 | **Slim** | `lower.rs:303-332` clones reads and scans program types even for ordinary programs with empty implementation sets. | Borrow existing reads when no new ones exist. Skip empty implementation lookup. |
| Generic effect operation marking and commit instrumentation | #70 | **Keep** | `spock_engine/src/compile.rs:1448` can emit additional runtime commit accounting for newly marked operations. No applicable benchmark delta available. | Retain checks where obligations remain. Measure generic/imported workloads before additional instrumentation. |
| SMT committed-operation erasure | #70 | **Keep** | `spock_smt/src/commit.rs:21`, `symbolic.rs:83`. Restores optimization eligibility after operation marking. Commit records previous symbolic timeouts. | Keep the shared implementation. Avoid expanding the erasure condition without proof. |
| Trait compatibility changes | #70 | **Keep** | Helpers, property reads, per-key fields and concrete method selection close inconsistencies between frontend paths. Abstract lowering now refuses ambiguous bindings. | Keep compatibility cases together with their negative tests. |
| Generic/imported twin generator | #70 | **Slim** | `effects/cases.rs:108-153`. Actual inventory is 136 files, 272 generated twins. Compares acceptance against another execution of the same implementation, with four exceptions. | Read expected acceptance from the existing pinned verdicts and retain explicit exception identities. |
| `SPOCK_TWINS` diagnostic switch | #70 | **Remove (a)**. No repository caller. The test already reports mismatches. | Repository grep found only its explanatory comment and conditional in `effects/cases.rs:106,126`. | Print mismatches in test failures. |
| Trait diagnostic wording and verdict churn | #70 | **Slim** | The only production edit under `spock_engine/src` changes “interface” to “trait” in `trace.rs:863`. The verdict fixture changes 256 lines. | Keep consistent terminology. Stop treating incidental prose as the entire semantic contract. |
| F0014 performance warning | #70 | **Remove (a)**. Superseded by the actual eligibility rule in `Program::has_unreduced_hooks`. | `docs/F0014-effects-and-certificates.md:294` says generic/imported traits lose COI, SROA and POR via `has_unreduced_hooks`. `spock_ir/src/lib.rs:1119` expressly excludes operation marks from that condition. | Delete the blanket statement. Document actual eligibility and measured exceptions. |
| Contract feasibility flag and model triples | #251 | **Slim** | `--experimental-contract-feasibility` introduces a separate loading path, AST clone, evaluation fragment and model selection. Outside generated test strings, only four tracked `.spock` fixtures declare contracts. | Keep a single experimental contract entry point with explicit modes. |
| Contract provider flag | #262 | **Slim** | `--experimental-contract-provider` requires the feasibility flag. The provider already establishes nonempty admission on a successful full run. | One experimental mode selector, preserving admission-only checking where independently useful. |
| `--contract-limit` | #251, #262 | **Remove (b)** | Only test callers found. Domain is fixed at 256 bytes. Partial checking deliberately produces `unknown`, including with a witness. | Retain bounded enumeration internally for regression controls. Remove the public CLI knob. |
| Separate Rust contract interpreter | #251, #262 | **Slim** | `spock/src/contracts.rs`, 263 lines. Separate semantics for arithmetic, short-circuiting, constants and unsupported expressions. No ordinary state-search caller. | Freeze its supported fragment. Require differential evidence before adding operations. |
| Contract-specific Rust and Surface model resolution | #251 | **Slim** | `spock_types/src/lib.rs:216-278` clones and modifies an inventory AST. Surface independently constructs a child model and resolves bindings. Two opportunities for selection drift. | Reuse the existing concrete-model inventory where semantics permit. Preserve independent Lean acceptance. |
| Lean byte-provider theorem | #267 | **Keep** | Seven controls include empty admission, false promise, overflow and truncation. The theorem establishes a meaningful conditional result. | Keep the theorem and minimal controls. |
| Lean aggregate-provider theorem | #278 | **Keep** | `ContractAggregation.lean` proves nonempty selection and every selected provider's obligations. This blocks dropping a failing sibling. | Keep the theorem. Combine the two research proof-control runners. |
| Contract recipes and differential | #251, #262, #267, #278 | **Slim** | `research/contracts/justfile` has eight recipes. `CONTRACT_SURFACE` is set only by the research differential. Ordinary Rust tests omit Lean. No workflow caller found for that differential. | Keep one developer differential and one proof-control recipe. Drop redundant build, formatting and filtered-test wrappers. |
| Runtime contract attachment map | #257 | **Slim** | 212 lines describing a proposed implementation. No engine instrumentation landed. | Reduce to mandatory evaluation boundaries, optimizer hazards and acceptance tests in F0026. |
| Contract optimizer probes | #268 | **Slim** | 583 lines, six clean cases and eight seeded failures. They instrument private VM instructions in disposable historical checkouts. Native equivalence remains unverified. | Keep the three counterexample models and expected observations. Archive version-specific instrumentation until runtime checks resume. |
| Constrained safety and admitted initial witness | #238 | **Keep** | `Constrained.lean:115,135,202` and `Lowering/Verdict.lean:130` require an admitted initial state. This eliminates a genuine vacuous safety result. | None. Preserve the witness through transfer and refinement. |
| Empty-initial-state CLI status and differential | #238 | **Keep** | `Pipeline/Main.lean:115`, `ci/elabdiff.py:896-995`. Status mismatches cannot be excused through the ordinary disagreement allow-list. | Keep positive and negative process-level cases. |
| Seven `init-constrained-*` recipes | #238 | **Slim** | Root `justfile:8-29`. `pair` is a subset of `diff`. `controls` and `pair` have no external repository callers. | Keep proof build, binary preparation and differential. Fold focused selectors into the differential recipe. |
| Alias elimination theorem | #289 | **Keep** | `Lowering/Alias.lean`, 273 lines. Preserves complete ordered evaluator results and errors under the defined-variable premise. Directly addresses #249. | Keep theorem and semantic controls. |
| Experimental alias comparison switch | #289 | **Slim** | `Compare.lean:233,267`. Only `research/alias-elim/Replay.lean` calls `compareModel` with the switch enabled. Ordinary CLI and proved `modelEq` are unchanged. | Keep experimental selection in the research harness until connected to proved lowering. |
| Early alias fixture mode and historical runs | #289 | **Remove (a)**. Superseded by the corrected eight pairs and eight negative controls. | `--early`, `baseline-early`, `experimental-early`, tool manifests and original-run narrative preserve superseded fixture revisions. | Retain the corrected eight pairs, eight negative controls and historical commit references. |

### Trace, capture and replay

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal |
|---|---|---|---|---|
| Streamed trace reply delivery | #241 | **Keep** | `trace/session.rs:151-168`. A lost divergence must never become a successful prefix. | None. Apply the same failure principle at remaining publication boundaries. |
| Hidden `--capture` | #233 | **Slim** | Capture is opt-in. Ordinary interactive drive now carries an optional capture and tests it on every interaction. Cost unmeasured. | Separate ordinary and capturing I/O implementations if profiling demonstrates a cost. |
| Snapshot import graph and embedded lockfile | #233 | **Keep** | `resolved_imports` has one production capture caller. `build.rs` adds Cargo workspace lookup at build time. Exact input identity is necessary for the approved replay design. | Retain one implementation. Avoid adding runtime provenance work to ordinary checking. |
| Hardcoded Cache and Tally projections | #233 | **Slim** | `trace/package.rs:350-500` contains product-specific handler names, fields, invariants and input alphabets. Three projection variants. | Isolate experimental mappings from the general trace implementation. Freeze further mappings. |
| `experimental-finalize` publication | #233, #256 | **Slim** | `package.rs:870-885` publishes, removes pending state, then calls `println!`. The retained closed-reader experiment observed exit 101, a complete seal, zero received ID bytes and a failed retry. | Replace unchecked output with explicit delivery failure. Preserve independent identity requirements. |
| Empty `saw` normalization | #243 | **Keep** | `package.rs:256-268` differentiates omission and `[]` from null, non-array or nonempty observations. | Keep the small typed rule and integration cases. |
| Capture-wire matrix | #243 | **Slim** | Integration tests now exercise omission, empty observations, invalid delivery and trailing replies. Historical matrix retains separate building and pinning machinery. | Fold unique malformed-wire cases into the integration suite. |
| Lost-ID research probe | #256 | **Slim** | 350 lines across four files, multiple historical binary pins and five finalization cases. The underlying failure is still visible in head source. | Retain a deterministic closed-reader regression and independent ID check. Retire historical build variants after repair. |
| `experimental-replay`, `--package-id`, `--checker` | #288 | **Keep** | `replay.rs:354-405`. External ID and exact checker identity distinguish original evidence from a rehashed replacement. This is Josh's approved boundary. | Keep all three capabilities hidden. Do not add fallback to a different checker. |
| Replay report validation | #288 | **Slim** | `replay/evidence.rs:228-268` checks schema and zero stutters, then compares reported misses. Coverage field lists are deserialized but not compared with fresh lists. | State exactly which fields are evidence. Either validate the remaining coverage claims or exclude them from the guarantee. |
| Corruption and rehash fixtures | #244, #258 | **Slim** | 816 added lines. Four of five original corruptions reproduced the batch failure. With replacement IDs, 23 of 24 edits passed internal digest comparisons. Strong independent-ID evidence. | Keep one original package and generate overlays from a single mutation table. |
| Tally witnesses and sealed adapter | #247, #269 | **Slim** | 1,068 added lines. Seed 867 is useful. The sealed fixture uses recorded and synthetic Python playback, with no live Swift execution. | Keep the real trace and distinct failure causes. Consolidate adapter and batch checks. |
| M1 recipes | #233 | **Slim** | `replay-m1`, `-check`, `-package`, `-tally`. Package-layout testing exercises an actual lockfile boundary. Ordinary test execution is already available. | Keep package-layout and external-model coverage. Remove redundant lint and test aggregators. |
| M2 recipes, environment variables and ignored tests | #288 | **Remove (b)** | Five root recipes, extensive `/private/tmp`, local mise and sibling-worktree dependencies. All nine internal replay-control tests are ignored by normal Cargo testing. | Replace host-specific orchestration with fresh local seals and table-driven integration tests. Archive historical comparisons separately. |
| M2 acceptance matrix | #253 | **Slim** | 152 lines still saying “Pending Josh.” F0024 records the decision and the reader has landed. | Move remaining unique failure cases into tests. Keep one authoritative decision in F0024. |
| Stable terminal-message test | #288 | **Keep** | Removes elapsed-time sensitivity while retaining semantic fields and original receipt. | None. |

### CI, performance and tooling

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal |
|---|---|---|---|---|
| Shared `spock-bins` action and prerequisite job | #265 | **Keep** | Eight downstream consumers across six suites. Commit `8bfc4872` reports prior builds at 3–5 minutes each. That implies 24–40 gross runner-minutes of prior build work when all eight ran. Net savings and wall time unmeasured. | Retain sharing. Measure the added serial prerequisite before tuning further. |
| Separate discipline dumper build | #265, #70 | **Slim** | `ci/discipline.sh:14-16` still copies and builds `ir_dump` from the current tree. The shared action builds that same example. | Reuse the shared dumper when already available. Keep standalone fallback. |
| Runner migration and cache writes | #265 | **Keep** | GitHub-hosted defaults, main-only dependency cache saves and explicit overrides. No evidence of incremental runner-minute savings available. | Keep one documented override policy. |
| Lean path filtering | #265 | **Keep** | Avoids unconditional Composed build and three interop matrix jobs on unrelated changes. Four avoided jobs when applicable. | Retain dependency coverage and filter validation. |
| Gate `--filters` memoization | #265 | **Remove (b)** | Fresh synthetic-key probe showed that changing `ci/rank/sfr.spock` leaves the Spock key unchanged. `ci/proof_certs.sh:77,153-172` reads those fixtures. | Restore conservative memo inputs for affected suites and include actual execution inputs in path filters. |
| Duplicate path-matching semantics | #265 | **Slim** | `ci/memo.py:56-62` approximates GitHub glob semantics with `fnmatch`. `spock/test.spock` did not match `spock/**/*.spock` in my probe. `filters_check.py` still claims memo keys cover every file. | Avoid independently reinterpreting globs for correctness-critical cache keys. |
| Pinned upstream performance binary cache | #265 | **Keep** | Removes repeated compilation of an immutable upstream revision. Head still builds. No measured timing available. | Keep the cache and record compiler identity with artifacts. |
| Existing `spock-perf` comparator | #265 | **Keep** | 14 models × 2 worker counts × 3 engines × 3 repetitions = 252 timed commands, plus 84 warmups. Compares against upstream `e8cf703`, not against this cut's baseline. | Preserve the performance gate. Measure changed frontend paths separately. |
| Unpacked diagnostic performance arm | #265 | **Slim** | `head-unpacked` accounts for 84 timed commands and 28 warmups. Only answers are gated for this arm. This workload predates #265. | Consider running full timing diagnostics nightly while retaining answer checks and normal-head performance on PRs. |
| Symmetry refusal and missing-answer checks | #280 | **Keep** | Empty input failed in my probe. Checked expectation file contains ten good comparisons, one refusal and one capped model. | Retain exact outcome and backend checks. |
| Symmetry result aggregation | #280 | **Remove (a)**. Replace the lossy bare-name key with unique comparison identities. | `ci/symreach.py:70,106,121` keys by bare model name. Fresh probe made an unsound comparison disappear behind a later same-name good comparison. | Reject duplicate identities or key results by specification and model. |
| Second symmetry unit-test invocation | #280 | **Remove (a)**. Duplicates Gate discovery on runs that already executed it. | `gate.yml:82` discovers `test_symreach.py`. `spockir.yml:237` runs it again. One test deliberately waits for a timeout. | Remove the second invocation when Gate already ran discovery. |
| Discipline sample expansion | #70 | **Keep** | Expected model count increases from 39 to 43. Generic log and imported ring exercise paths outside ordinary corpus selection. | Retain four new instances and explicit identity checks. |
| Effects-evaluation skip expansion | #70 | **Slim** | Four additional test names skipped under the walk-only mutation configuration. These depend on typed checks that configuration disables. | Group typed-only cases explicitly instead of maintaining test-name exclusions. |
| README drift checker and `readme-check` | #279 | **Remove (b)** | Nine marked blocks. Empty marked output passed. Matching text accompanied by exit 150 also passed. Neither README nor its JSONL fixture enters the Spock filter or memo key. | Keep executable examples in existing integration tests. Drop the prose comparator, or require nonempty bodies, expected status and complete triggers. |
| OCaml replay workflow | #281 | **Slim** | Two builds × four modes × 20 repetitions = 160 executions per trigger. Two 45-minute job limits, not measured consumption. Recorded run `49044540463` reports deterministic outcomes. | Make it dispatch-only. Reduce routine repetitions to one per deterministic schedule. |

### Research, evidence and documentation

| Item | PR/commit | Remove / slim / keep | Evidence | Cheapest removal |
|---|---|---|---|---|
| S60 generation | #246 | **Slim** | Six clean frozen streams, 750 added lines. Later budget work incorporates the generation policy. | Keep policy-specific generation and golden inputs. Remove duplicate standalone orchestration. |
| Walk-stream comparison | #252 | **Remove (a)**. Superseded by equal-budget comparisons after carrying over the prefix and zero-weight caveats. | 77 lines describing first-walk exposure. Later work measures equal 600-transition budgets. | Preserve the zero-weight and prefix caveats in the budget report. |
| Guard-witness fixtures | #254 | **Keep** | Ten rows demonstrate that matching guard IDs can conceal different refusal causes. | Retain minimal model, expected witnesses and negative control. |
| Equal-budget generator | #260 | **Keep** | Explicit seed, exhaustion, early-stop and clipping rules make policies comparable. | Use as the single walk generation entry point. |
| Separate S60 clean replay | #264 | **Remove (a)**. Budget replay checks the same six golden walks and adds per-frame probes. | Six walks, 451 inputs. Subsequent budget replay checks the same first-walk hashes and adds per-frame probes. | Preserve golden rows. Retire its separate Rust driver after reconciliation. |
| D60/W60 replay | #270 | **Slim** | Twelve walks, 325 inputs, 337 observations. Budget replay already reuses this adapter. | Promote it to the shared research adapter. |
| Budget replay | #284 | **Keep** | Recorded 18 cells, 10,800 transitions, 869 resets, 305,712 probes and nine publication controls. No evidence yet of comparative mutant detection. | Retain shared runner and results. Defer more walk-policy machinery. |
| Walk build, capture, verify, probe and control recipes | #246, #254, #260, #264, #270, #284 | **Slim** | Six directories, 39 changed files, 3,741 added lines. Repeated local testbed paths, binary pin checks and publication logic. | One generation recipe, one replay recipe, one negative-control recipe. Preserve independent evidence files. |
| Experimental-check inventory | #250 | **Remove (a)**. Superseded by the promotion rules and individual open issues once outstanding violations are transferred. | Snapshot ends at `caff28af`, before the reviewed baseline. Includes stale pending work. Promotion requirements already live in AGENTS.md. | Keep unresolved violations as issues and delete the snapshot. |
| Factored transition design | #263 | **Slim** | 414 lines, zero implementation or measurements. Proposed half-memory target permits 1.25× experimental wall time. | Keep two benchmark cases, equivalence obligations, stop conditions and the prohibition on default slowdown. |
| Translation and lowering inventory | #271 | **Keep** | Pinned 264 accepted models. Only 188 pass proved lowering. Of 151 requested temporal properties, 41 fail translation. | Keep inventory, generator and negative controls. Remove repeated narrative tables elsewhere. |
| Lowering-six investigation | #290 | **Slim** | Eight action pairs from six models. 1,380 additions including replay machinery and historical inputs. F0020 records deferred fresh coverage in #285. | Keep reduced semantic fixtures and two genuinely structural failures. Share replay with alias controls. |
| Temporal refusal inventory | #295 | **Slim** | 2,569 additions. Covers 41 refusals across 33 models plus five successful translations. Requires 23 fixture pairs and four independent probes. | Preserve named requests, boundary cases and dispositions. Reduce duplicate export snapshots and historical review replay. |
| Temporal tree-sitter-scope and `check-older-once` recipes | #295 | **Remove (a)**. One-time migration checks with no continuing production or CI caller. | Historical checkout and pre-rename checks. No ordinary production or CI caller found. | Archive the migration evidence with the originating commit. |
| Proof roadmap | #275 | **Slim** | 190 lines overlapping F0019, F0020 and the subsequent fragment design. | Keep the ordering and explicit unresolved guarantees. |
| First proof fragment | #287 | **Keep** | Defines independent obligations for translation, preservation and released answers. Addresses the central trust boundary. | Remove repeated inventory prose. Keep acceptance criteria. |
| Proof-roadmap decisions and function-summary ledger | #292 | **Slim** | F0023 contains the accepted dependency rules. Roadmap repeats them. No implemented request kind. | Keep decisions in F0023 and link from the roadmap. |
| Unbounded inference and liveness archive | #151 | **Remove (b)** | 128 files, 13,062 additions, 35.1% of the entire cut. Includes 34 generated certificates totaling 6,155 lines. Explicitly unscheduled. No `--infer` implementation. | Retain a short decision record and immutable commit reference. Remove historical tables, certificates, scripts and extended plans from main. |
| Historical `engine_hot.py` and function inventory | #151 | **Remove (b)** | Regex-based function inventory, 335 recorded lines. The plan itself records deferred regeneration. No active CI invocation. | Archive alongside L0. Recompute against the actual implementation base if work resumes. |
| OCaml weak-slot and blind ephemeron models | #272 | **Slim** | Two related investigations. Recorded cold medians of 77 and 68 ms for two blind counterexamples at `e711ec2`. Broader historical checks reached 31.48 s. These are workload timings, not performance deltas. | Keep the smallest demonstrators and unique mutator-side case. Archive the expanded study. |
| OCaml real-runtime instrumentation | #281 | **Slim** | Real runtime reproduction adds evidence beyond model agreement. Two patches duplicate the pause mechanism. | Keep the hook and separate CAS delta. Retain one replay per schedule. |
| C4 sign-off, review cases and source obligations | #261 | **Keep** | Human verdict and explicit limits on translation and preservation. F0019 contains concrete fairness and guard-order cases. | Keep signed evidence and semantic examples. |
| C1 sign-off | #274 | **Keep** | Human verdict explicitly limited to selected models and stated assumptions. | None. |
| Review checklist | #266 | **Slim** | Mandatory 104-line guide overlaps AGENTS.md and REVIEW.md. Repeated “Why it matters” prose contributes little to execution. | Keep lane-specific counterexamples and acceptance criteria. Link shared policy once. |
| Fix-round process | #291, #293 | **Slim** | Reviewer ownership of blocking decisions is useful. Automatic advisory intervention after two rounds adds coordination independent of remaining risk. | Keep blocker classification and escalation for disputed requirements. Remove fixed round counting. |
| Claim packet refresh and proposed public copy | #277 | **Slim** | `docs/review/findings.md:112` still calls M2 pending. The public draft remains pinned to `b6941261`. | Preserve reviewed excerpts, external pins and human explanations. Generate or delete parallel status narratives. |
| Expanded root README and JSONL example | #279 | **Slim** | 340 added README lines. Repeats effects, agent-loop and proof-boundary documentation. | Keep installation, one runnable example, the guarantee boundary and links. |
| Historical handoff deletion | #154 | **Keep** | Already removes 508 lines. Three remaining Markdown references include `docs/review/findings.md:153`. | Keep deletion. Replace stale references with immutable historical links. |
| Fairness-view design | #294 | **Keep** | Four discriminating cycles plus evaluation-error examples. Explains why a list-only consumer can accept a failed view evaluation. No runtime cost landed. | Keep counterexamples and proof obligations. Fold implementation routing into F0019. |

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

