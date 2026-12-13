# Spock 0.17 inventory

**Use `5e74e1c` for whole-tree conflict estimates.** The performance reference
is a shared snapshot, but Vrai imported more changes afterward. The target
also goes beyond the release tag. In particular, the tag lacks the new test runner.

| Pinned input | Value |
|---|---|
| Vrai origin/main on 2026-12-12, subtree `spock/` | `68c866b25fc90dd28d6ae40cca40176ce58627d0` |
| Performance reference, 0.15.0 | `e8cf7034b34d8b755793f15f5ba43c8313d893c9` |
| Later whole-tree import, 0.15.0 | `5e74e1ce6193b9cd7208ac11952cffbc5475f43f` |
| v0.16.0 peeled commit | `d0c9d4501b0873ec6705ec94af1e9666d6ae63e1` |
| v0.17.0 peeled commit | `43eac45ed70fa17f063b2670107b8b53f637ad7b` |
| Upstream target, 0.17.0 | `53d7304e4dc959c2cdd231c42d91583f27237dcc` |
| Rust | Edition 2024, minimum 1.90 in Cargo.toml, CI and release use 1.100.1 |
| Upstream formal/TypedTLA | `leanprover/lean4:v4.36.0` |
| Cargo.lock format 4 | Git blob `6b4811eb4b34c5342e4961c2685cd3be79251462`, SHA-256 `b3a7cd92a3302da0bbd61b52bbfb5da6b0b7bbe7845a37c7b5c46da7460e9686` |

## Provenance and predicted conflicts

Vrai records single-parent imports, so Git has no cross-repository merge base.
Vrai `114f17fa` names `e8cf703` and matches all 4 files changed in that commit.
Vrai `c83c8767` then names `5e74e1c`, 3 upstream commits later. Of 9 changed
paths, the Lean files and reduction harness match exactly (5), while
`coi.rs`, `por.rs`, `search.rs` and engine `tests/traits.rs` differ.
Vrai `57d75b34` separately took trace packages from `8e2da93`.

| Upstream range | Commits including merges | Net paths |
|---|---:|---:|
| Performance reference to v0.16.0 (`d0c9d45`) | 31 | 146 |
| Later import to v0.16.0 (subset above) | 28 | 142 |
| v0.16.0 to v0.17.0 (`43eac45`) | 90 | 658 |
| v0.17.0 to target | 6 | 42 |

| Base to pinned tips | Upstream | Vrai | Both | Same result | Divergent |
|---|---:|---:|---:|---:|---:|
| Performance reference | 732 | 781 | 157 | 47 | 110 |
| Later import | 728 | 776 | 152 | 43 | 109 |

Compare tracked paths by mode, type and object ID, counting moves as delete/add.
The 43 identical results are plugin additions. Of the 109 candidates, 94 are
dual edits, 11 divergent additions under `plugins/`, 3 upstream deletions
under `npm/vitest-spock/src/{adapters,trace,types}.ts` and 1 Vrai deletion
of `.github/workflows/ci.yml`. Textual conflicts may be fewer.

| Divergent paths by crate (including tests) | Count |
|---|---|
| spock_engine / spock / spock_types / spock_smt | 28 / 11 / 10 / 9 |
| spock_gpu / spock_syntax / spock_ir | 6 / 6 / 4 |
| spock_lsp / spock_trace / spock_report / spock_wasm | 2 / 2 / 1 / 1 |
| Outside crates | 29 |

## Change map

Representative commits and files below. Crate paths omit `crates/` and `src/`.
The last column identifies review points, without deciding feature admission.

| Area | Upstream evidence | Vrai interaction |
|---|---|---|
| Parser | `0a7df57` patterns, guards, Result and `?`, `fbd3b4b` canonical `fn` closures, `fee9662` ghost fields, `5ef8e53` tests in spock_syntax/{lexer,parser,ast,formatter/printer}.rs | Binding and generated-name hygiene across imports, effect and trait syntax |
| Checker | spock_types/lower.rs and lower/{defunc,generics,hofs,traits,ghost,try_op}.rs. `796131b` closure conversion, `7e4041a` inference, methods and relations, `3175700` guards and isolation, `2265f9f` hygienic ordered hoisting | Trait resolution and laws, handler checks, effect ordering, contracts, imported names and temporary capture |
| IR | spock_ir/{lib,value,validate,sroa,coi}.rs. `0cae2fc` text, `40c4586` floats, `70cd2a6` rationals, `674263e` field updates, `c9473af` relational join | Checked arithmetic and evaluation order, effect and contract metadata through rewrites |
| Engine/search | spock_engine/{report,compile,search,por,vm,vm/native}.rs, spock_ir/coi.rs. `5e74e1c` reduction fixes, `620a9c9` COI/POR default on, `191e261` split initialization, `6892a56` error preservation, `aafb570` ghost/range slicing, `3f3c690` stutter and scope fixes | Preserve exact default across entry points (upstream `--exact`), observable effects, handler failures, checked arithmetic and evaluation order |
| CLI | spock/{main,generate,test_cmd,daemon_cmd,mcp_cmd}.rs. `bbc6e0f` added `--json-out`, `19e156e` replaced it with JSON streams, `8adcd01` daemon/MCP, `5ef8e53` runner, `53d7304` DST | Imported models and contract verdicts. Keep check grading and generate separate |
| Suite | spock/suite/{mod,select,report}.rs, tests/check_suite.rs. `620a9c9` selection formatting, `19e156e` JSON diagnostics and notes on stderr | Imported trait model selection and contract expectations. Check options flow from main through unchanged suite/run.rs |
| Cache | spock_cache and spock_check/lib.rs unchanged. `620a9c9` changes default reduction bits in report keys. `8adcd01` adds spock/daemon/server.rs with spec/model/root key and entry fingerprint | Check import invalidation and separation of exact, effect and contract results |
| Traces | `dbce646` optional Turmoil in spock_trace/turmoil_runner.rs, `143af1f` floats, `55d379b` fractions, `8adcd01` check/gen/drive in spock/trace.rs and spock_types/trace.rs | Effect operations, handler observations, checked values and ordering across Vrai drive adapters |
| Exporters | `620a9c9` spock_oracle/raw.rs probes exact mode. `70cd2a6` spock_report/json.rs and IR. `5ef8e53` syntax AST | Vrai-only tools/spock/{ast_dump,ir_dump}.rs copied by CI, spock_types/examples/{ast_dump,surface_ast_dump}.rs for source graphs. Preserve imports, pre-rewrite names, traits, effects and contract IR |
| Toolchain/deps | Cargo.toml, Cargo.lock, crates/spock/Cargo.toml. `f9b4b54` tear_spock, `d0c9d45` and `43eac45` releases, `8adcd01` adds spockd, notify, jsonrpc-core, rmcp and Tokio | Shared build and serialization dependencies across all areas, no direct language rule |

## What upstream spock test does

Source inspection of spock/test_cmd.rs, spock/specs.rs and spock_types/tests_check.rs.
Vrai currently exits 2 and suggests `check`. Enabling this command still needs CLI tests.

| Boundary | Target behavior |
|---|---|
| Discovery | Recursive `.spock` paths (default `./spec`). Resolve file-local `test name { … }` blocks and `..base;` inheritance before filtering by name, runtime or mode. `--list` skips execution. |
| Inputs | Require model, runtime and entry. Accept args, faults, strategy, shrink, coverage and expect. Default 100 seeds and 100 steps. Override with `--seeds` or replay `--seed`, plus `--steps`. Load model with optional import `--root` and open an engine session. |
| Launch | `--entry-bin` then `SPOCK_ENTRY_BIN_*` then `--runtime-cmd` then runtime dispatch. Rust builds a Cargo bin or example. Exec runs the entry directly. |
| DST (default) | Persistent worker receives JSON run requests with entry, seed, steps and faults. Read NDJSON until `__spock_done` or EOF. `__spock_error` fails the run. At EOF a nonzero worker exit fails immediately only for an empty trace. A nonempty trace still goes to validation (`crates/spock/src/test_cmd.rs:418-424`). |
| Plugins | Look for `spock-dst-<runtime>` beside the CLI, in its parent directory, then on PATH. JS, Python, Go and BEAM have fallbacks (Node/Bun, Python, go run, Mix). Bun uses the embedded JS route. Other runtimes need a plugin or override. |
| Drive | Reset the driver per seed, choose enabled steps, check responses and optionally shrink failures. JS/Bun and Python run entries directly in this mode. |
| Results | Human results on stdout and summary on stderr, or `--json` pretty array of listings or results with expected/actual, pass flag, timing, seeds, coverage and optional shrink, replay and detail. Errors can still be plain stderr. Strict aggregate coverage skips explicit `--seed` replay. |
| Exit | 0 for listing, no matches or all expectations met (including expected failures). 1 for any failed result including load or launch errors. 2 for malformed override mappings during execution. 150 for discovery, parse, resolution or invalid mode errors. |

**Zero-seed caveat.** Test declarations require positive counts, but the CLI
accepts `--seeds 0`. After setup succeeds, DST can pass with `coverage = partial`
and `expect = ok` without starting a worker. The empty sweep skips every seed
and grades the result as `ok` (spock_types/tests_check.rs:373-386 and
spock/test_cmd.rs:46-48,342-347,523-528,585-591,1177-1182).

Run `just upstream-inventory` with Python 3.11+ and the local mirror at
`~/.local/share/vrai-evidence/spock-upstream.git`. `just upstream-inventory detail`
adds all commit subjects and paths (merge diffs against first parent) and both
path comparisons in upstream/Vrai order. Both modes verify the peeled tags
before reporting and use the pinned commits for all ranges.
`just upstream-inventory-test` checks displaced tags in disposable mirrors.
Source inventory only. No Spock builds, runtime tests or merge.
