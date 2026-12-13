# Experimental search proxy for #40

**Verdict pending.** The site audit supersedes the earlier census at `99481c3d` and the exactness results and timing draft from `244260a1`. The corrected proxy needs hosted exactness and timing before any performance claim.

Pinned base `33147af261c6b7a68e03afc0343b63aaf90293b6`. The local census and live fixture used a cached, unoptimized test link on an Apple M4 Max, macOS 27.2 arm64, Rust 1.97.1, binary SHA-256 `95ba8f6d8ae01d2248c3218e634726b7bbabf63c4b2838a3af74201ad013391c`. The hosted report records its own release digest and machine.

## What the arms compare

The proxy loads the normal bound Rust program. It counts corresponding expression sites before any Lean function inlining. The site rules come from [typed methods](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L931), [seqElems](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L383) and [lowerE](../../formal/Pipeline/Pipeline/IR/Lower.lean#L211).

- Rust gives the generated length, zero and equality in [is_empty](../../spock/crates/spock_types/src/lower.rs#L3960) the same span. Only sequences need a guard there. A written `len() == 0` still counts. Map length counts the cardinality of its keys.
- Both arms expand `elements()` into one receiver binding and a comprehension. The guarded arm concatenates the empty sequence before computing the upper bound and again before each indexed read. MultiPaxos contains six such expressions and Sailfish one. Both arms also share the map length expansion. Where these rewrites change the plain program, exactness includes an extra search of the untouched native program.
- For direct `one_of(maps(d, r))` choices, both arms follow [trOneOfMaps and trPicks](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1294). The proxy resolves model constants, integer ranges and scalar literal sets. CF1s binds `N = 4`, so both arms pick four values and update an empty map in key order. Only the guarded arm guards those four writes. The report requires a native comparison for CF1s. Action-local keys in Bakery and Game of Life remain unresolved in the empty environment, so both keep the map choice. MultiPaxos uses `maps` in a quantifier and keeps the set.
- Map reads and writes bind the map and project the result of a strict pair with its keys. Exposing fused update paths in the guarded arm can affect JIT optimization. Set cardinality subtracts the empty set. The pass rejects unrecovered sequence writes, map removals and nonempty map literals. None occurs in the panel or scaling candidates.

This measures guard overhead on the Rust program. It cannot establish whole-graph agreement, model-entry lowering or packaging in [F0019 D1b](../../docs/F0019-surface-semantics.md).

## Checked census

`just settle40-check` checks the typed comprehension, map choices, method distinctions, all 14 models, the control, nine scale candidates and synthetic publication cases under `PYTHONOPTIMIZE=2`. The base panel has 503 static sites. All candidates have their parent model's counts.

|Model|Map read|Map write|Seq len|Seq read|Set card|Total|
|---|---:|---:|---:|---:|---:|---:|
|tcommit|8|3|0|0|0|11|
|two_phase|4|4|0|0|0|8|
|paxos_tiny|22|7|0|0|1|30|
|vote_proof|6|3|0|0|1|10|
|game_of_life|3|0|0|0|1|4|
|paxos_small|22|7|0|0|1|30|
|bakery|44|25|0|0|0|69|
|lamport_mutex|33|22|2|0|0|57|
|multi_paxos|36|12|15|10|13|86|
|sailfish|9|3|5|4|0|21|
|paxos_commit|11|8|0|0|0|19|
|cf1s_folklore|24|13|0|0|0|37|
|slush|20|17|0|0|8|45|
|boulanger|49|27|0|0|0|76|
|control|0|0|0|0|0|0|

The singleton [choice fixture](choice.spock) produced both expected initial maps in native, plain and guarded IR. The typed tests also check all four CF1s picks and writes, the empty domain and the unchanged local-key fallback. Corpus searches remain pending.

`just settle40-live` observed `Ok` versus `Undefined` on the ill-typed fixture. Plain length counts one map entry. Concatenation exposes both words and the enclosing index fails at 2. This shows a live guard effect. The native concatenation itself trusts the declared type.

## Hosted checks for delivery

The temporary workflow gates measurement on `just settle40-check`. Then `just settle40-time` runs the live fixture and the full `just settle40-diff` logic once as warm-up, preserving `diff.json`. Both arms and both worker counts must agree on verdict, distinct, generated and depth with no unchecked properties. Calibration targets MultiPaxos (two writes or higher MAX_BALLOT) and Boulanger (higher MAX_NAT), selecting the first one-worker guarded run in 30–120 s per model. Each selected size also passes exactness.

Seven uncached release searches per arm alternate the starting arm. Timing includes engine check and JIT. Peak RSS covers the child. The individual bar requires both >15% and >0.25 s slower. The geomean bar is >5% for plain medians ≥0.25 s excluding the control.

The report checks each expected name, entry and source SHA-256 once at 1 and 4 workers, including the calibrated choices. A complete run yields `time.json`, `time.md` with counts, medians, all times and verdict, and an unposted `issue-40.md` for Josh. Incomplete calibration or a control over the bar prevents a draft. Delivery owns the single reviewed push, runner selection (Jog or `CI_RUNNER=ubuntu-latest`), results update and workflow removal before any PR.
