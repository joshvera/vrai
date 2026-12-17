# Keep protocol V0 deviations

The [registration](PREREGISTRATION.md) remains frozen at
`216573898c5fdde55ba9002f6775ba6c4f77f207`. Record changes of scope here.

## D3 invoked, authorized by Josh on 2026-12-16 at 19:49Z

The initial-state insert, provisional check and recording in `find_initial`
ran inside the VM callback. The registered reverse delivery order for one
worker requires calling that production logic with an already assigned position.

Josh authorized extracting only that logic on `codex/initial-discovery-boundary`
from `2877d8fb1fcbf30f08e14b1a3279df08bf6a1030`. The extraction must preserve
behavior. Review requires identical verdicts, state counts and complete traces
across the full corpus on hosted CI, plus separate before/after `engine-perf`
measurements with noise reported. The test-only bridge waits for READY.

The [published seal](https://github.com/vrai-lang/vrai/issues/431#issuecomment-7779122315)
predates this change and pins engine source at `13a0872d`. D3 does not change
that pin or any registered hypothesis, metric, bound, control or threshold.

## D3 runner budget extension

After the partial corpus run 49913262625, Josh authorized two more aggregate
runner-hours for one final sharded D3 corpus run. This changes the campaign
cap from eight hours to ten. The [ledger](RUNNER-LEDGER.md) records the
prior spend and shard plan. Stop after that run even if coverage is incomplete.
The frozen registration and comparison criteria remain unchanged.

## V3 source-pin discrepancy, 2026-12-17

Josh authorized resolving the pin. The [V3 plan](V3-PLAN.md) selects the
tested candidate `f0207aa4`. Its engine source differs from the published
seal at `13a0872d`. That revision predates the D3 boundary and test bridge.
Josh chose the independent sealer's [recorded port](https://github.com/vrai-lang/vrai/issues/431#issuecomment-7805687806)
at 12:18:40Z, before V3 dispatch. Both commitments are recorded in the
plan. The original digest and V0 criteria remain unchanged.

## D3 exclusions for [#458](https://github.com/vrai-lang/vrai/issues/458)

The six models below never reach initial-state discovery. The default
[front end](../../spock/crates/spock_types/src/lower.rs#L850-L875)
refuses them before either engine starts. The two binaries pinned by
[run 49936302366](https://github.com/vrai-lang/vrai/actions/runs/49936302366)
were built without `experimental-upstream`. Enabling that feature would
change both binaries and several language rules at once.

| Excluded feature | Models | Why support needs a separate comparison |
|---|---|---|
| Ghost fields | [escrow_ghost](../../spock/examples/escrow_ghost.spock#L6) · `conserved_escrow`, `leaked_fee` | The counters feed a constraint and an invariant. Erasing them changes the search. The example also destructures the state. |
| Generic functions | [generic_pipeline](../../spock/examples/generic_pipeline.spock#L4) · `calibrated_batch`, `unclipped_gain` | Both instantiate `map_seq<A, B>` with a capturing closure. Substituting a concrete helper would test a different input. |
| Struct patterns in `let` | [order_pipeline](../../spock/examples/order_pipeline.spock#L64) · `unchecked_discount`, `validated_orders` | The [binding rule](../../spock/crates/spock_types/src/lower.rs#L5881-L5883) rejects the shared declaration even for the validated path. Rewriting it as projections would change the input. |

The [driver](../../ci/initial_discovery.py) runs both sides on each engine.
Only the listed file and model with exit 150 and the exact pre-search
report count as an exclusion. The comparison ignores only top-level
`seconds`. A changed refusal, a new unsupported model or newly successful
lowering fails the comparison and requires review. Each shard's
`summary.json` separates exclusions from matches and failures.

The six earn zero matches. This leaves 287 of the original 293 models
eligible, including all 179 oracles. The [reported results](RUNNER-LEDGER.md#final-d3-result-blocked)
stand. The later `history_read_index.flat` is appended to the live
inventory without changing any original shard assignment.

`just experimental-d3-exclusions` replays one saved report per model and
tests changed reports. While the original artifacts are available, the
[hosted replay](../../.github/workflows/d3-unsupported.yml) uses
`just experimental-d3-archive` to check all 24 reports across four shards.
