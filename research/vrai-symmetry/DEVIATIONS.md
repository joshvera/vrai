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
