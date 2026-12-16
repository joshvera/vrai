# Keep protocol pilot runner ledger

Count aggregate hosted Linux job time for pilot workflows, including setup,
log scans, failed attempts and cancellations. Independent checks triggered by
repository pushes are outside this ledger. Times below are seconds.

| Run | Seconds | Outcome |
|---|---:|---|
| [49849060909](https://github.com/vrai-lang/vrai/actions/runs/49849060909) | 549 | M0 passed |
| [49889791159](https://github.com/vrai-lang/vrai/actions/runs/49889791159) | 322 | Performance setup failed, retry cancelled |
| [49890965837](https://github.com/vrai-lang/vrai/actions/runs/49890965837) | 218 | Cancelled for harness corrections |
| [49891497324](https://github.com/vrai-lang/vrai/actions/runs/49891497324) | 465 | Setup failed, retry cancelled |
| [49893062250](https://github.com/vrai-lang/vrai/actions/runs/49893062250) | 5,781 | Paired performance passed |
| [49890231614](https://github.com/vrai-lang/vrai/actions/runs/49890231614) | 6,633 | Corpus timed out |
| [49891503934](https://github.com/vrai-lang/vrai/actions/runs/49891503934) | 6,680 | Setup failed, retry timed out |
| [49913262625](https://github.com/vrai-lang/vrai/actions/runs/49913262625) | 5,802 | Partial corpus retained |
| **Before final D3 dispatch** | **26,450** | **7h20m50s** |

## Final D3 plan recorded before dispatch

Josh authorized two additional runner-hours for one final full-corpus D3
comparison. The aggregate cap is now **10 hours (36,000 seconds)**, leaving
9,550 seconds (159m10s). See [the deviation log](DEVIATIONS.md).
No retry, even for a partial comparison.

Build the pinned base 2877d8fb and the branch head once. Verify both binary
digests in every shard. Run four independent jobs with fail-fast disabled.
For each engine, sort distinct (file, model) keys separately within the
oracle and additional sets. Assign zero-based even positions to shard 0
and odd positions to shard 1. Check the model-free ring_spec library
separately in shard 0 of each engine, outside all model denominators.

| Engine | Shard | Oracle | Additional | Total models |
|---|---:|---:|---:|---:|
| JIT, four workers | 0 | 90 | 57 | 147 |
| JIT, four workers | 1 | 89 | 57 | 146 |
| VM, one worker | 0 | 90 | 57 | 147 |
| VM, one worker | 1 | 89 | 57 | 146 |

Keep 120 seconds per binary invocation and compare exits and complete JSON
except top-level seconds. Retain both sides even on failure. Timeouts,
unsupported diagnostics and missing results cannot establish equivalence.
The earlier standalone baseline, lint and performance results remain separate.

Job ceilings are 3 minutes for registration, 32 for the shared build,
4 × 27 for comparison and 15 for the log scan. The maximum is 158 aggregate
minutes (9,480 seconds), leaving 70 seconds under the revised cap.
