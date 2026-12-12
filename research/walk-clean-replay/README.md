# Experimental clean S60 replay for #200

All six frozen walks reset successfully and replayed all 451 ordered inputs.
Spock matched 457 lines including initial states. Replacing only the first
post-step state with the driver's reset observation gave exit 14, divergence
on line 2 with one matched line and a state difference, in all six cases.

| Model | Seed | Taken | Matched with reset | Probe domain | State/input checks |
|---|---:|---:|---:|---:|---:|
| three_ballots | 100000000 | 22 | 23 | 24 | 552 |
| three_ballots | 200000000 | 17 | 18 | 24 | 432 |
| three_rms | 100000000 | 9 | 10 | 17 | 170 |
| three_rms | 200000000 | 7 | 8 | 17 | 136 |
| small | 100000000 | 299 | 300 | 39 | 3510 |
| small | 200000000 | 97 | 98 | 39 | 507 |

[Results](replay.jsonl) hash each full driver trace as a compact, sorted-key
JSON array including reset. Input hashes use the [stream audit](../../docs/research/walk-streams.md)
convention. These are local binary observations only. The 600-transition
budget, mutants, timing and policy comparisons are outside this experiment.

## Pins and reproduction

Use this directory's justfile. The local Git object store must contain
base origin/main `a63bc5fc523e67136132cf4186d6dea31bd1db3e` and S60
`d9c13aa58cb27b7a1b2c890fc83a3a06b3eac7f1`. Git reads disable replacements.
The runner verifies the S60 file, its dispatch pin, and spec and import bytes.

1. Run `build` once with a fresh private directory under /private/tmp and
   optionally the testbed repository path. It exports testbed
   `3c672a881c9f5ded920aeb90b56f5dba8e2634f0`, adding only the adapter
   workspace member and its lock entry in scratch. The locked offline
   release build used Cargo 1.97.1 and a single private target directory.
2. Both `replay` and `test` take scratch, the original Spock path, a trusted
   adapter SHA-256 from the build, and `--experimental`, in that order.
   Keep scratch private and unchanged. The runner verifies both binaries
   before and after the batch. This run used Spock
   `1ffaa37dc257495182cc7e61d33aae8a6609c7c0fd82bf468d8497b1a8195cce`
   from the frozen header and adapter
   `db0e505e99bd1db41b9c3c11b12fc84b58da8905fd6d88f051f0b9dd66259457`.
   A new build may have a different digest.
3. Compare the six stdout rows from `replay` with replay.jsonl. Probe counts
   go to stderr. Each walk runs in a fresh process. A zero-step model walk
   configures Driver::init. The adapter observes the driver at reset and
   after each taken action, recording the generated action's round-tripped
   name and arguments. A pristine clone runs harness::replay with strict
   checking, fresh probe history and the eval hooks' Action::all domains.
   Paxos probes cover ballots 0 and 1, while the frozen main path can also
   drive ballot 2. Probe copies never enter the captured trace.
4. Spock checks the capture with strict mode and all fields required.
   The runner compares each complete observation and input with the matched
   behavior, including the reset. It also checks the altered trace's
   diagnostic. No row is published until all cases pass.

## Negative evidence

The separate base checkout with the initial runner (accepting a clean
matches verdict alone) failed all 12 tests with ValueError not raised.
The same `test` recipe with full validation passed 12/12 under
PYTHONOPTIMIZE=2. Cases cover empty and duplicate inventories, reordered
and type-changed arguments, missing tail, bad reset, partial state, wrong
model, short matched count and behavior, accepted corruption and wrong
divergence line. No cases skipped. The actual driver also rejected empty
input and a duplicate open of t1 (AlreadyOpen), both with exit 1.

## Shortcuts

None. This experimental check has no full-corpus CI or promotion claim.
