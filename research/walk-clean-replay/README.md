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
original capture base `a63bc5fc523e67136132cf4186d6dea31bd1db3e` and S60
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
   `d00742c31701fd0fd746261bff497ea1903387484867d47ee815c7b4d8c1386f`.
   A new build may have a different digest.
3. Compare the six stdout rows from `replay` with replay.jsonl. Probe counts
   go to stderr. Each walk runs in a fresh process. A zero-step model walk
   configures Driver::init. The adapter observes the driver at reset and
   after each taken action, recording the generated action's round-tripped
   name and arguments. A pristine clone runs harness::replay with strict
   checking, fresh probe history and the eval hooks' Action::all domains.
   Paxos probes cover ballots 0 and 1, while the frozen main path can also
   drive ballot 2. Probe copies never enter the captured trace. Before
   returning any observation, including on probe copies, the adapter
   decodes it as the generated full State. This rejects missing fields
   before a session peek can treat them as unknown.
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

## Review controls

Both experimental recipes use the same four arguments as `replay`. They
ran under PYTHONOPTIMIZE=2 against the fix for reviewed commit
`1755d39d706c02b42ad71314574277aa8489e1a3`. The new adapter reproduced
replay.jsonl byte for byte.

* `probe` tries just State::phase1a(0) at Paxos reset, first intact and
  then with phase1a omitted from the taken probe. Both versions passed
  the intact probe. The instrumented base accepted the partial observation
  (Pass, one probe), so the control exited 1. The corrected adapter rejected
  the missing field and the control exited 0. To build both together,
  `build` takes an optional third argument, the instrumented base driver.rs
  from a separate checkout with the same probe fixture and the original
  observation serializer. Use its own SHA-256 and the extra argument
  `probe-baseline` for the red `probe` run. This build's baseline SHA-256
  was `1bacea56d67088dc510e844381939ec77e195635bd0a53768b8afe3fc8c7806a`.
* `publication` runs the CLI clean, then runs its entry point in a new
  process with one checker response substituted. The last KVS corruption
  gets its real clean success response. The recipe requires the specific
  rejection, nonzero exit and empty stdout. An optional final directory
  selects another runner. The permissive runner in the separate a63bc5fc
  checkout exited 0 with six rows. Removing the validation call in the
  separate reviewed checkout gave exit 1 with five rows. Both controls
  failed as intended. The corrected CLI exited 1 with zero rows and the
  clean CLI exited 0 with six matching rows, so the control passed.

## Shortcuts

None. This experimental check has no full-corpus CI or promotion claim.
