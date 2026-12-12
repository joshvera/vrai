# Experimental walk dispatch for #200

This is a clean-model generation preflight for the [panel note](../../docs/research/walk-panel.md).
It makes no claim about driver replay, mutant detection, policy quality or Lean.

## Which release?

The two existing executables matched the note's SHA-256 values exactly.
On clean Paxos at seed 100000000 the debug executable accepted explicit
uniform and stopped after 16 steps with no moves. The old release exited 2
with `unexpected argument '--uniform' found`. Its help required a seed and
lacked both uniform and weight reporting. That interface is consistent
with the source before bfbd99fa2401f338231007ab30e3a001f2727a9f, which
introduced both options in [walk_cmd.rs](../../spock/crates/spock/src/walk_cmd.rs).
Neither old executable has verified source provenance.

## Reproduction

Use this directory's justfile. Pass the same fresh absolute scratch directory
to the recipes. The scratch directory must exist and be outside both repos.

* `inspect` takes absolute debug and release executable paths for the historical
  comparison. `uniform` takes scratch and an absolute executable path for the
  single Paxos probe. Neither recipe builds.
* `prepare` takes scratch and optionally the local testbed path. A private
  bare clone borrows objects from the read-only testbed and owns the detached
  checkout. Keep the original object store available until capture finishes.
* `release` takes scratch. Run it once. It exports the pinned Spock tree
  from Git and builds offline with the lockfile and Rust 1.97. This run
  used rustc 1.97.1 (8bab26f4f), aarch64-apple-darwin. The digest identifies
  this build, with no bit-reproducibility claim across build directories.
* `test` runs the policy and failure cases. `capture` takes scratch and
  the required flag `--experimental`. Use the untouched output of
  `release` in that scratch directory. Capture prints JSON Lines only after
  every comparison succeeds. It never rebuilds. Discard scratch after use.

Each walk clears SPOCK_WALK_ARGS and SPOCK_VM. D60 requests explicit
uniform. W60 uses the CLI default and must match successful weight reporting
including all four calibration scores, goal count and winning vector.
[W60](../../spock/crates/spock/src/w60.rs) maximizes the minimum then the sum,
breaking ties in order uniform, inverse, iterated, goal_path. A calibrated
uniform winner has an empty vector. A fallback field, missing calibration,
unknown policy, failed process or mismatched report aborts capture.

The [capture](walks.jsonl) starts with pins and run settings. Each model
header hashes the raw spec files including imports and records W60 selection.
Each subsequent walk preserves ordered [action, arguments] pairs after the
initial state. Their SHA-256 covers compact ASCII JSON with sorted object
keys and no trailing newline. Both independent invocations must agree on
inputs, ambiguous indices, count and stop reason. Weighted winners must
also reproduce via explicit weights. Uniform winners must match D60.

## Observed results

The pinned release accepted explicit uniform on all three models. The first
Paxos D60 inputs matched the debug probe exactly. The historical rejection
is specific to the older CLI surface. Release optimization alone does not
explain it.

| Model | W60 winner (min, sum) | 100000000 D60 / W60 | 200000000 D60 / W60 | Both policies stopped at |
|---|---|---:|---:|---|
| paxos / three_ballots | inverse (9, 3019) | 16 / 16 | 11 / 12 | no_moves |
| two_phase / three_rms | goal_path (25, 3150) | 5 / 10 | 7 / 8 | no_moves |
| kvs / small | uniform (58, 5969) | 60 / 60 | 60 / 60 | limit |

Paxos broke a tie with iterated. KVS broke a tie with goal_path and
matched D60 byte for byte on ordered inputs at both seeds. Both other
models differed across policies at both seeds, even for equal lengths.
No fallback or ambiguous step occurred.

One locked release build succeeded with a future compatibility warning for
block 0.1.6. Five unit tests passed. The experimental capture ran with
invalid parent overrides (SPOCK_VM=invalid and SPOCK_WALK_ARGS=--bogus).
All 24 walks across 12 cases agreed within repeats. Three weight reports
and four additional explicit-vector walks matched. No cases skipped.
Capture SHA-256 is 8e044dfc23f7b4b022aa85d18f77d7d4ea3f14dd5e8a23e78e9493d815446487.

## Shortcuts

No requested dispatch case deferred. The broader #200 controls in the
panel note remain open, including strict driver replay and the other arms.
No campaign or Lean build ran. GitHub DNS failed, so the Vrai pin is the
local origin/main and remote freshness and review status are unverified.
