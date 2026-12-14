# Experimental replay of one clock counterexample (#177)

[The inventory](../../ci/props_expected.txt#L636-L637) records a Rust
violation of `real_time_hour_clock.mc` / `State::error_temporal` and an
unsupported Lean checker shape. This directory checks one **new local
observation** of that request under explicit settings. It leaves the ledger
at `unknown`. The original inventory run's witness and provenance are
unavailable here. See [F0023 §8 Q5](../../docs/F0023-property-ledger.md#8-decisions)
and the [witness design](../../docs/witness-replay.md#7-fair-lasso-extension).

## What the report shows

The [raw v1 stdout](evidence/report.json) reports a property violation.
The CLI exited 13 with empty stderr. The [source](../../spock/specs/real_time_hour_clock.spock)
has one model, a positive RHO, one named temporal property and no fairness.

1. The initial state (hr, now, t) = (1, 1, 0) has an allowed hour and
   time and a zero timer.
2. The reported `State::advance(4)` leaves the hour unchanged. Time
   increases by 3 and the new timer is 3, exactly SECONDS_PER_HOUR + RHO.
3. Zero-based `back_to = 1` with absent `back_step` specifies final
   stuttering in [Ending](../../spock/crates/spock_engine/src/report.rs#L262)
   and the [v1 encoder](../../spock/crates/spock_report/src/json.rs#L331).
   Repeating the same advance with zero elapsed time also satisfies Next.
4. For p = (now ≠ 4), the formula is G(p → F G p). The initial state
   triggers the obligation. Every later state has now = 4, so no suffix
   satisfies G p. For this exact two-state shape the violation requires
   **both** an initial time other than 4 and a final time of 4.

[The checker](replay.py) checks those obligations directly from state
fields, action labels and arguments. It accepts only this advance and
final-stutter shape under the pinned request. Missing, ambiguous, incomplete
and unsupported evidence returns `unknown` and exit 1. A checked witness
exits 0. Counts and grading are drift checks only.

## Binding and trust

[request.json](request.json) fixes the source, concrete bindings, claim,
tools, complete child environment, CLI arguments and expected export hashes
independently of the report. Spans are half-open UTF-8 byte offsets. The
binding digest uses the NUL-separated declarations from [the inventory](../../ci/props.py#L190).
The single-file source has the same digest at the base and both tool revisions.
The source digest pins the entire transition relation. The graph and IR
hashes pin separate exports made before the search.

The [manifest](evidence/manifest.json) binds the request, exports, raw stdout
and process result. Following the request pattern of #273 at `a078f769`,
the checker pins the request and keeps the trusted archive digest outside
the evidence directory. It checks semantics before that final digest so a
resealed bad trace has to fail the appropriate obligation. Offline replay
admits only the archived run. A fresh invocation checks its own live output
and compares every field except elapsed time with the checked archive.

Trust the hand transcription of this one source fragment and formula, the
collector, the local [CLI build record](../walk-s60/README.md) and
[exporter pin](../translation-gaps/pins.sha256), stable isolated files,
SHA-256 and the runtime. The CLI reports `spock 0.15.0 (unknown)`. Its
revision comes from the build record. Effective VM, worker and reduction
settings are inferred from those pinned tools and overrides. Export and
search agreement, release authenticity and freshness cannot be established
from the archive. No Lean proof, general LTL checker, fairness semantics,
inline identity matching, other violations or public verdicts are covered.

## Local checks

Use Python 3.10+ and the local justfile. The recipes opt in with
`--experimental`.

* `just replay` checks the archive with the repository source. An optional
  directory argument selects a candidate evidence directory.
* `just test` runs the CLI controls and prints their retained scratch path.
  The wrong-property and broken-step cases recompute the report seal and
  require the specific identity and transition errors. Other controls include
  two valid paths without violations, invalid initialization, loop drift,
  source and settings substitutions, duplicate fields and incomplete reports.
* `just reproduce SPOCK AST OUT` needs the exact two executables identified
  in the request and a new directory under a private parent. It stages the
  source there and retains the graph, IR, report and manifest. No build is
  required. The tool paths are external to the archive.

Local results were 22 tests passed with optimization level 2, zero skipped,
one archive checked and a fresh matching observation even with conflicting
parent VM and worker variables. Both resealed controls returned unknown.
Independent High review remains pending. No corpus run, CI, Lean build or
axiom audit ran for this experiment.
