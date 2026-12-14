# Experimental invocation binding (#273)

The sole successful output is **bound only (no verdict)**. It means the
captured bytes match one independently specified request, two pinned tools
and a trusted collector receipt. Nothing here establishes safety, validates
a violation, authenticates a release or changes Spock's search.

## Inputs and scope

* [request.json](request.json) fixes the one admitted input before collection.
  It uses the #175 [F0023 key](../../docs/F0023-property-ledger.md) and #177
  [witness identity](../../docs/witness-replay.md). The entry is
  `specs/lost_update.spock`, with root `specs`, one file and no imports.
  The declaration is `one_proc` with `Proc = {a}`. The sole requested claim is
  the invariant `lost_update` / `State::no_lost_update`. Spans are zero-based
  half-open UTF-8 byte ranges. The binding digest covers the declaration
  entry as in [the inventory](../../ci/props_inventory.txt).
* The profile fixes exact graph and CLI IR bytes. The tests also compare
  the graph with [GenG](../../formal/Pipeline/Pipeline/Surface/GenG/LostUpdate.lean)
  after clearing its root as in [M0](../../ci/witness_m0.py), and sorted IR
  with the independent [ir_dump](../../tools/spock/ir_dump.rs) digest from
  the [translation inventory](../translation-gaps/evidence.md). The manifest
  always covers the original bytes. Changing the request, even to another
  well-formed profile, requires reviewing and updating the admission pin.
* Effective settings follow the pinned code. [check](../../spock/crates/spock/src/main.rs)
  and [suite](../../spock/crates/spock/src/suite/run.rs) select explicit
  search with one worker, no config, cache, GPU, reduction flags or distinct
  limit. The complete child environment selects the VM and disables SROA,
  packing and flat layout. See the engine's [backend](../../spock/crates/spock_engine/src/lib.rs),
  [search](../../spock/crates/spock_engine/src/search.rs),
  [seen set](../../spock/crates/spock_engine/src/seen.rs),
  [layout](../../spock/crates/spock_engine/src/compile.rs),
  [arithmetic](../../spock/crates/spock_engine/src/rt.rs) and
  [VM limits](../../spock/crates/spock_engine/src/vm.rs). These settings are
  inferred from the pinned implementation and overrides. Only the plain
  seen set and report fields are directly observable. Internal compilation
  and VM optimizations still require trust.

## Reproduction and hosted handoff

Run these recipes here with Python 3.10+ and just. Use absolute paths for
the executables and new paths under a private parent for all outputs.
The recipes opt in with `--experimental`.

1. `just test BUILD SPOCK AST SCRATCH` exercises fresh captures, real
   two-process and budget controls and resealed substitutions. Retain
   SCRATCH, including `controls/`, the raw runs and each rejected case.
2. `just capture BUILD SPOCK AST OUT RECEIPT` creates OUT exclusively and
   issues RECEIPT separately after checking the capture. A failed attempt
   may leave diagnostic files. Use fresh paths on the next attempt.
3. `just verify BUILD SPOCK AST OUT RECEIPT` takes the original independent
   inputs and the current trusted receipt. It reads both executables without
   running them. A missing input, ambiguous report or mismatch fails closed.

**Local provenance.** BUILD can be [local.json](local.json) with the exact
[walk-s60](../walk-s60/README.md) release-profile executable and the
[translation-gaps](../translation-gaps/evidence.md) debug `ast_dump`. They
come from different revisions. The archived CLI reports `(unknown)`. Only
that specific local build record is admitted with this version string.
Its revision comes from the build record. Neither pin authenticates a release.

## Experimental hosted reproduction

A push to `codex/evidence-273` alone triggers the [read-only workflow](../../.github/workflows/invocation-binding.yml).
It checks out the pushed pilot and a separate full repository at
`7ec8ff3e15a7bc481f47def366422fc67339653e` on GitHub-hosted Ubuntu 24.04.
Neither checkout persists credentials.

* `just hosted-prepare` checks both revisions and clean trees, the base
  history, request pin and source agreement. It reserves a fresh private
  runner directory. `just test-hosted BASE PILOT SCRATCH` exercises Git
  abbreviation length, path separation, missing pins and archive failures.
* `just hosted-build` builds Spock and `ast_dump` with locked Rust 1.97
  release builds using an empty Cargo home and target. No binary cache
  participates. It checks the context again and hashes the tools before
  the first invocation. The expected version uses the base checkout's own
  Git abbreviation, just as [build.rs](../../spock/crates/spock/build.rs)
  does. The observed CLI version must match in full. The build record
  uses `hosted-pin`. Only standalone executable distribution is modeled,
  so release and executable digests must coincide.
* `just reproduce ROOT` runs the three recipes above with conflicting
  parent settings to exercise environment isolation. It requires the
  two-process and budget controls, captures and verifies a fresh run, then
  checks that the CLI rejects a resealed prior report for the receipt
  mismatch. A failing command fails the job even when logs are piped.
* `just pack ROOT` retains diagnostics after a failed build or experiment,
  provided preparation succeeded. It refuses links and special files.
  Only successful packaging enables the two fixed upload paths. The
  reference archive holds checkout and run identity, independent build
  pins and the collector receipt. The evidence archive holds logs,
  controls and the capture. Failed jobs may have partial archives.
  Neither archive includes executables, checkout metadata directories
  or the Cargo home.

For review, match the pushed SHA, run ID and attempt in both artifact
names to the successful job. Check the tar digests in its log. Retain
the reference archive independently of the capture. Reverification
requires the same executable bytes. The hosted build and archived hashes
provide no release authentication.

## What the receipt establishes

The collector generates a fresh random 256-bit ID. In one new directory
it stages the source, checks the version and graph, exports IR with the
same CLI, then performs one search. The CLI's IR export performs no search.
It captures stdout, stderr and process status directly. The only evidence
in this checkpoint is the collector's process observation, including the
empty report trace. No state certificate exists. The strict v1 report
requires one actual `ok` result, empty unchecked list, consistent grading,
exit zero and the known small search profile. Matching `expect` alone
cannot qualify. Counts can detect drift but cannot prove completion.

`manifest.bin` starts with framed `vrai/invocation-binding/1` and framed raw
run ID. Each frame starts with its unsigned 64-bit big-endian byte length.
Next come the fixed artifacts in lexicographic order, each with a framed
UTF-8 name, 64-bit big-endian byte count and raw SHA-256. The build record
binds the independently rehashed tools. The verifier reconstructs the whole
manifest from the fixed inventory. RECEIPT commits to its SHA-256 and run ID.

**Trust boundary.** Keep the current receipt on a trusted channel outside
OUT. Never recover it from the bundle under test. Anyone can reseal a
manifest. Replacing both the receipt and capture, or selecting an old pair,
defeats freshness. Identical report bytes have no distinguishable origin.
Trust the collector, filesystem isolation and stable tools throughout,
the build records, SHA-256, Python, OS and hardware. Trust parsing, export
and agreement between the separate export and search processes pending
#248 and #249. No Lean proof or axiom audit runs here.

Other models (including `two_procs`), imports, fairness (#255), unknown
settings, other backends, budget stops and incomplete results remain
unsupported. Independent High review and hosted checks are pending.
Certificate closure, removing a required successor and comparing costs
with direct Lean validation belong to the next checkpoint.
