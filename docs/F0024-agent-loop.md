# F0024: The agent repair loop

[Tally](https://github.com/joshvera/vrai-demo/blob/main/README.md) is an iOS app for counting
offline. Each device submits its absolute count. The HTTP server keeps the maximum for
each device and sums those maxima. If A submits 2 and a delayed 1 arrives, the server
must retain 2. What if the server gets this right and the client remembers 1?

## 1. Josh owns the contract, the agent owns the repair

**Decided (Josh, 2026-12-12)**

Josh approves the model and contract. Before handing a failure to an agent, freeze
the approved [model/sync.spock](https://github.com/joshvera/vrai-demo/blob/main/model/sync.spock),
the selected configuration and bounds, the required observations and the checks for
that run. The agent may repair the failing implementation within that boundary.
If the contract appears wrong, report the conflicting trace and propose a separate
change. Changing the model, dropping an observation or weakening a check requires
fresh approval from Josh. A run under a changed contract answers a different question.

### Experimental Lean statement freeze

Before a proof attempt, Josh selects a Lake package under `formal/`, an importable
module and one or more fully qualified theorem names. For example, run
`just experimental-spec-freeze Cert Cert.Closure LeslieSim.LiveOracle.run_node`.
Keep the resulting `formal/spec-freeze.json` in an independently reviewed commit.
The recipe refuses to overwrite it. An unfinished theorem may use `sorry` when
recording. After the repair, run `just experimental-spec-check` with the original
manifest. A missing manifest, unfinished proof or digest mismatch fails the check.

Lean reads the compiled module and follows constants from the elaborated theorem
types through referenced types, definition bodies, inductive constructors and
recursor rules. SHA-256 covers these terms, the target selection, Lean version,
transitive import edges and declared axiom names. Proof terms may change.
During recording and verification, Lean replays the selected declarations and
their proof dependencies through the kernel. The checker starts from its own
Lean environment and reuses only matching declarations. It rejects unsafe and
partial dependencies that replay would skip. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed axioms at verification. Even an unused new axiom
in the import graph or a new import for a tactic changes the freeze.
Run `just experimental-spec-controls` to exercise the boundary on a disposable
Lake package, including invalid proofs in the target and an imported helper.

Gate compares the complete Git history locally for changes under `formal/`,
including the manifest. It compares a PR head with its merge base and a push
to main with the previous tip. An incomplete comparison blocks the gate.
Removing or replacing a base manifest fails the check.

The CI recipe runs in a clean worktree at the PR base (the previous tip on
push). It takes only regular Lean sources from the head. The package and its
local dependencies must already have matching TOML configuration, manifests
and toolchain pins on the base. A network-disabled Linux container builds the
candidate without access to the checker. After it exits, a second container
runs the base extractor directly with stock Lean and read-only module data.
The host compares the resulting audit and digest to the pin. Run
`just experimental-spec-isolation-controls` on a Linux runner with Docker to
check this boundary. The local record and check recipes assume trusted inputs.

Without a base pin, a new manifest establishes only consistency with the head.
Compare it to the independently retained digest before accepting the first freeze.
Changes to the contract, toolchain or freeze mechanism require separate approval.
The check trusts the workflow, runner, container runtime and image, Lean's
compiled-module reader, kernel and base checker. It verifies compiled declarations.
It does not certify compiler provenance, establish that a Lean statement describes
the deployed program or replace the model and observation checks above.

## 2. Sunday's demonstration includes a client failure

**Decided (Josh, 2026-12-12)**

The existing demo thread owns delivery of the Swift driver, growing and shrinking
the model, one backend repair and one client repair. The client failure is a headline
demonstration because a correct server can hide a broken client.

- **Backend case.** [DEMO.md](https://github.com/joshvera/vrai-demo/blob/main/DEMO.md#L109-L150)
  reports that seed 867 delivers A's 2 before 1. At step 16 assignment replaces 2
  with 1 and loses a count. Restoring the per-device maximum addresses that failure.
- **Intended client case.** With a correct server, the reply to the stale submission
  still says 2. A client that acknowledges the submitted 1 instead of the retained 2
  diverges in `ack` even though every server observation agrees. The intended repair
  reads the device's count from the response. This case awaits independent confirmation.

## 3. Make the guarantees of each configuration visible

**Decided (Josh, 2026-12-12)**

Compose models through named configurations. For each change in scope, specify the
observation projection (which fields remain visible and how they map), what must be
preserved and which guarantees are gained or lost.

[Tally's DEMO.md:81–90](https://github.com/joshvera/vrai-demo/blob/main/DEMO.md#L81-L90)
reports these distinct states for three bounded model checks, before any HTTP calls.

| Configuration | Distinct states | What the check covers |
| --- | ---: | --- |
| `server` | 16 | Submissions alone, including duplicates and stale values. No client state. |
| `fifo` | 2,440 | Two clients and a reliable ordered network. Client acknowledgements and displays now matter. |
| `system` | 5,439 | Loss, retries and reordering. Delivery order is no longer guaranteed. |

For example, project a system run onto `store.counts` and `store.total`. Start at
the server's initial observation. Each delivery must match a server submission for
the same device and value. Local actions and drops must leave the store unchanged.
This is an example preservation obligation. Shrinking to that view loses the ability
to detect the stale acknowledgement. Growing back restores that check but requires
observing the clients again. State counts alone establish no preservation result.

[F0013](F0013-composed-semantics.md) relates step and temporal semantics.
[F0019](F0019-surface-semantics.md) describes model entries and refinement.
Automatically enforcing these obligations across configurations remains future work.

### Historical evidence from bounded Tally composition

The [#221 experiment](https://github.com/vrai-lang/vrai/pull/221) compared
[one pinned model](https://github.com/joshvera/vrai-demo/blob/da4931ad03b810457f62f8916c62d5cfbbe9c7b9/model/sync.spock)
with two devices, counts 0 through 3, Tally storage and a lossy network.
It checked 5,439 system states and 37,300 edges against 16 server states
and 128 edges. Every initial image and successful prefix matched, and
the server's `exact_tally` implied the system's under the fixed map.
The map included delivered history as well as the visible store.

Both models still passed their own checks in four negative controls.

| Change | Shortest prefix that broke the map |
| --- | --- |
| Refuse stale submissions | Six steps. A increments and sends twice, then delivers 2 before 1. The last delivery needs a matching `submit(A,1)` even though the total stays put. |
| Make a drop deliver | Three steps. A increments, sends and drops 1. The silent drop changes the store. |
| Allow a second system start with A's 1 already delivered | Zero steps. No server start matches it. |
| Allow either outcome on drop | The same three steps. The valid drop cannot excuse the other successor. |

Incomplete exploration and projection errors gave no verdict. The retired
example checked only this bounded map. It established neither delivery
liveness nor a general composition theorem.

## 4. Give any coding agent a portable failure and replay package

**Decided (Josh, 2026-12-12)**

This package is the next Vrai product build. [F0022](F0022-in-process-driving.md)
already describes driving inputs, checking observed traces and replaying a seed.
Tally documents a repository-specific [repair loop](https://github.com/joshvera/vrai-demo/blob/main/AGENT-LOOP.md).
The intended division of work is as follows.

1. **Model checking.** Check the chosen properties within the model's bounds.
   A model counterexample goes back for contract review.
2. **Real execution.** The [Swift driver](https://github.com/joshvera/vrai-demo/blob/main/DRIVER.md)
   resets the system per seed, applies inputs and reports actual observations.
   The trace checker asks whether some allowed model behavior explains them.
3. **Agent repair.** Give the agent the failing seed, ordered inputs, observations
   and mismatch report. After editing the implementation, check the frozen contract,
   replay the original failure from reset, then rerun the campaign. For the documented
   backend example that means seed 867 followed by all 200 seeds from 867 through 1066.
4. **Independent verification.** A reviewer checks the diff and contract identity,
   reproduces the failure on the original revision and repeats replay and campaign
   on the repair. Inspect coverage separately. The demo's [offline walkthrough](https://github.com/joshvera/vrai-demo/blob/main/SHORTCUTS.md)
   switches to known good code after a dry run. That cannot verify a fresh agent edit.

**Proposed interface.** Bundle the evidence with model and target revisions, configuration,
driver and tool versions, reset instructions and commands for replay and the full
campaign. A recipient should be able to reproduce the mismatch without the original
conversation. The portable format and tooling remain to be designed and built.

**Experimental capture ([#234](https://github.com/vrai-lang/vrai/issues/234)).**
The [replay profile](research/agent-loop/failure-replay.md) accepts took
replies with `saw` omitted or set to `[]`. Both represent zero hook
observations. Any other value prevents publication.

### Experimental M2 offline confirmation

**Decided (Josh, 2026-12-12).** Accept only sequential took-only evidence.
The hidden `experimental-replay` verb requires the original manifest BLAKE3
from an independent source (`--package-id`). The trusted host selects the
reviewed checker (`--checker`, defaulting to the reader executable). Its bytes
must match the seal. No cross-build fallback is allowed. A replacement ID
can describe a different self-consistent package.

Exit 14 confirms the first divergence at the final event under the sealed
model, instance and state limit. The actual action, arguments and complete
mapped state come from that trace row. Compare all reported misses, including
duplicates, up to the checker's three-predecessor cap. A differing model step
is the expected successor. Unsupported evidence, a missing or mismatched ID,
or disagreement exits 150. Omitted `saw` and `[]` both mean zero hooks.

Validate both reports as plain traces, including every matched step, its
complete model values and the producer's coverage record. The first step
matches line 1 with no action or arguments. A null line requires an action
the model declares hidden. Every later numbered event names an action, so
a stutter is impossible in this profile. Timing and file paths can differ.
Compare reported misses with their multiplicities in any order.

Use `just replay-m2-base`, `just replay-m2` and `just replay-m2-controls`
with one private target directory under `/private/tmp`. The base recipe also
takes a clean checkout of `5ab15990`. It verifies the revision before and
after building and checks the pinned executable's own version. The controls
distinguish three questions.

- What did ordinary batch already reject? The base executable classifies
  73 traces. The clean `5ab15990` run returned 150 for 10, matched 15
  and diverged on 48. All 73 packages must exit 150 under M2. A batch
  result says nothing about package identity.
- Does the reader enforce identity? M1 lacks the replay command. On a fresh
  M1 seal the reader must confirm 14, then return 150 when only the supplied
  ID or checker changes or the ID is missing. The historical #244 checker
  remains pinned separately for the corruption and rehash exports and #247
  Tally batch fixtures.
- Which readers accepted malformed evidence? On the original host, passing
  the first build's checkout as the optional second controls argument also
  checks four first-build regressions, 14 repinned report mutations against
  `d7c9b2f` and seven impossible behavior cases against `23be33b`. Each must
  confirm 14 before its fix and exit 150 afterward. A separate batch report
  from the cache's `background` model exercises a real hidden write-back.
  `just replay-m2-eof` checks a real terminal record with and without
  trailing output under optimized Python.

These experimental checks cannot attest reset, process waits or the identity
of the system that emitted the observations.

### Experimental recorded input order

`just replay-order` checks the in-process part of [#207](https://github.com/vrai-lang/vrai/issues/207).
Reordering the cache adapter's alphabet can change the first call even when
the seed and step count agree. `Drive::experimental_run_recorded` takes the
recorded inputs and an independent count via `steps`. It uses one fresh
adapter and checks each action and its arguments against enabled inputs
before applying it. Missing, disabled, refused or unsupported calls and
in-call observations stop the run. Success requires the whole sequence
and the normal session finish. The caller still owns package validation,
complete observations and reset evidence.

### Experimental recordings

[#562](https://github.com/vrai-lang/vrai/issues/562) saves such a failure as a
file. `spock_trace::recording::Recording` (format `spock-recording/2`) holds
the spec path, the model, the spec digest (the bytes the drive loaded the
checked program from, once: the spec and every module it uses, each module
named by its path from the spec's folder, or by the loader's own spelling,
which may be absolute, for a module outside it), the adapter build (its identity and the digest of the system
source it compiled), the digest of the inputs in order (computed by the
reader, never taken from the caller), where the inputs came from (a sampled seed or a
directed schedule), the inputs, and the failure: class, step and the checked
trace. Only conformance failures are recorded: a check that could not finish
(a part of the model that fails to evaluate) is a `spec` failure, not a
conformance one. Every check of a run, the coverage recheck included, is
against that loaded program: nothing reads the spec a second time. Reading refuses another version (format 1 bound no
digests, so it is recorded again rather than migrated), an inputs digest
that is not that of the inputs, unknown fields, a step or
trace length that disagrees with the inputs, and a trace line that does not
name its input. `Recording::replay` reports `reproduced` only for the same
class, step and byte-identical trace. Every input conforming is `passed`,
and anything else, an adapter error included, is `differs`, with the drive's
message. `replay_command` is the same as a command for an adapter's own
binary, so each replay runs in a fresh process. It refuses, with exit 3 and
no verdict, a recording of another spec path or model, another adapter, or a
system source the adapter does not support, and after the run, one whose
spec digest is not that of the files the replay's own drive loaded. A
module outside the spec's folder is bound by its path as the loader spells
it, so moving the checkout can refuse a recording that still matches: a
conservative refusal, not a false verdict. The adapter's own source may differ from the
recorded one, among those it supports: that is how a repair replays as
`passed`.

The first adapter drives tikv/raft-rs (the conformance testbed's vendor at
`b33e1041`) in [research/implementation-replay/raftrs](../research/implementation-replay/raftrs),
outside the spock workspace. Its recording of raft-rs #35 (a removed node
campaigns) reproduces in fresh processes. The repair is a committed patch
(`patches/0001-ignore-hup-from-a-non-member.patch`: `hup` ignores a node
that is no member of its configuration), applied to the gitignored testbed
export with `just fix`. On the patched build the same recording replays as
`passed` in a drive session; on the export as pinned it is still
`reproduced`. A control build whose adapter gives every tick twice, a change
unrelated to the repair, replays as `differs`. `just replay EXPECTED` fails
unless the verdict is the one expected.

Two limits of this first adapter. The drive asks an adapter for its inputs
once, before the first step, so an alphabet that grows with the state
(raft-rs's messages) has to be read from the recorded schedule itself; a
second adapter will need the drive to ask again at each step. And a
raft-rs panic is an adapter error (`runtime`), so #35's own panic, when a
removed node wins and `become_leader` finds no progress of its own, is out
of scope: a recording reproduces the conformance symptom, the campaign.

What the bindings do not cover: a recording forged whole, its digests
recomputed, still reads, since nothing outside the file pins them; a
changed adapter that keeps its reported identity (the control) is caught
only by its verdict; and the host is not bound. Reset stays the adapter's
responsibility. A second adapter is the rest of #562.

## 5. Specify what would qualify a backend replacement

**Decided (Josh, 2026-12-12)**

A subsequent Swift-to-Rust backend rewrite requires written acceptance criteria and
is outside Sunday's scope. The criteria must distinguish three kinds of evidence.

- **Sampled conformance** covers the observed fields on the schedules actually run.
  [Tally's backend comparison](https://github.com/joshvera/vrai-demo/blob/main/DEMO.md#L153-L170)
  reports 200 seeds per backend and three identical observed traces.
- **Bounded verification** exhausts the stated domain for a specified property.
  Identify the object checked and the bounds. Checking the model leaves the HTTP
  implementations outside that result.
- **Proved substitution** requires a proof that replacing Swift with Rust preserves
  the required observable behavior under explicit assumptions.

The rewrite work still needs to specify which evidence each claim requires.
The demo establishes neither application equivalence nor general implementation correctness.

## Shortcuts

Deliberate deferrals pending tracking links from the respective workstreams.

- **Composition.** Enforce observation projections and preservation obligations when scope changes.
- **Replay.** [Exact live reproduction and repair verification](https://github.com/vrai-lang/vrai/issues/207) remain open.
  [#208](https://github.com/vrai-lang/vrai/issues/208) tracks refusals and
  mid-call observations outside the experimental took-only profile.
- **Rewrite.** Write acceptance criteria and map each replacement claim to its required evidence.

[F0022's #159](https://github.com/vrai-lang/vrai/issues/159) separately tracks the missing
completion marker for streamed checks. Packaging a trace cannot establish that its
producer finished sending it.
