# Tally failure capture and offline confirmation

Both [F0024 cases](../../F0024-agent-loop.md#2-sundays-demonstration-includes-a-client-failure)
need the **system** projection. Capture each afresh. The saved backend trace
supports a batch check today. No saved client run or trustworthy host receipt
was found. A recipient can confirm a mismatch in recorded observations offline.
That leaves execution provenance, live reproduction and repair verification open.

Vrai base `1dcdd874c4ce5518dff6aa1114983f5b109ccafe`. Demo paths below
refer to [vrai-demo at da4931a](https://github.com/joshvera/vrai-demo/tree/da4931ad03b810457f62f8916c62d5cfbbe9c7b9).
The [package proposal](failure-replay.md) lines 16–84, 190–197 and 285–299
defines the intended split. M1 references below are a read-only snapshot
of the evolving `codex/replay-m1` draft on that base, relative to
`spock/crates/spock`. Reconcile with its final receipt before implementation.

## Evidence at seed 867

**Observed.** The demo's local `failures/` was empty. The retained
`$TMPDIR/tmp.6bPysAOw1k/swift-system-seed867/` has five files.
`done.json:1–3,89–108` records conformance failure, message, seed 867,
step 16 and the trace. Its decoded string equals `trace.jsonl:1–17`
byte for byte (2,741 bytes, no final LF, SHA-256
`c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57`).
The 16 inputs equal `inputs.json` and the action/args pairs in rows 2–17.
`seed:1` is the redundant seed export. `report.json:1` is version 3,
system, breadth first, no unchecked properties, diverges at 17.

The real prefix differs from the illustration in `failure-replay.md:86–123`.
After zero init the ordered State actions are

```text
refresh(1) refresh(0) refresh(1) refresh(0) increment(0) send(0)
refresh(1) drop(0,1) refresh(0) retry(0) increment(0) send(0)
increment(0) refresh(1) deliver(0,2) deliver(0,1)
```

Row 16 leaves pending [[0,1]]. Row 17 consumes it. Both rows have
local [3,0], sent [2,0]. B stays zero. Below, counts, ack and display
show component A only. The last column gives actual batch results with
the demo's installed Spock 0.15.0 (5a7939a) and current `model/sync.spock`
(SHA-256 `a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0`).

| Row 17 evidence | total | counts | ack | display | Outcome |
|---|---:|---:|---:|---:|---|
| Saved backend bytes | 1 | 1 | 1 | 1 | 14, line 17, store, ack, display. Full outcome equal to saved report |
| Synthetic client, restore store and display in last row | 2 | 2 | 1 | 2 | 14, line 17, ack alone |
| Synthetic control, also restore ack | 2 | 2 | 2 | 2 | 0, matches through 17 |

**Source evidence and limits.** F0024:28–34 describes the intended cases.
The stage server at `00fe3b60cd9eb11d926933765d201322024c7ea3`
assigns at `SwiftServer/Sources/SwiftServer/main.swift:15`. Main:13–16
takes max unless assignment mode is active. The saved folder cannot tell
which produced it. Prefer the stage revision with bug flag off for the
backend package. `scripts/seed-bug.sh:5–14,26–37` seeds servers only.
`scripts/check-replay.sh:20–34` exercises flag-based seed regeneration.
`fixtures/bug.jsonl:5–7` is a shorter server witness.

For the client package, keep the correct server and use a separately
identified client revision acknowledging the submitted count instead of
the retained count. `ClientCore/Sources/ClientCore/TallyClient.swift:102–105`
currently reads both response counts and total correctly. A display-only
example (`failure-replay.md:126–134`) would miss the requested ack bug.
The local `AGENT-LOOP.md:23–37` describes a server repair only. No recalled
client result is counted here. Neither synthetic row is a Swift capture.

## What goes into each package

- **Model.** Snapshot `model/sync.spock`, no imports. Lines 2–8, 27–33,
  188–201 and 250–280 fix devices 0 and 1, counts 0 through 3, system
  inheriting lossy, fifo and protocol, Tally store, Lossy network,
  State::next and invariants exact_tally, consistent_clients and
  display_never_falls. Delivery uses retained count and total. A trace
  match cannot establish those invariants exhaustively.
- **Mapping.** In `Drive/Sources/TallyDrive/`, `Adapter.swift:11–34,66–81,89–114`
  defines the 20 system inputs and seven paths. Keep store.total and
  store.counts from the last HTTP response, local, sent, ack and display
  from both clients in device order, net.pending from sorted per-device
  sets as [device,count] pairs. Require all seven on every row, including
  init. Exclude model histories delivered and peak. The server projection
  observes only store and uses submit, so cannot diagnose this client.
- **Terminal and report.** Preserve the received inner done, including
  message and lossless seed, as `done.json`. Derive legacy exports outside
  the package. Generate full `report.json` from the captured model and
  decoded trace at the captured limit. Require all misses, including
  seen and spec values. Expect first divergence, 16 applies, 17 events,
  step 16, line 17, expected matches, actual diverges, coverage aborted.
  Use separate package IDs, reports and target inventories even with
  identical inputs. Never manufacture the client done from the backend.
- **Manifest.** Vrai owns format, profile, report version, file and graph
  digests, resolved instance and campaign, wire evidence, terminal binding,
  batch status and publication. Keep the returned manifest digest outside
  the directory. The illustrative bindings, bounds and checks above are
  requirements to verify against the snapshot, not extra host receipt keys.

## Missing evidence and smallest host change

Today `run:74–115,139–152` reuses a folder, rewrites done, checks a
mutable model, prints batch status and returns the driver's status.
`scripts/agent-loop.sh:28–47,71–80,88–96` checks kind and exit, selects
the first miss and prompts for a server edit. Neither path binds the files
to a run. Keep both out of the capture publication path.

The host receipt comes from draft `src/trace/package.rs:298–355,409–459`.
Even values available during execution lack a sealed record today.

| Receipt fields | Gap and proposed producer |
|---|---|
| done, done_count, eof | `Protocol.swift:36–59` prints the first terminal and returns. In capture mode forward the original envelope once, require one complete terminal and drain checker stdout through clean EOF, rejecting any trailing bytes. Preserve the inner object without narrowing it to Swift Done. |
| checker_exit, adapter_exit, capture | `Command.swift:58–75` closes pipes early and folds errors into one exit. Swift must report normal checker status separately and fail on any adapter error even with checker 14. Collect the single checker pending digest from its stderr, distinct from the final package ID. Python waits for the actual driver status. Never copy one status into both slots. |
| reset, reset_ok | `Protocol.swift:69–82` recreates Adapter. `ClientCore/Sources/ClientCore/HTTPTransport.swift:54–63` posts reset. Attest `tally-zero/1` only after successful reset on an exclusive host, both clients recreated, empty queue and observed zeros for the failing start. Bind to its seed. A saved zero row alone proves none of the cleanup. |
| checker_revision, rust | Require full Vrai revision and actual compiler from the selected build. `scripts/build-spock.sh:2–15` defaults to an older revision and `run:127–131` allows binary overrides. Pin M1, its lock and actual executable. The version string alone cannot supply this. |
| driver.name, source, binary | Identify tally-drive, inventory Drive sources, package manifest and host wrapper, supply the actual executable for hashing. Record protocol 1 and ordered alphabet from checker capture. Swift validates a set and count only. |
| target.repo, revision, tree, backend, editable, binary | Inventory joshvera/vrai-demo, exact revision, actual tree including dirty and untracked build inputs, swift and launched SwiftServer. Editable is server main.swift or ClientCore TallyClient.swift above. Include ClientCore in the target tree. Its code links into tally-drive (`Drive/Package.swift:7–11`), so bind that binary too. A client edit changes it while the mapping sources stay fixed. |
| runtime.platform, dependencies, bug_flag | Record OS and architecture, resolved dependency inputs including local packages and locks, actual assignment flag (false for both source mutants). Reject unknown external service identity (`run:19–30,43–54,123–139`). |
| runtime.service, swift, build_flags, environment, fixtures, random_sources | Defaultable in M1. Supply exclusive loopback service, actual Swift toolchain, release flags, allowlisted semantic environment, reset fixtures and randomness inputs. Use empty collections only when known empty. Never dump shell secrets. |
| mapping, mapping_sources, fields | Version `tally-system/1`, inventory Adapter and Protocol sources separately from editable client logic and provide the seven explicit paths. No mapping digest or inventory is saved today. |

**Checker-only gaps.** Old files lack the source snapshot, import edges,
ordered handshake, start seed, individual took replies, resolved options,
checker identity, hashes, versions and validated completion. Optional
`TALLY_TRACES` rows omit applied status (`Protocol.swift:17–22,89–99`).
Draft `src/trace/package.rs:149–187,220–291` validates the prefix and
stages a digest-bound pending record. It does not require the demo to
reconstruct wire history from JSONL. Finalize from the demo root with
unique relative regular-file paths, no symlinks, editable included in tree.
Ensure inputs and binaries remain unchanged from build through sealing.
The draft hashes files at finalization (lines 384–406, 564–584). Its
`vrai-replay/1`, `drive-took/1`, `trace/32eb6f7` manifest derives bindings
and checks, leaving device and count bounds in the model. Never infer
missing provenance from current HEAD.

**Integration sequence.** All recipe names below are proposed.

1. Demo justfile recipe `tally-capture CASE DIR` selects the pinned broken
   build and a new destination under a private parent. Use the existing
   Python launcher and exclusive local Swift server. Clear seed overrides,
   dumps and optional trace logging. Pass the opt-in `--capture DIR`
   through `run` and Swift Options to the drive child only. Preserve
   protocol 1. `Command.swift:9–38` ordinarily selects 20 steps, gates
   multi-seed ranges only and accepts disabled probes. Use seed 867 alone
   for focused acceptance (effective 867..868, no gates). A real campaign
   capture records 867..1067, all actions and seven required fields.
   Both use disabled_every 0, max_states 1,000,000 by default, no stutter
   limit, no named action list, all_fields false and zero unsupported
   (`src/trace/drive.rs:145–194` draft, Vrai
   `spock/crates/spock_engine/src/trace.rs:59–64`). Never relabel a single seed.
2. Swift returns checker facts on a private host channel, separate from
   terminal stdout. Drain stderr concurrently to avoid blocking. Python
   joins them with the launch inventory and adapter exit, rejects signals,
   missing facts, reset failures, duplicate terminals or disagreement.
   Require sequential took only, no hooks, refusals or partial replies.
3. Read driver stdout as bytes. Validate the single envelope and splice
   its exact inner JSON token into the receipt. Python's current pretty
   print changes the digest even if every value agrees
   (`src/trace/package.rs:502–517`). Python passes the receipt on stdin to
   the same pinned Vrai experimental finalizer after both exits
   (`tests/replay.rs:87–99`, draft `replay-m1` recipe). Only Vrai
   publishes. Expect checker, adapter and batch 14, finalization 0 and a
   64-hex ID. Preserve divergence status to the caller. On any transport
   or sealing failure return 150 and leave no published package. A clean
   match produces no failure package.

## Offline acceptance

Proposed Vrai justfile recipe `replay-tally-offline DIR ID` takes a trusted
ID and pinned local checker. Move each package, hide the original checkout
and driver, stop the server and deny network. No Swift build or agent.

1. **M1 extraction check.** Verify the manifest pin and file hashes,
   extract the trace to scratch outside the package, batch check the
   packaged entry and system instance at recorded limits. Require 14 and
   the saved outcome for each real capture, including the exact row 17
   witnesses above. Ignore paths and timing. A matching 16-row prefix
   cannot confirm the failure. A clean control through row 17 must match.
2. **M2 confirmation.** Require strict schema, complete inventory, graph,
   receipt, seed, ordered input/event alignment and per-row typed fields
   before comparing semantic outcomes including all misses. Confirmed
   divergence retains 14. M1 batch agreement alone lacks this validation.
3. **Corruption.** In a disposable copy change only done.seed to 868.
   Batch on unchanged trace can still give 14. Require invalid evidence
   150 against the original pin, no confirmation or prompt. Separately
   recompute internal hashes and give the test a fresh pin while leaving
   the recorded seed/range at 867..868. Reject the inconsistency too.
   Dropping the last row or removing ack must never produce a green result.
4. **Before publication.** Kill the adapter after done, substitute received
   done or append another terminal. Each must fail closed with no package.
   Keep seed regeneration, exact live replay and 200-seed repair gates out
   of the offline verdict.

## Josh decisions and Shortcuts

Choose the pinned ack mutant and who may attest builds and exclusive reset.
Decide which defaultable runtime fields Tally must require for publication
and who retains the external ID and potentially sensitive evidence.

Keep the proposed F0024 §4 replay and refusal/hook Shortcuts in
`failure-replay.md:305–318` open for coordination. This design closes
neither. No issue, implementation, live client run or M1/M2 acceptance
result is claimed.
