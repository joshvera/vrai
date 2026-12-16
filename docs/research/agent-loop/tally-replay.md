# Tally failure capture and offline confirmation

Both [F0024 cases](../../F0024-agent-loop.md#2-sundays-demonstration-includes-a-client-failure)
need the **system** projection. Capture each afresh. The saved backend trace
supports a batch check today. No saved client run or trustworthy host receipt
was found. A recipient can confirm a mismatch in recorded observations offline.
That leaves execution provenance, live reproduction and repair verification open.

**Experimental capture only.** This source comparison uses local Vrai
`origin/main` at `20e73bd8699769e1bae9699a0687aaac6cacbec4` and the
separate reviewed [replay M1 snapshot](https://github.com/vrai-lang/vrai/tree/25262363550c9493ae3e7e62c82b80d14e227983)
(`2526236`). Below, P means `spock/crates/spock/src/trace/package.rs`,
D means its sibling `drive.rs`, and other Rust paths start at
`spock/crates/spock/`. Compare the [package proposal](failure-replay.md)
lines 16–84 and 285–299. Historical evidence uses [demo da4931a](https://github.com/joshvera/vrai-demo/tree/da4931ad03b810457f62f8916c62d5cfbbe9c7b9).
The integration handoff uses [demo 9401453](https://github.com/joshvera/vrai-demo/tree/9401453883bc8f30f9fea8987644b9b302344c92),
which has the forwarding recipe. No new run is reported here.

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

## Requirement status at M1

Implemented means present in the cited source. Missing rows identify the
remaining owner. Both failures use the same system mapping, with separate
build inventories, reports and external IDs.

| Requirement | Status | Contract and evidence |
|---|---|---|
| Experimental opt-in, protocol 1 | Implemented | Hidden `trace drive --capture DIR` and `trace experimental-finalize DIR` (D:46,84–87, src/trace.rs:85–88). No new wire messages. |
| Package and model identity | Implemented | P:159–212,766–804,806–846 writes `manifest.json` with `format=vrai-replay/1`, `profile=drive-took/1`, `report_schema=trace/32eb6f7`. For Tally, `entry=model/sync.spock`, `imports=[]`. `graph` covers entry, source digest pairs and edges. `files` hashes sources plus `done.json` and `report.json`. Keep the BLAKE3 of manifest bytes externally. |
| Resolved model and bounds | Implemented | P:361–379,707–748,789–803,817,835–838 records `model`, `bindings`, `checks`, **`devices=[0,1]`** (two IDs) and **`counts=[0,3]`** (inclusive endpoints). M1 emits these arrays for both Tally mappings after checking the alphabet, Store=Tally, Net=Lossy and the bounded store count type. System requires State::next and State::exact_tally, State::consistent_clients and State::display_never_falls. Trace agreement cannot prove the invariants exhaustively. |
| System projection at sealing | Implemented | P:336–357,401–418,438–474,626–665,789–791 and demo `Drive/Sources/TallyDrive/Adapter.swift:11–34,66–81`. At sealing, `tally-system/1` requires exactly seven `fields` on every row. Observe last HTTP `store.total`, `store.counts`, client `local`, `sent`, `ack`, `display` and `net.pending`. Five vectors have length two in device order. Init has total zero, all vectors [0,0] and empty queue. Pending [device,count] pairs strictly increase lexicographically, count 1–3. Exclude delivered and peak. Per device, increment/send/retry/refresh plus deliver/drop for 1–3 give 20 inputs overall. |
| Server control | Implemented | P:349–365,394–400,438–460. `tally-server/1` uses server, State::submissions, State::exact_tally, only the two store leaves and eight submit inputs (counts 0–3). Cannot witness an ack error. |
| Effective campaign and prefix | Implemented | D:124–200 and P:261–332 capture the ordered handshake and check the current start seed, apply list, step and reconstructed trace against conformance done. Require complete alphabet, no unchecked properties and sequential took replies. No separate wire log. `campaign` stores seeds, steps, disabled_every, max_states, all_actions, require_actions, all_fields, require_fields, max_stutters and unsupported (0). Both require lists are arrays. |
| Build and mapping identity in manifest | Implemented | P:541–589,814–829. `checker` has version, revision, binary, lock and rust. `driver` adds protocol and ordered alphabet to name, source and binary. `target` and `runtime` use the receipt fields below. Binary paths become hashes. Driver source, target tree, runtime dependencies and `mapping_digest` each hold [digest, sorted [path,mode,digest] rows]. Alphabet holds [digest, ordered [action,args] rows]. `mapping` and `fields` remain explicit. |
| Finalization and batch | Implemented | P:668–705,750–764,806–862 verifies pending digest, exact inner done bytes and same checker binary. Batch uses staged model, instance and captured max_states, requires 14, diverges on the final event and unchecked=[] and saves full stdout. Manifest records seed, reset, reset_ok, applies=step, events=line, stop=first_divergence, expected=matches, actual=diverges, coverage=aborted. Output `receipt` contains done_count=1, eof=true and checker_exit, adapter_exit, batch_exit all 14. |
| Complete observation on clean runs | Missing | Drive skips staging on a match (D:176–202), so the sealing check never runs. Demo capture must validate every encoded reply before accepting 0. Campaign coverage can see ack on earlier rows and miss its omission on the failing step. |
| Live Swift delivery and launch evidence | Missing | Demo must produce the trusted receipt below. Historical exports cannot recover reset, binary identity or both waits. |
| Two real captures and negative controls | Missing | Demo acceptance below. M1's Python adapter injects total 9 (tests/fixtures/replay.py:34–42). Its seven-field test checks 20 inputs (tests/replay.rs:422–430). Neither establishes the Swift witnesses. |
| Independent offline verification, live replay and repair gates | Missing | Vrai M2–M4 (failure-replay.md:285–299). M1 checks at publication. |
| Mutant, attestation and retention policy | Awaiting Josh | Pin the ack mutant and trusted build/reset operators, choose required runtime details and assign custody of sensitive evidence and external IDs. |

## Smallest remaining demo diff

Reuse `just drive` (demo justfile:55–56 forwards extra options). Keep
capture opt-in and experimental. No changes to Adapter, model, protocol,
legacy exports or the repair prompt are needed. Swift files below are under
`Drive/Sources/TallyDrive/`.

| File | Change | Acceptance case |
|---|---|---|
| `run:74–118,121–155` | Add an experimental capture branch. Pin M1, launch an exclusive local Swift server and known driver, clear seed/dump/trace overrides and allocate a fresh destination under a private parent. Pass capture through. Read driver stdout as bytes, collect private checker facts and wait for the driver. Bypass save_failure. Finalize from the demo root with the same checker and receipt on stdin. | Both mutants seal independently. Reject signals, unknown builds, absent facts or different received bytes. Accept 0 only after successful per-reply validation and clean completion. Skip finalization on a match. |
| `Command.swift:9–38,54–75` | Accept the option and forward it to drive. Drain checker stderr concurrently, relay its single `capture HEX` pending digest for a divergence and normal checker status privately to Python. Wait for the checker. An adapter error must override even checker 14. | A killed adapter after done or a failed checker wait cannot publish. Python supplies the actual adapter status separately. |
| `Protocol.swift:36–59,69–100` | In capture mode track successful reset for the current start. Validate the full system projection on every encoded start and apply reply before writing it (lines 89–99), checking all seven non-null fields and their shapes. Check reset conditions on start replies only. Fail capture with 150 on any omission. Forward one complete raw done envelope. Close the reply writer immediately on done, then drain checker stdout to clean EOF and reject any trailing bytes. Report completion privately. Drive waits for reply EOF before saving (D:180–201). | No deadlock. Reject duplicate or truncated terminals, failed resets and trailing data. Extend `Drive/Tests/DriveTests/ProtocolTests.swift:14–54` for framing and sibling `CampaignTests.swift:89–164` for process outcomes. |
| `ClientCore/Sources/ClientCore/TallyClient.swift:102–105` | In the isolated client fixture only, acknowledge the submitted count while keeping response total and correct server. Use the separate stage server assignment for the backend fixture. | At seed 867 the client differs only at ack. The backend has one miss with three differences. Keep the integration harness identical across fixtures. |

### Receipt supplied by run

The input schema rejects unknown keys (P:478–539,591–624). Pass paths
for hashing at seal time. Keep build inputs and executables fixed through
publication. M1 trusts the host to identify what actually ran.

- Supply `done` as the original inner JSON token, preserving message and
  u64 seed. Pretty printing can break the digest. Supply `done_count=1`,
  `eof=true`, `checker_exit=14`, `adapter_exit=14` and `capture` from
  stderr. The sibling `.NAME.pending` digest differs in purpose from
  the final ID. Vrai computes batch_exit (P:314–332,750–761,833).
- Set `reset=tally-zero/1` and `reset_ok=true` only after successful
  exclusive reset, fresh clients, empty queue and zeros for the failing
  start (Adapter.swift:66–81). M1 requires a nonempty reset name and
  checks the initial observation. It cannot establish service exclusivity.
- Supply `checker_revision` and actual `rust`. Both Git revisions require
  40 or 64 hex digits. Give `driver` name tally-drive, source list
  (Drive, package manifest and wrapper) and executable path as binary.
  Give `target` repo joshvera/vrai-demo, revision, tree including actual
  dirty and untracked inputs, backend swift, editable path in tree and
  launched SwiftServer binary path. Include ClientCore in tree because
  it links into tally-drive (Drive/Package.swift:7–11). A client edit
  changes driver binary even when mapping sources stay fixed.
- Supply `runtime.platform`, `dependencies` (resolved input paths including
  locks) and `bug_flag` (false for source mutants). M1 defaults service
  and swift to null, build_flags, fixtures and random_sources to empty
  lists and environment to an empty map. Record known semantic inputs
  only, excluding secrets.
- Supply `mapping=tally-system/1`, `mapping_sources` (Adapter and Protocol)
  and the seven `fields`. Use unique, relative regular-file names without
  symlinks within each inventory (P:64–75,567–589).

## Acceptance for the demo owner

M1's existing `just replay-m1` and `just replay-m1-tally` cover the
Rust harness and Tally controls with the demo model respectively (M1
justfile:80–81,113–114, tests/replay.rs:71–78,94–115,394–430).
The latter uses 12 steps and max_states 4567. Neither runs Swift.

1. **Focused capture.** After the demo changes, use
   `just drive swift system 867 --capture "$capture_dir"` with a fresh
   destination per fixture. Expect 867..868, 20 steps, no gates. A separate 867..1067
   campaign requires all actions and seven fields. Both use disabled_every
   0, max_states 1,000,000, no named actions, all_fields false and no
   stutter limit (Command.swift:22–38, D:191–200,
   spock/crates/spock_engine/src/trace.rs:62–64).
2. **Missing observation control.** Run the focused recipe on the ack-only
   mutant. Omit only `state.ack` from the encoded reply to the final
   `deliver(0,1)` (row 17), before the demo validates it. Store and display
   still match. Require wrapper 150 and no package. Repeat with complete
   replies on the same mutant (14, sealed package) and the corrected client
   (0, no package).
3. **Witnesses.** At step 16, line 17 preserve every `outcome.misses`
   entry. Each of these fixtures expects one miss with `why.kind=differs`.
   Compare every `why.differences` entry by path and full seen/spec values.
   The saved backend has three differences. The client must have only the
   ack difference below. M1 batch checks kind, line and unchecked list,
   so the demo tests must check these witnesses separately.

   | Path | Seen | Spec | Fixture |
   |---|---|---|---|
   | `store` | `{"total":1,"counts":[1,0]}` | `{"total":2,"counts":[2,0]}` | Backend |
   | `ack` | `[1,0]` | `[2,0]` | Both |
   | `display` | `[1,0]` | `[2,0]` | Backend |

   M1 constructs a miss per reported predecessor and nests differences inside it
   (under `spock/crates/`, `spock_engine/src/trace.rs:2931–2938` and
   `spock_report/src/json.rs:1544–1559,1599–1606`).
4. **Publication.** For each complete mutant require checker, adapter
   and batch 14, finalizer 0 printing a 64-hex manifest ID, wrapper 14.
   Clean match returns 0 without a package. Coverage failure returns 16.
   Transport or sealing errors return 150. Reject before publication on
   receipt mismatch. A pending file may remain. Rename precedes ID output,
   so quarantine a published directory if the ID is lost (D:176–202,241–259,
   src/trace.rs:25–41, P:839–862).
5. **Offline boundary.** Relocate each package without Swift, network or
   original checkout. Verify the external pin and hashes, extract done.trace
   outside the package and compare batch outcomes at recorded limits.
   Require 14 with all misses. A corrected row 17 matches and a 16-row
   prefix cannot confirm the failure. M2 must reject a changed done.seed
   (868) against the original pin and also with recomputed hashes and a
   fresh pin but unchanged seed/range. Require invalid evidence 150 for
   corruption, including dropped last row or missing ack. Batch alone can
   still diverge on unchanged trace bytes.

## Shortcuts

Keep both proposed [F0024 §4 Shortcuts](failure-replay.md#shortcuts)
open for coordination. Portable replay needs both real cases through
M1–M4. Refusals and mid-call observations need versioned outcomes,
ordered hooks and strict refusal parity offline and live. No issue
creation, closure or acceptance run is claimed here.
