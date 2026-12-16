# Portable failure and replay for coding agents

Proposal for [F0024 §§1–5](../../F0024-agent-loop.md) at `32eb6f7`.
Give a reviewer the bytes that failed, the question asked and the inputs
to ask it again. Success means sampled conformance after a particular edit.
A model check, an authenticated build and a proof of substitution are separate claims.

## One immutable directory per failure

Keep the demo's [repair loop](https://github.com/joshvera/vrai-demo/blob/main/scripts/agent-loop.sh#L33-L93)
and [protocol 1](https://github.com/joshvera/vrai-demo/blob/main/DRIVER.md#L12-L34).
Let the driver host request capture on `spock trace drive`, receive `done`,
wait for exit and finalize through Vrai. No agent, network account or database
participates. Proposed v1 layout, with paths relative to the package root.

```text
swift-system-867/
  manifest.json
  model/sync.spock
  done.json
  report.json
```

| Artifact | Producer and meaning |
|---|---|
| Model tree | New snapshot of entry and every resolved import at original relative paths. Use `spock_types/src/files.rs` resolution, recording each read and use target. Run against that same sealed tree. |
| `done.json` | Save the received inner object from `spock/src/trace/drive.rs::failed_json` intact. `failure,seed,step,inputs,trace,message` come from `spock_trace/src/drive.rs::Failed`. Decode `trace` once as finite JSONL (joined with LF, no final LF). Export the demo's `seed`, `inputs.json` and `trace.jsonl` on demand. Never maintain second authorities. |
| `report.json` | Save complete batch `spock trace check model/sync.spock TRACE --model system --json` stdout on those decoded bytes, using recorded limits. `spock_report/src/json.rs::trace_report` supplies `outcome.kind,line,misses[].why`, behavior and diagnostics. Drive's optional Rust `Failed.rejected` isn't serialized. |
| `manifest.json` | New Vrai writer joins checker capture (resolved options, graph, handshake, reset, replies and terminal identity) with trusted host inventory and receipt (actual reset operation, received done, checker and adapter statuses). Publish last by atomic directory rename after checked writes, flush, close, EOF and status agreement. Discard incomplete staging as a replay source. |

Rust paths start at [crates](../../../spock/crates). Example server manifest.
Hashes, revisions, environment, receipt and schedules below are illustrative,
not captured runs. Uppercase digest aliases stand for full BLAKE3-256
lowercase hex over exact file bytes. Revision aliases denote full Git IDs.

```json
{
  "format":"vrai-replay/1","profile":"drive-took/1","report_schema":"trace/32eb6f7",
  "files":{"model/sync.spock":"S","done.json":"D","report.json":"R"},
  "entry":"model/sync.spock","imports":[],"graph":"G","model":"system",
  "bindings":{"Store":"Tally","Net":"Lossy"},"devices":[0,1],"counts":[0,3],
  "checks":["State::exact_tally","State::consistent_clients","State::display_never_falls"],
  "checker":{"version":"0.15.0","revision":"V","binary":"B","lock":"L","rust":"1.97.0"},
  "driver":{"name":"tally-drive","protocol":1,"source":"A","binary":"H","alphabet":"I"},
  "target":{"repo":"joshvera/vrai-demo","revision":"SWIFTBUG","tree":"T","backend":"swift",
            "editable":"SwiftServer/Sources/SwiftServer/main.swift","binary":"J"},
  "runtime":{"platform":"macOS-15-arm64","swift":"6.1","dependencies":"P",
             "service":"exclusive-loopback-tally","bug_flag":false},
  "mapping":"tally-system/1","mapping_digest":"M",
  "fields":["store.total","store.counts","local","sent","ack","display","net.pending"],
  "campaign":{"seeds":"867..1067","steps":20,"disabled_every":0,"max_states":1000000,
              "all_actions":true,"require_fields":"fields","max_stutters":null,"unsupported":0},
  "seed":867,"reset":"tally-zero/1","reset_ok":true,"applies":16,"events":17,
  "stop":"first_divergence","step":16,"line":17,"expected":"matches","actual":"diverges",
  "receipt":{"done_count":1,"checker_exit":14,"adapter_exit":14,"batch_exit":14},
  "coverage":"aborted"
}
```

- Package ID is the digest of manifest bytes, supplied independently to
  consumers. For composite digests hash UTF-8 JSON arrays without whitespace,
  shortest decimal integers, literal non-control Unicode, escaping only quotes,
  backslash and controls (lowercase `\u00xx` for controls). Sort inventories by
  UTF-8 path. G covers [entry, sorted [path,digest] source pairs, sorted
  [importer,use byte offset,target] edges]. Re-resolve in isolation and compare.
  I covers ordered [action,args] handshake pairs. Record exact u64 seeds losslessly.
- T covers [path,mode,digest] for checkout inputs including untracked files.
  A and M cover driver harness and mapping sources respectively, excluding
  linked target code. P covers resolved build dependencies including lockfiles
  and service image if used. Supply inventories alongside each composite digest
  in production as `[digest,rows]` (abbreviated above). Record all build flags,
  service fixtures, semantic environment and random sources, empty by default.
  Pin the checker lockfile too. Source and dependency inventories allow local
  rebuilds without shipping executables.
- Entry bytes plus named instance fix the effective [F0019](../../F0019-surface-semantics.md)
  definitions, including inherited overrides, constraints, roles and fairness.
  Verify resolved bindings, bounds (inclusive count endpoints), checks and
  alphabet against them. Distinguish required model checks from what a trace
  actually checks. Reject unchecked required properties.
- Version package, capture profile, mapping, report and wire independently.
  Require known exact versions or an explicit tested reader for that tuple.
  Reject unknown core fields. Only an optional `extensions` object may carry
  ignorable data. Changed meanings or new requirements need a new version.
  Migration derives a linked copy and cannot invent missing evidence.

## Two worked directories

Expand this table into both `done.json` objects. Use `failure:"conformance"`,
seed 867, step 16, message “no behavior of system matches line 17” and
16 ordered `{"action":"State::NAME","args":[...]}` inputs as listed.
Line 1 is `{"state":S}`. Append each input with its complete post-`state`
as the next object. All replies took. The illustrative ordering demonstrates
the documented stale delivery without claiming RNG output.

For `tally-system/1`, columns are A's local, sent, ack, display and the
last HTTP total. B is zero throughout. Expand each client value x to
`[x,0]`, store to `{"total":t,"counts":[t,0]}` and pending digits c
to sorted `[0,c]` pairs in `net.pending` (dash means empty). In general
read both actual clients, actual response counts and total independently,
and the actual queue after every call. Never derive one observation from
another. Omit only model histories `delivered,peak` here.

```text
step input          local sent ack display total pending
 0   reset            0    0    0    0      0     -
 1   increment(0)     1    0    0    0      0     -
 2   send(0)          1    1    0    0      0     1
 3   drop(0,1)        1    1    0    0      0     -
 4   retry(0)         1    1    0    0      0     1
 5   increment(0)     2    1    0    0      0     1
 6   send(0)          2    2    0    0      0     12
 7   drop(0,2)        2    2    0    0      0     1
 8   retry(0)         2    2    0    0      0     12
 9   refresh(0)       2    2    0    0      0     12
10   refresh(1)       2    2    0    0      0     12
11   drop(0,2)        2    2    0    0      0     1
12   retry(0)         2    2    0    0      0     12
13   increment(0)     3    2    0    0      0     12
14   refresh(0)       3    2    0    0      0     12
15   deliver(0,2)     3    2    2    2      2     1
16   deliver(0,1)     3    2    1    1      1     -   server bug
16   deliver(0,1)     3    2    2    1      2     -   client bug
16   deliver(0,1)     3    2    2    2      2     -   repaired
```

Choose exactly one final row. Both original reports have `outcome.kind=diverges`,
line 17, exit 14. Retain every miss even when one difference suffices.
Server diagnostic compares retained A=2 with assignment A=1. Restore max.
For the second directory substitute CLIENTBUG, its tree and linked binary
digests, `ClientCore/Sources/ClientCore/TallyClient.swift` as editable and
fresh D, R and package ID. The [demo client](https://github.com/joshvera/vrai-demo/blob/main/AGENT-LOOP.md#L23-L37)
shows only display [1,0] instead of [2,0]. Read the response total.
F0024's proposed ack-only variant would instead record ack [1,0] and
display [2,0]. Neither is detectable from the store alone.

## Replay and failure matrix

Proposed `spock trace replay DIR --offline|--live|--campaign` emits one
versioned JSON result to a separate output file when stdout carries drive.
Keep protocol 1 unchanged. A local trusted launcher selects binaries and
supplies the receipt. Require result, status and phase agreement.

1. **Offline** validates the whole package before interpreting any prefix.
   Recompute batch JSON on the snapshot, compare kind, first line, action,
   actual state and semantic mismatch witnesses (ignore timing, paths and
   miss order). An independently confirmed original still exits 14.
   This checks a recorded claim without proving an implementation produced it.
2. **Exact live** uses the same handshake, `start` seed and every recorded
   `apply` in order instead of RNG selection. Reset Session and system each
   run. For Tally require successful POST /reset on an exclusive instance,
   recreated clients, cleared queue and actual all-zero start accepted by
   the model before applying anything. Require host confirmation as well as
   the reply. A matching state alone cannot establish hidden cleanup.
   Reuse [F0022](../../F0022-in-process-driving.md) enabledness, push and
   final hidden closure. Never skip or resample a disabled input. Stop on
   a decisive error. Compare original reproduction through the first bad
   observation, including all earlier states. A different allowed path can
   prevent reproduction. A candidate may take any conforming path satisfying
   the frozen reply policy through the entire list and finish.
3. **Regenerate** with `SPOCK_DRIVE_SEED=867` for diagnosis. `replayed`
   overrides the range. Compare generated inputs through step 16, recording
   the first difference or shortfall. RNG, alphabet order or observed
   nondeterminism can change choices. A matching seed run may continue to
   20 steps. Neither this nor `--plans` (model walks) substitutes for exact.
4. **Campaign** clears seed overrides and checks actual starts against the
   full half-open range. Require 200 verified resets and finishes, 4,000
   took steps here, no unsupported inputs and every gate. Reuse
   `spock_trace/src/check.rs::CoverageSuite` across seeds and drive's
   `report_json(DriveReport)` with seeds_run, steps, taken, refused,
   unsupported and coverage (actions, leaf_actions, observed_fields,
   spec_fields, stutters). Require fields at each event separately.
   A coverage failure can name the first seed with no failing trace.
   Never infer suite coverage from a stopped failure or single replay.

| Condition | Proposed phase kind / exit and rule |
|---|---|
| All requested events, finish, gates and delivery pass | `matches` 0 for that scope only |
| Invariant or step property counterexample | `model_violation` 12 or 13, send witness to Josh |
| No allowed explanation | `implementation_divergence` 14 after validating mapping and evidence. Investigate adapter too. |
| Empty campaign or failed gates | `coverage_failure` 16, retain missing names and counts |
| Mapping error | `invalid_evidence` 17, retain mapping diagnostic |
| Missing, extra or corrupt files, malformed JSON, duplicate keys, altered seed vs start or pinned ID, stale internal graph, report disagreement | `invalid_evidence` 150 before live use |
| Missing, null in a required nonnullable slot, unknown or mistyped observation, repeated init, missing or duplicate index, reordered action, truncated line or suffix | `invalid_evidence` 150 even if batch accepts. Verify typed shape, array lengths, exact input/state alignment and counts against capture. Equal consecutive actions at distinct indices are legal. |
| Unknown schema, unsupported input, hooks, refusal outside profile, unavailable platform, binary or isolated service | `unsupported` 150 with requirement. Never silently drop behavior. |
| Failed reset, timeout, broken pipe, missing/duplicate done, trailing output, signal, write failure or inconsistent exits | `transport_failure` 150 with stage, overriding any provisional match |
| Changed local model, projection, gates or protected files | `contract_changed` 150, retain delta and stop |
| Same seed generates different inputs | `schedule_drift` 150 for regeneration only |
| Limit, spec error or unconfirmed drive rejection | `checker_error` 150, never diagnose from exit 14 alone |

Preserve native status and message. Drive maps both conformance and
`refused_enabled` to 14 and spec/runtime to 150. Batch can disagree with
Session under different limits. Keep both results. Experimental v1 capture
certifies only sequential took runs with one state per apply, no unknowns
and one start per seed. On took replies, omitted `saw` and `"saw": []`
both mean no hook observations. Reject nonempty arrays, `null` and all
other non-array values. Capture at the wire before conversion, checking unique
keys recursively and comparing start seed against done.seed and each
indexed apply and reply against inputs and trace before sealing. Step k maps to line k+1 only in this profile.
A terminal failure seals exactly its failing prefix, never the campaign.
Legacy dumps (`SPOCK_DRIVE_DUMP`), SDK and Rust traces remain finite checks
unless their producer supplies equivalent capture and completion evidence.

Follow [#159's proposal](../trace-completion.md) for streamed imports only.
Require consecutive v1 seq from 1, counted end with final LF, clean EOF,
complete scoped terminal match with equal count, intact answers and
successful checker and producer exits. Early divergence remains evidence
of a mismatch, never completion. Never synthesize end from EOF, session
finish or a package hash. Drive requires delivered done and matching
process statuses independently. Today's `Stdio::send` ignores write errors.

## Handoff and repair

Send a read-only directory plus independently trusted ID, approval and
local target binding over any file channel. Example instruction from the owner:

> Validate the pinned server package offline. Reproduce on SWIFTBUG from
> reset. Edit only SwiftServer/Sources/SwiftServer/main.swift. Replay the
> exact inputs, then run the full approved campaign. Return the diff and
> attempt IDs. Stop for Josh if the contract needs changing.

A trusted supervisor outside the editable tree verifies HEAD, index,
untracked files, contents and modes before and after each phase against
the approved baseline. Allow only the specified unstaged implementation
diff. Rebuild from that tree without inherited overrides. Freeze graph,
tool semantics, harness, mapping, reset policy, checks, gates, environment,
seed and exact inputs. Linked driver bytes may change with ClientCore.
Record every new tree, patch and binary digest. Rerun required bounded
model checks, require original offline and live confirmation before editing,
then exact candidate before campaign. A reviewer repeats independently.

New sibling `attempts/ID/` holds parent package ID, diff, inventories,
model check reports and per-phase directories containing captured protocol
transcripts (including successful states), receipts, native done and batch
reports where available, plus a final `result.json` indexing their hashes.
Use fresh IDs even for interrupted attempts. Missing evidence never passes.
Example abbreviated result for an unsuccessful candidate:

```json
{"v":1,"parent":"F","attempt":"02","candidate":"C","offline":"confirmed",
 "original_live":"confirmed","exact":{"kind":"implementation_divergence","step":16,"exit":14},
 "campaign":"not_run","repair":"unsuccessful","exit":14,"artifacts":"INDEX"}
```

Aggregate `repair` is `passed` (0) only after all required successes,
`unsuccessful` for candidate divergence or coverage failure, otherwise
`blocked` on unmet prerequisites, including original nonreproduction
(150). Propagate decisive phase exits. Promotion adds a reviewed local
test reference pinning package ID, approved contract, exact mode and
expected full match with gates on the suite. Prove it red on original
and green on fix. Never bless the failing actual as golden or replace
the original. A revised contract requires a separately approved test.

Resolve paths beneath an isolated root with no link following or reopen
races. Reject absolute paths, traversal, aliases, special files and archive
escapes. Bound bytes, nesting, run time and resources. Treat even model
text and diagnostics as hostile data. Never execute package commands,
fetch dependencies, follow URLs or inject strings into prompts or shells.
Use sandboxed trusted tools, explicit local argv and approved services only.
Rebuild missing tools locally from trusted pinned sources or report the
missing requirement. Record platform and toolchain differences. Require
approved equivalent builds for cross-platform comparison, otherwise block
that phase. Offline needs no Swift target. Restrict access and retention,
use synthetic observations, exclude credentials and quarantine sensitive
captures. Redaction changes identity and cannot remove required fields.
Hashes detect corruption relative to a trusted root. A replaced manifest
can lie. Authenticate provenance separately by trusted handoff or signature.

Bind [composition](composition.md) comparisons to both configuration IDs,
direction, projection and obligations. Projecting deliveries to submissions
loses client checks. FIFO may forbid this order entirely. Run a Rust
replacement as a separate target with its own reset and inventory under
the same contract. Report each verdict and observable differences separately.
Even equal traces do not establish replacement for untested schedules.

## Implementation after approval

One PR per row, cumulative dependencies. Paths relative to `spock/`.
Every row also claims `crates/spock/tests/replay.rs`. In separate clean
base and candidate trees run the identical external acceptance case
against each built CLI (`cargo test --locked -p spock-cli --test replay`
with the test copied to base). Require the stated behavioral red, then
green with saved stdout, stderr, statuses and artifacts. Use real pipes
and separately spawned adapter and checker processes, never mocked EOF.

| PR and exact additional claims | Base red → candidate green | Negative controls |
|---|---|---|
| M1 on main. `crates/spock/Cargo.toml`, `Cargo.lock`, `crates/spock/src/trace.rs`, `crates/spock/src/trace/drive.rs`, `crates/spock/src/trace/package.rs`, `crates/spock_types/src/files.rs`, `crates/spock_types/src/lib.rs`, `crates/spock/tests/fixtures/replay.py` | Existing drive fails 14 without package → opt-in capture and host finalize yield relocated directory, decoded trace and batch 14 with same flush mismatch | Kill adapter, break done pipe, omit state or change received done. No publication. |
| M2 on M1. `crates/spock/src/trace.rs`, `crates/spock/src/trace/package.rs`, `crates/spock/src/trace/replay.rs` | No offline verdict → confirm pinned mismatch after moving directory with original tree and driver unavailable | Cut every trace suffix, duplicate keys, change imported file, seed or field, recompute internal hashes and test alignment separately |
| M3 on M2. `crates/spock/src/trace.rs`, `crates/spock/src/trace/drive.rs`, `crates/spock/src/trace/replay.rs`, `crates/spock_trace/src/drive.rs` | Cannot force recorded order → same applies reproduce broken 14 and fixed 0 through finish even with RNG override | Dirty reset, lost reply, unsupported and matching short run never pass |
| M4 on M3. `crates/spock/src/trace.rs`, `crates/spock/src/trace/replay.rs`, `crates/spock/src/trace/repair.rs` | Single green replay lacks repair verdict → guard, retained attempts, promoted test and full gated campaign pass on fix | Edit mapping, reduce range, fail later seed or miss required action after exact green. Reject each. |

For M1 adapt [the cache test](../../../spock/crates/spock/tests/trace_drive.rs)
to a portable stdlib process using `spock_trace/tests/drive/cache.spock`
under `crates/`, hook, 0..10, 12 steps, good and flush-skips-c modes.
Use the loader's file interface to collect dependencies, workspace blake3,
checked protocol writes and the existing batch reporter. Let Tally's host
pass received done and statuses to the same finalizer instead of writing
its own files. Test both a sound run and a real broken process. No repair
execution. First useful release **M1 + M2** gives any agent verified
offline triage. M3 adds exact reproduction. M4 alone judges repairs.

Josh should decide whether to approve the sequential took-only
v1 boundary and version policy, which cross-build identities are acceptable,
and who may attest reset and authorize retention of sensitive evidence.
Keep all four reviews separate.

## Shortcuts

Claude and loop23 should confirm or open one F0024 §4 Replay shortcut,
`trace: agents cannot independently replay a drive failure`. Design comes
first to settle the evidence boundary. Seed drift and partial evidence
can otherwise green a bad repair. Close only after M1–M4 pass both Tally
cases, including independent replay and gates. Design approval leaves it open.

Proposed additional F0024 §4 entry, `trace: packages cannot reproduce refusals or mid-call observations`.
Drive can lose refusal identity in stutters and rewind hook checks. Flattening
them risks false matches. Close with versioned per-call outcomes, ordered
hooks and strict refusal parity tested offline and live. Claude owns issue
creation and links. Keep F0022 [#159](https://github.com/vrai-lang/vrai/issues/159)
and concurrent schedules [#199](https://github.com/vrai-lang/vrai/issues/199)
separate.
