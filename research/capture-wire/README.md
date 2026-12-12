# Experimental F0024 capture and the saw field

Only omission seals on replay M1 `25262363550c9493ae3e7e62c82b80d14e227983`.
This extends capture-collisions `17594fd` to a supported cache mapping.
Codex, branch `codex/capture-wire`, local origin/main
`5922abdb040b1d1be3225ef654880d439277ce3b`. Remote refresh was unavailable.

## Reproduce

In this directory run the Just recipes `build` once and `experimental`
with the same fresh absolute target directory under /private/tmp. The default
`m1` is the read-only sibling checkout .worktrees/review/replay-m1.
Tested with Rust 1.97.1 and Python 3.14.7. The recipes check the M1 revision
and tracked Spock sources. All source references below use M1 unless noted.

After Cargo succeeds, `build` records the revision, Rust version and binary
SHA-256 in checker.txt. Keep this local build record trusted. Replacing both
it and the binary is outside this check. `experimental` verifies a private
copy before drive and uses that copy and the recorded metadata throughout.
It rejects optimized Python and runs the adapter with -E so inherited Python
settings cannot strip its EOF assertion.

Run `test` with the same target to check startup rejection of a forwarding
wrapper and PYTHONOPTIMIZE=1. Its optional second argument is another
checkout's research/capture-wire directory. Both controls failed against
detached b14d109 (both probes reached the last finalizer) and passed after
the fix. Rework reused the original successful build, recording its digest
afterward to respect the one-build limit. The new build sequence has not
been run end to end.

Use the cache failure from `spock/crates/spock/tests/replay.rs:61-151`,
restricted to its failing seed 3, model hook, 12 steps, max states 4567,
required durable and pending. Each run gets fresh copies of
`spock/crates/spock_trace/tests/drive/cache.spock` and the replay adapter.
Use its broken and saw modes directly. Inject the other three values only
on apply in temporary copies. Malformed means an object where an array
belongs, still valid JSON. Start replies never carry saw.

| saw on took | Ordinary drive | Experimental capture | experimental-finalize | Sealed |
| --- | --- | --- | --- | --- |
| omitted | 14 after flush | 14, digest and pending | 0, batch 14 | yes |
| [] | 14 after flush | 150 unknown field | 150 | no |
| [post-state] | 14 during flush | 150 unknown field | 150 | no |
| null | 14 after flush | 150 unknown field | 150 | no |
| {} | 14 after flush | 150 unknown field | 150 | no |

All five ordinary checker and adapter pairs exited 14 at step 12.
Four had identical inputs and trace and reported
`error: no behavior of hook matches line 13 of the trace`. The nonempty
array reported `a state seen during State::flush[]:`. Ordinary drive left
no digest, pending file or package.

Each present field stopped capture on apply 1 with checker 150 runtime,
adapter 0, no digest or pending file and this diagnostic (column varies).

    unknown field `saw`, expected one of `applied`, `state`, `why`

Each finalizer received the actual exits and received done after EOF,
using an empty digest string when none existed. All four rejected receipts
at `spock/crates/spock/src/trace/package.rs:592-601,750-754` before reading
pending evidence with `need a successful reset, one done, EOF and both exits 14`.
This is a receipt failure. The wire rejection happens in capture.

Omission gave both exits 14 and no premature publication. Preserve the
received inner done bytes verbatim for the digest comparison (package.rs:758-761).
Finalization consumed pending evidence and published a drive-took/1 manifest,
matching model bytes and done, and a batch report diverging on State::flush
at line 13. One observed package ID was
`c26ab43b8dfe661703bfd35346324e5f0fe4d1009c92766ee13a7be2ddb272d4`.
Temporary evidence is removed after verification.

## Wire contract and producers

- Protocol 1 permits omission and arrays in
  `spock/crates/spock/src/trace/drive.rs:10-13`. Line 341 defaults every
  non-array to zero observations, explaining ordinary null and object results.
- The F0024 proposal explicitly requires “no `saw`” at
  `docs/research/agent-loop/failure-replay.md:192-196`. That literal wire
  constraint explains the rejection. “No hooks” alone in
  `docs/research/agent-loop/tally-replay.md:151` leaves empty arrays ambiguous.
  In `spock/crates/spock/src/trace/package.rs:246-253,261-274` Took denies
  unknown fields and lists only applied, state and why. Presence alone fails.
- The cache and Tally fixture omits the field on ordinary took replies.
  Cache saw mode supplies one state (`spock/crates/spock/tests/fixtures/replay.py:34-43,64-69`).
  The Rust cache test omits it (`spock/crates/spock/tests/trace_drive.rs:50`).
  Swift TallyDrive in vrai-demo `9401453` omits it by construction
  (`Drive/Sources/TallyDrive/Adapter.swift:46-50,113-114`, `Protocol.swift:89`).
- Python, TypeScript and Ruby always send an array on took, empty without
  observations and populated otherwise. See under `spock/plugins/`
  `pypi/spock-trace/src/spock_trace/drive.py:246-258`,
  `npm/spock-trace/src/drive.ts:275-279` and
  `rubygems/spock-trace/lib/spock/trace/drive.rb:175-178`.
  The #208 adapter does likewise at `ebcdf73`,
  `research/replay-collisions/collisions.py:18-19`.
  No inspected producer emits null or an object for saw.

**Recommendation for Josh.** Keep M1 experimental and document omission
as mandatory for this revision. To support hook-free SDK replies, approve
an explicit profile amendment allowing exactly omission and the empty
array. Keep nonempty arrays, null and wrong types fail-closed. The ordinary
decoder would silently discard malformed values if reused unchanged.

## Shortcuts

No new shortcut or protocol change. Producer inventory is source inspection.
Only the cache fixture ran through publication. No SDK, Swift, offline
reader, Lean or campaign runs. No broader hook replay claim.
