# What a drive failure forgets

[#208](https://github.com/vrai-lang/vrai/issues/208) · Codex · `codex/replay-loss`
· design only at requested base `800b50051b29af7f4453a4484a557cb3516f59c2`.
Fetched main had advanced to `802c4aa8a66986896d17add3590d3bb488da6c83`
with the cited drive, engine and replay passages unchanged.

**Recalled scope.** The issue and `failure-replay.md:313–319` warn that
a different execution can look like a reproduction. The proposed first
profile already excludes hooks, refusals and unsupported calls
(`failure-replay.md:183–196`). Keep that exclusion. The collisions below
concern the failed drive reply and a batch check of its trace, not a
verified capture of all replies. A matching batch rejection alone cannot
establish which calls or observations led to it.

## Observed in source

Paths below start at `spock/crates/`. D denotes `spock_trace/src/drive.rs`,
W denotes `spock/src/trace/drive.rs` and E denotes `spock_engine/src/trace.rs`.

1. W:243–274 decodes the outcome and caches the post-state and ordered
   `saw`. Missing or non-string `why` defaults to empty and non-array
   `saw` to no hooks. Capture before those defaults to detect bad evidence.
   D:449–459 records the input before apply, then checks hooks before
   branching on the outcome.
2. D:271–272,460–484 names a taken action with arguments and end state.
   With no hidden steps and `Holds::All`, refusal returns `refused_enabled`
   with a diagnostic before adding a line. Other refusals emit only
   `{"stutter":true,"state":end}`. Unsupported retires that input without
   a line. A stutter excludes even a no-op action (E:1542–1543).
   Inputs survive separately. If every call emits one line, position
   still identifies the refused input. A silent call breaks that inference.
3. D:495–533 skips empty hooks. Otherwise it marks the pre-call session,
   pushes unnamed hook states oldest first and then the end state.
   Rewind restores the frontier, history and counters (E:961–985).
   On success the temporary lines disappear and the ordinary outcome
   starts from the mark. On a push error drive rewinds but appends the
   unnamed prefix through the first failure, labels it during or after
   in prose and returns before ordinary outcome handling. Later observations
   never enter the trace. This describes well-formed events. Conversion
   errors take the earlier spec-error path (D:515,565–569).
4. D:571–596,603–612 builds the rejection from retained lines.
   W:181–200 sends failure, seed, step, inputs, trace and message.
   The optional rejection object and original replies are absent.
   Both conformance and enabled refusal exit 14.

## Constructed collisions

These are deductions, not captured runs. Use a fully observed model with
initial x = 0, legal values 0 and 1, no path from 0 to 1 and the advertised
zero-argument inputs disabled at 0. Write 0 and 1 for complete state
objects. Hold the model, options, seed and handshake fixed within each pair.

All three comparisons omit the elapsed time in the rejection message.
The trace summary prints it in seconds to two decimal places, so the
same trace can produce different message text across runs.

**Which input refused?** Advertise [A,B,C], disable periodic probes and
allow three calls. With no enabled input the picker falls back to the
live disabled list (D:420–451). At seed 31 the first three draws are
15517599431202433770, 13606743526313246680 and 9312843868474496213
by `spock_engine/src/walk.rs:270–292` (arithmetic checked independently).

| Call | Left | Right | Retained line |
| --- | --- | --- | --- |
| A | refused at 0 | unsupported | stutter 0 on left only |
| B | unsupported | refused at 0 | stutter 0 on right only |
| C | took at 0 | took at 0 | named C at 0, rejected |

The first index is 0 of 3. The second is 1 of 3 on the left and 0 of
2 on the right, both B. The third is 1 of 2 in [A,C] and [B,C].
Two calls suffice to lose attribution. C supplies the common failure.
Both replies have seed 31, step 3, inputs [A,B,C], conformance failure,
trace [initial 0, stutter 0, C at 0] and the same rejection message
from line 3. Even totals agree. With only a refusal and no silent call,
changing its reason alone also disappears from the stutter.

**Which hooks passed?** Advertise only C. Compare one took reply ending
at 0 with no hooks against the same reply with [0]. The temporary 0,0
can both stutter. After rewind both named C checks fail identically at
line 2, step 1. Even a one-to-one input/line count cannot certify no hooks.

**What followed a bad hook?** For that same call compare took replies
with [1] ending at 0 and [1,0] ending at 1. Both stop at the first 1,
leaving [initial 0, unnamed 1], the same during-call message and all
other failure fields equal. Even replacing took with refused at 0 in
the first reply is invisible because the hook fails first.

## Minimum evidence and experimental reader tests

Given fixed reset, model, mapping, limits and ordered inputs, the first
pair needs one bit identifying the refusal slot. In general bind the
returned outcome to each input occurrence, including silent calls.
The second pair needs hook presence. For arbitrary calls retain each
ordered sequence with repetitions and explicit boundaries, including
known empty, and distinguish the post-state from the last hook. The
third pair needs the as-returned suffix and end for whole-reply identity.
For checked-prefix identity only, locate the first failure by call and
phase (hook ordinal, end, ordinary outcome or finish). Derive that
location by replay where possible. Never claim an unchecked tail passed.
Reason text is needed only to distinguish reasons. Counts, prose and
seed regeneration cannot recover missing observations.

For each pair, first accept an intact self-replay within its supported
scope. Offline, hold an independently pinned original fixed and substitute
the other transcript. Live, reset and issue the recorded inputs against
an adapter returning the other replies. Neither may report exact equality
where the claimed scope distinguishes the pair. Two internally consistent
captures can each be valid. Without a reference, consistency alone cannot
tell which happened.

- Swap refusal slots, omit a silent call or change a refusal to a taken
  no-op. Reject misalignment even with equal states. Exercise repeated
  identical inputs. Test enabled refusal with no final line against a
  conformance failure with the same exit. Recompute enabledness from
  the pre-call frontier, including mixed and hidden cases.
- Drop, duplicate, reorder or move a hook across calls, or substitute
  the end for a hook. Use distinct reachable states for order tests.
  Reject missing or malformed evidence passed off as known empty.
  Include a passing hook path whose named action succeeds only from
  the original frontier to catch readers that forget to rewind.
- Force an unreachable hook followed by a legal end, then legal hooks
  followed by an unreachable end. Require the correct first phase and
  ordinal even if the final state alone would pass in the first case.
  Reject changed tails for whole replies and decline stronger claims
  when only a prefix survives. Existing fixture intent appears in
  `spock_trace/tests/drive_rooms.rs:171–188`.

Keep any future check behind an experimental flag until it fails on a
breaking model and passes full-corpus CI. Link both results before
promotion (root `AGENTS.md:25–30`).

## Open decisions for Josh

- Which claim should replay make about observations after the first error?
- Which refusal distinctions, including reasons, matter for exact replay
  and for a repaired candidate? How should mixed or hidden cases count?
- Where should versioned evidence live, and which older captures qualify?
  Wire changes and refusal policy remain open.

## Shortcuts

[#208](https://github.com/vrai-lang/vrai/issues/208) stays open for
capture and offline/live parity tests. No reader or protocol was changed
and no binary runs were made. Stream completion (#159), concurrent
schedules (#199) and package delivery (#207) remain separate.
