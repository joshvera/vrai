# Replaying concurrent requests (#199)

Design only, Vrai `32eb6f732690a699022187942e58013575cc1a0e` (includes #195).
Keep the sequential campaign. Add short, resettable races from two input
families, disjoint guard cases and deliberately colliding walks. Save both
the choices we can force and the history we actually saw. A reviewer can
always recheck a complete history. Recreating a race on a live backend
requires a separate result.

## Evidence at the base

- `spock/crates/spock/src/trace/drive.rs:130-135,243-274` starts each seed
  and waits for one apply reply containing outcome, state and optional
  `saw`. The loop in `spock/crates/spock_trace/src/drive.rs:443-478` applies,
  inspects and pushes before picking again. Intermediate observations
  cannot issue a second request. See `docs/F0022-in-process-driving.md:14-16,94-115`
  for scope, reset, enabledness and refusal checks.
- There is already an offline order search. See
  `spock/crates/spock/src/trace.rs:106-110,186-198` for repeated `--log`,
  clocks, and breadth-first `--strict` on trailing refusals. Ordinary
  coverage gates do not all work there. Use the interval and observation
  rules in `spock/docs/rfds/F0004-concurrent-drivers.md:205-227,286-299`.
  A generator that issues overlapping requests is a separate capability.
- `spock/docs/rfds/F0006-keyed-case-lanes.md:76-108` and
  [testbed Check 2](https://github.com/joshvera/conformance-testbed/blob/3c672a881c9f5ded920aeb90b56f5dba8e2634f0/crates/drivers/striped/results/1b/check2_table.md#L1-L20)
  agree. Below are trace catches per 100 seeds (101–200), four lanes,
  one run each. The denominator counts seeds for each injected bug.

| Bug | A uniform | A2 concentrated pair | B disjoint guards | C mixed |
|---|---:|---:|---:|---:|
| hot_mask | 0 | 5 | 21 | 4 |
| lost_update | 69 | 98 | 0 | 92 |
| overdraft | 40 | 27 | 0 | 18 |
| held_leak | 7 | 13 | 0 | 5 |
| correct store | 0 | 0 | 0 | 0 |

Testbed references below use that SHA under `crates/drivers/striped/`
unless marked repo-relative. `README.md:52-80,91-100` separates the earlier
10 and 12 catches from Check 2 with its revised packer.
`src/bin/f0006b.rs:5-11,22-26,253-284` packs prefixes only if their key sets
are disjoint, skipping conflicts. Last inputs and probes run alone.
Two calls on one key can occur in sequence but cannot race in B. More B
seeds cannot fix that exclusion. Conversely, disjoint model keys can
share implementation metadata. These are published measurements on one
store. Neither the issue shorthand nor these counts identify a particular
internal interleaving. The schedules below are derived from source.

## What to record and control

Use one coordinator and one outstanding call per lane against the same
fresh instance. Generate concrete inputs before a race from the reset
state or a checked sequential prefix. Alternate boundary-reaching cases
on distinct keys with two lanes forced onto one key, then vary keys,
amounts and release order with seeded walks. Keep disabled attempts.
Avoid querying enabledness against a fictitious intermediate global state.

The following is logical content for a versioned attachment, pending
replay23. Separate three ordered records with stable IDs across shrinking.

1. **Plan.** Identify reset group, seed, generator version, family, bounds,
   lane and local index, call ID, action and exact typed arguments,
   prefix, race, joins and serial probes. Include input dependencies
   (e.g. a returned handle), initial fixture and clock/random inputs.
2. **Decisions.** Record every grant in order, naming call ID, checkpoint,
   visit number and prerequisite events. At a grant allow that worker to
   advance to its next stop. Record arrivals separately. At a join await
   all named returns. Replay consumes the saved grants from reset, without
   drawing again. Unknown IDs, cycles, missing visits, extra grants or
   wrong reset state invalidate replay. A blocked grant hits a bounded
   watchdog and yields an incomplete attempt.
3. **History.** Under one lock assign consecutive event numbers at client
   invocation and return. Release the lock during work. Pair by ID. Save
   status, returned fields, refusal reason, errors, actual checkpoint
   order, reset observation, quiescent snapshots and probe results.
   Require one matching return per invocation, lane order, satisfied
   joins and a counted final marker over the complete record. Validate
   against the plan and digest before judging. Reject duplicates, gaps,
   truncation and trailing events as evidence errors. This borrows the
   completion principle from `docs/research/trace-completion.md:62-79`
   without putting scheduler records on that proposed stream.

**Controlled fixture.** Instrument named safe stops such as after unlock
and before publication. Serialize segments between stops, pin external
inputs and record the hook map/version. Require the same stops and event
order on the original. A missing hook on a replacement makes that replay
unsupported. Do not force the old result into the new execution.

**Opaque backend.** Gate lane dispatch and joins only. Log actual intervals
at the client boundary. Dispatch together does not guarantee overlap or
the same server order. Record attempts, realized overlaps, matching
failures and timeouts separately. A missed required overlap is a schedule
miss. A legal overlapping retry cannot erase a prior counterexample.

## Which histories pass?

Freeze a named model, admissible initial states, observation projection,
response mapping and concurrency semantics. For an atomic API, require
some total order extending lane order and every return-before-invoke
edge. Overlapping calls can go either way. Neither request order, reply
order nor internal tickets decide the winner.

Search from every compatible initial state. Choose any call whose
predecessors are consumed, branch over allowed model transitions with
matching arguments and returned values, and retain all compatible states.
Use the model's declared hidden-step closure and final obligations.
A join snapshot constrains the same path by stutter before later probes.
A successful call contributes only its own result, e.g. `bal[A]` from
`src/lib.rs:59-75`. Reading global state after return can attribute a
different call's write to it. Record missing fields as unknown and fail
the evidence gate if required fields are absent.

For the first slice, use one race per reset group. Put the observed initial
state and serial setup in a prefix log. Make every lane depend on its
end. Emit taken calls with own return ordinal and other lanes' completed
counts sampled at invocation, counting even omitted calls. A final log
depends on all lanes and contains a full stutter snapshot and serial
probes. Run breadth-first `spock trace` with a named `--log` per log and
`--strict`. Keep raw IDs mapped to lines. Test this translation against
explicit enumeration before relying on it.

F0004 drops in-flight refusals. Label that result projected conformance
only where omitted refusals are guaranteed effect-free. For full
linearizability, retain each refusal as an ordered candidate with the
contract's error result and unchanged state where required, e.g. only
when the cap guard fails at that point. If the checker cannot express
this, return inconclusive for that claim. Likewise a split-phase model
needs matching invocation and completion actions with correlated IDs
and its own transition rules. Do not impose atomicity on it.

A legal path witnesses consistency. Exhaustion with no path rejects.
Keep the conflicting IDs, observed values, predecessor constraints and
search diagnostic. A cap on search, unknown effects, unsupported call,
transport ambiguity or pending response gives no conformance pass or
semantic rejection. Never drop a timed-out write and continue as clean.

## Two regression histories

Use testbed repo `specs/bank/bank_cap8.spock:8,15-21` (zero balances,
deposits of 1 or 2, cap 8). A and B map to different stripes
(`src/lib.rs:28-36`, `src/store.rs:168-174`). Arrows below give actual
returned balances. These are proposed controlled executions.

**Cross-key stale mask** (`src/store.rs:268-289`). From reset deposit
2 twice on A, reaching 4 with its hot bit clear. Use two lanes.

1. Invoke X = deposit(B,1). Stop after line 285 before publishing the
   saved zero mask. B is now 1.
2. On the other lane run Y = deposit(A,1) → 5 then Z = deposit(A,2) → 7
   to completion. Both publish A's hot bit.
3. Resume X. Its stale whole-mask store clears A's bit. X → 1.
   Join and observe A=7, B=1. Alone run P = deposit(A,2) → 9.

XYZ, YXZ and YZX all require P to refuse. The barrier alone looks fine.
The fast path trusts the cleared bit. Publishing X before Y instead
leaves A hot and P refuses. Starting A at 6 would already set the bit
in X's saved mask and spoil this reproducer.

**Same-key lost update** (`src/store.rs:213-230`). Reset. Invoke U =
deposit(A,1), pause after reading 0 before reacquiring the lock, then
invoke V = deposit(A,1) and pause at the same point. Finish U → 1,
then V → 1. Join sees A=1. Either serial order must return 1 then 2 in
that order and leave 2. Even without the snapshot the two results
reject. As a positive control let U write first, delay its reply, and
let V read 1 and return 2 before U returns 1. That history passes.

## Replay and reduction

Follow `docs/F0024-agent-loop.md:64-109` and
`docs/research/agent-loop/composition.md:12-19`. Freeze and hash the
contract, projection, fixture, bounds, gates, adapter and scheduler.
Bundle the records, logs, mismatch and hashes with source revisions,
build features, tool versions, environment, reset instructions and
exact build, offline check, live replay and campaign commands. Include
the original suite manifest and coverage, even for a tiny reproducer.

- Rebuild logs from history on a clean checkout and independently
  reproduce the verdict. Verify identities and completeness first.
- On the original target reproduce the same violation from reset.
  Compare controlled decisions and normalized observations. For opaque
  runs report frequency under a fixed retry budget and retain misses.
- Preserve the original. Delete unrelated groups, lanes and chunks of
  calls with their dependent events, then simplify grants, keys and
  amounts. Preserve required overlap, key equality or separation and
  setup dependencies. Recompute clocks from fresh execution. Keep a
  candidate only on the same semantic failure at the surviving calls
  under the frozen contract, independently rechecked. Record attempts,
  parent digest and ID mapping. Label flaky reductions with counts.
- A reviewer checks the repair diff and unchanged contract, replays both
  histories live on the fix and reruns the full original campaign with
  its gates. Recheck new observations against the model. Different legal
  winners can pass. Report unsupported schedules and misses separately
  for each backend. Only sampled conformance on realized schedules follows.

## Budget and delivery

Compare 100 × 65 sequential calls with 50 B-style and 50 collision
seeds each split across fresh groups and capped in total
at 24 lane calls plus 41 serial calls (6,500 calls
per campaign). Charge setup and probes, count resets and snapshots
separately. Run both backends on identical plans. This proposed split
does not replicate Check 2's 100 seeds per arm. Preserve the original
sequential gate and budget the second campaign separately.

For reset cost R, call cost C, snapshot S and grant cost G, estimate
wall time per group as R + serial calls × C + longest lane time +
contention + snapshots × S + grants × G + checking. Controlled segments
can cost the full sum of lane times. Sequential execution pays one order.
For lane lengths nᵢ summing to N, at most N! / ∏ nᵢ! merges precede
clock pruning, each with model branching. Four lanes of six admit over
two trillion merges. Start with pairs, cap bursts at four single calls
(24 orders), and report search states, peak memory, wall time, overlaps
by key class and failures per second. Cap retries and shrink trials
separately, e.g. 10 and 100 per failure. Report exhaustion and actual
spend including resets. Equal call budgets imply no wall-time guarantee.

### Smallest implementation sequence and #199 checks

1. **Observations.** Hand-check both histories as fixtures against the
   multi-log translation. Reject both mutants, accept both controls,
   reject a read that sees a write invoked only after the read returns,
   and distinguish an unjudged refusal and search exhaustion from success.
2. **Schedules.** Add a two-lane fixture coordinator. Repeat each saved
   grant list ten times from reset with identical histories on its pinned
   mutant. Require zero failures on correct controls. Check that disjoint
   packing never satisfies the same-key overlap gate. Retain one-lane
   F0022 behavior.
3. **Replay.** Shrink padded fixtures back to the essential races. On a
   second checkout reproduce offline and live, reject a removed return,
   changed model or reordered grant, and show a repaired run plus full
   campaign. Exercise dispatch-only replay with a forced overlap miss.

These map #199's design close criterion to reviewable schedules,
observations, portable replay and two breaking examples. They are future
acceptance tests. No runtime support or replacement qualification is claimed.

### Decisions still open

- **Josh:** Which backend exposes safe stops, what overlap and retry
  thresholds gate replacement, and which observed fields are mandatory?
  Can replay23 carry a versioned attachment, hashes, parent links and
  separate offline, controlled and dispatch-only outcomes? Its owner
  decides encoding and commands.
- **Advisor:** Is an in-flight refusal an atomic disabled action, a
  separately modeled response or outside the claim? Which hidden steps
  may cross a join, and does acknowledgement promise an effect before
  return? Resolve these per contract before interpreting a pass.

## Shortcuts

Research used source and published tables. No historical seed was rerun.
Deliberately defer live hooks, a refusal-aware checker and package tooling
to implementation. Until the checks above land, timing may escape replay,
projected checks may miss wrong refusals and portability remains untested.
