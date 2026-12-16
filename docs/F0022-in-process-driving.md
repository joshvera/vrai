# F0022: Driving a system in process, with no log in it

Status: prototype on branch `claude/project-thread-8dvjnv` (`spock_trace::drive`). Two targets
driven; the rest is proposal.

## Purpose and scope

A user who wants to test an implementation against a Spock model should write one adapter: a
method per input the model gives, and an observation of the state the model names. Spock
then drives the implementation step by step, in the same process, and checks each step
against the model as it happens. Nothing is logged or instrumented inside the
implementation. That is the shape of quint-connect, with Spock's oracle.

This note covers the Rust library surface. The TypeScript driver, concurrent targets
(F0004) and the testbed harness are out of scope except where named under "Next".

## Where we were

Every piece existed except the loop that joins them:

| Piece | Where | State before this note |
| --- | --- | --- |
| Generated `Driver` trait, `Action`, `Action::all()`, `dispatch`, `Observation` | `spock types --lang rust` (F0001) | Shipped. One method per input, `Result<Applied, DriverError>`. |
| Step-at-a-time trace check | `spock_engine::trace::Session` (`push`, `peek`, `enabled_many`, `finish`, `mark`/`rewind`) | Shipped, in process. |
| `spock trace --session` | stdio wrapper over `Session` | Shipped (fork PR 76). |
| Run loop: pick an input, apply, observe, check | conformance-testbed `harness` crate | Out of tree. Talks to a `spock` subprocess over JSON lines. Inputs come from plans made before the run (`--cover` witnesses, `spock walk` seeds). |

F0001 said "an in-process driver is future work". The drivers were already adapters: the kvs
and redb drivers call the system's API and read its getters, and log nothing. What was
missing is a library a user's `cargo test` can call, which picks inputs while the run goes
rather than from a plan.

### Compared with quint-connect

| | quint-connect | `spock_trace::drive` |
| --- | --- | --- |
| User writes | `Driver::step(&Step)` with a `switch!` over action names, and `State::from_driver` | The generated `Driver` trait: one typed method per input, and `observe` |
| Inputs | Quint simulator writes ITF traces first; the driver replays them | Chosen during the run, from the inputs the model enables in the states the run could be in now |
| Oracle | Implementation state equals the spec's next state | Some behavior of the model matches every observation (`spock trace`) |
| Nondeterminism | The driver must read the spec's `nondet` picks and reproduce them | The system resolves it; any resolution the model allows matches |
| Steps the system takes alone | Not supported | Hidden actions (absorbed), or an input hook |
| Refusals | Not checked | A refused input must change nothing; refusing one the model enables in every possible state fails (strict, RFD0016) |
| Process | `quint` subprocess, then replay | One process; the model is compiled once per drive |

The oracle difference is deliberate. Predicted-state equality forces the driver to replay the
spec's choices, and is the oracle spock-pin rules out. Matching against any behavior lets the
system choose, and lets hidden steps come between observations.

Batch replay also cannot react. If an implementation takes a step the plan did not predict,
every later input in the plan may be disabled. Choosing inputs from the session's current
states avoids that.

## The interface (implemented)

The shape follows upstream 0.16's turmoil runner (`LEDGER.turmoil().seeds(..).coverage(..)
.assert_conforms(..)`), so drive is a third way to produce a trace beside recording and
simulating, under the same names:

```rust
pub trait Adapter {
    fn inputs(&self) -> Vec<Input>;            // Action::all()
    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError>;
    fn observe(&self) -> Result<Value, DriverError>;
    fn saw(&mut self) -> Result<Vec<Value>, DriverError> { Ok(vec![]) }  // states seen mid-call
}

spock_trace::adapter!(Store, MyDriver, generated);   // from the generated Driver

let report = Spec::new("specs/kvs.spock", Some("small"))
    .drive()
    .seeds(0..200).steps(30).disabled_every(4)
    .coverage(Coverage::new().require_all_actions().require_all_fields().max_stutters(0))
    .assert_conforms(|| Ok(Store(MyDriver::new())));
// report: DriveReport { seeds_run, steps, refused, unsupported, taken, coverage: CoverageSuite }
```

`Applied` and `DriverError` mirror driver contract v2: `Took | Refused | Unsupported` and
`Broken | Unmodelled`. The user writes the generated `Driver` trait and nothing else. The
`adapter!` macro bridges it to `Adapter`, so generated code keeps no dependency on
`spock_trace`. `run` returns the failure instead of panicking. A failure is one of the
turmoil runner's kinds, plus the refusal check it lacks:

- `Runtime(DriverError)`
- `Conformance`, with `spock trace`'s `Rejected` on the failing trace
- `Coverage`
- `RefusedEnabled`
- `Spec`

`Coverage` and `CoverageSuite` are the crate's own. Coverage is checked over all seeds
together. An empty range after seed replay fails coverage even without gates.
A refusal's stutter line does not count against `max_stutters`, so the strict
default (`max_stutters(0)`) works with refusal probes.

### One run

1. Open a `Session` on the model once. Each seed is one run: `Session::reset`, a fresh
   system, and picks drawn from that seed alone.
2. Push the initial observation as line 1.
3. At each step, ask `enabled_many` about every input from `Action::all()`, all at once
   against the current state set. Each answer is `all`, `some` or `none`.
4. Pick uniformly among inputs that are not `none`. With `disabled_every(n)`, about once in
   `n` steps pick a `none` input instead, which the system must refuse.
5. Apply the input:
   - `Took`: observe the state and push `{action, args, state}`. A refused push fails the
     run with `spock trace`'s report.
   - `Refused`: if the model has no hidden actions and the input is `all`, fail with
     `RefusedEnabled`. Otherwise observe and push a stutter line, which checks that the
     refusal changed nothing.
   - `Unsupported`: drop the input for the rest of the run.
6. After the last step, call `finish` for the final closure under hidden steps. With
   `coverage`, check the run's trace whole and add it to the suite.

A conformance failure carries the seed, inputs, trace and diagnostic. After a session
failure, drive attaches a rejection report only if independent replay rejects the
trace. Replay uses default limits, so it can accept a trace that exceeded the
session's state limit. Rerun the seed with `SPOCK_DRIVE_SEED`. A coverage failure
concerns the whole range. An empty range has no run to replay.

### States seen during a call

Observing after `apply` returns misses a state the system passes through inside one call.
Upstream's socket.io finding is such a state: `delAll` emits `leave-room` while the socket's
own index still lists the room. Upstream's cores observe at each event because they record
from the target's own hooks. `Adapter::saw` gives drive the same reach. The adapter listens
on the system's hooks (an event, a log record, a `spock_trace` collector) and returns the
states it saw during the call, in order.

Drive checks the states as a chain that ends at the state after the call. It marks the
session, then pushes each state seen and then the state after the call as unnamed lines; an
unnamed line matches a stutter or steps of the model from the line before. Then it rewinds.
The call's own named line is then checked from the state before the call, as without hooks.
So the run passes through every state seen, in order, ends where the call left the system,
and the model takes the input from the state before to the state after.

A state no chain of model steps explains fails the run, and so does a state after the call
that doesn't follow from the last state seen. The second was a gap in the first version,
which checked only the states seen: `tests/drive_cache.rs` has a put whose listener sees
every held-back write published to disk, which the put then takes back. Each state is the
model's (after a flush, and after the put), but durable writes stay durable, so the second
can't follow the first. The failing trace ends with those
unnamed lines, so `spock trace` rejects it too. `tests/drive_rooms.rs` shows this on a
socket.io-like adapter: the stale event conforms when observed only after the call, and
fails once the hook reports it.

### Nondeterminism

The model's choices are the action arguments the driver gives, so no separate picks are
passed. Choices the system makes, such as which key to evict or when to write back, are not
passed either: the observation shows what the system chose, and the session keeps every
model state consistent with it. If a test wants to steer such a choice, the model exposes it
as an input argument.

### Steps the system takes alone

There are two options, both shown in `tests/drive_cache.rs` on a write-behind cache:

- **Absorb (`background` model):** the write-back is a `hidden` action. It may run any number
  of times between two observations. The adapter only has `put`, and the cache writes back
  whenever its own policy says. This costs strictness: a refusal no longer fails on `all`,
  and a bug that a hidden step can explain goes unseen.
- **Drive (`hook` model):** the write-back is an input, `flush`. The adapter calls the
  cache's own `flush`, and the model chooses when. This is the sans-IO style, and the same
  idea as the raft-rs Ready effect: a handler the driver controls.

The model's roles (F0011) already say which applies: an input is driven, and a hidden action
is absorbed. Steps the system takes and logs itself (`Role::own`) need a wait, which is
listed under "Next".

## Results

These are release builds in the cloud container.

| Target | Model | Runs x steps | Time | Result |
| --- | --- | --- | --- | --- |
| kvs, from the testbed's `consensus::kvs` | `small` | 200 x 30 (4,503 taken, 1,497 refused) | 0.31 s with spec load and compile | conforms; every action taken |
| kvs `NoConflictCheck` | | | | diverges at `close_tx` (run 113) |
| kvs `RollbackKeepsOpen` | | | | diverges at `rollback_tx` (run 0, step 5) |
| kvs `TwoOpenAtMost` | | | | `RefusedEnabled` at `open_tx` |
| cache, write-behind (capacity 2) | `background` | 100 x 20 | 0.13 s for 4 tests | conforms with hidden write-backs |
| cache `WriteBackLoses` | `background` | | | diverges |
| cache, flush only | `hook` | 100 x 20 (301 flushes) | | conforms |
| cache `FlushSkipsLast` | `hook` | | | diverges at `flush` |
| rooms, events after both indexes change | `small` | 100 x 20, all actions, all fields, `max_stutters(0)` | | conforms; refusals don't count as stutters |
| rooms, stale `leave-room` (as socket.io's `delAll`) | `small` | | | conforms when observed only after the call; fails at `leave_all` with the hook |

The kvs driver has the same method bodies as the testbed's `drivers/kvs`. The generated code
from this build is byte-identical to the testbed's `drivers/kvs/src/generated.rs`.

Cost: no engine or search code changed. The only engine edit makes `walk::Rng` public. Each
step costs one `enabled_many` and one `push` on the in-process session: about 50 µs per step
on kvs, including JSON-to-`Event` reading. The testbed spends that time on a pipe round trip
to a subprocess.

## Other languages (implemented)

Python, TypeScript and Ruby drive from upstream's per-language `spock-trace` packages,
vendored under `spock/plugins/` (see its README for the fork's changes). Each gains a `drive`
beside the recorder: Python `spock_trace.drive`, npm `drive`, Ruby `Spock::Trace.drive`. They
reuse the packages' report, error, binary lookup and coverage types: a failure is a
`SpockConformanceError` (Ruby `ConformanceError`) carrying the seed, the inputs and the run,
and the result carries `seeds_run` and a `CoverageTracker`, as the turmoil runner reports.
States seen during a call come from the packages' own hooks: whatever the system records on
the active recorder during `apply` (`emit_observe`, `getActiveRecorder()`), plus an optional
adapter `saw()`.

They are thin clients of `spock trace drive SPEC` (`crates/spock/src/trace/drive.rs`),
which runs the loop with `spock_trace::drive` itself: it picks each input, checks each step,
keeps the coverage and replays `SPOCK_DRIVE_SEED`. A package only starts a system, applies
the inputs spock sends and answers with the state after and the states seen during the call.
The protocol is JSON lines with a version: spock sends `{"protocol": 1, "inputs": [..]}`,
`{"start": {"seed": N}}`, `{"apply": {"action", "args"}}` and finally `{"done": REPORT}`;
the package answers `{"state"}` and `{"applied", "why", "state", "saw"}`. A `took` or
`refused` reply needs a post-step `state` object even if nothing changed. Missing or
non-object state fails at runtime (150). An `unsupported` reply may omit it.
For a conformance failure the package reruns the trace with `spock trace check`
to include the recorder's report.

This follows Leo's framing of check and drive as two sides of one interface, each batch or
streamed:

| | batch | streamed |
| --- | --- | --- |
| `spock trace check SPEC` | a trace file or `-` | `--stream` answers nonblank lines until failure or clean EOF. A read error returns an error and exits 150 even after a matching prefix. |
| `spock trace drive SPEC` | `--plans`: a line of inputs per seed, for a deterministic system and `check` afterwards | the default: the protocol above |

`spock trace --session` stays as hidden plumbing under `check --stream` and for probes
(`peek`, `enabled`); it is no longer what the packages speak. Bare `spock trace SPEC TRACE`
still means `check`.

Since spock picks, a seed gives the same run from every package and from Rust's
`spock_trace::drive`. `spock/plugins/crosscheck.py` drives the write-behind cache from all four
and compares every seed's trace: 100 seeds on each of the two models are identical.
`crates/spock/tests/trace_drive.rs` answers the protocol with a cache written in the test.

## Next (proposal)

1. **Codegen emits the bridge.** `spock types --lang rust --drive` writes the `Adapter` impl
   and a test that checks the generated file is current, replacing `adapter!`.
2. **Observation without JSON.** Build `Seen` straight from the generated types instead of
   going through `serde_json` and `trace_line`. This only matters for wide states.
3. **Probes on copies.** For an adapter that is `Clone`, try each enabled input on a copy and
   `peek` it, as the testbed's `replay_probing` does. That is the testbed's strongest tier.
4. **Waiting for the system's own logged steps.** Add `Adapter::settle() -> bool`, then push
   an unnamed line and use `Session::owes` for quiescence (F0010).
5. **Goal-directed picks.** Weight the pick by `--cover` goal paths, as `spock walk` does,
   instead of choosing uniformly.
6. **Move the testbed harness onto it.** `harness::replay` keeps its plans, but talks to the
   session in process.
7. **redb.** The redb driver needs the effect-trait build and `HARNESS_PARTIAL_FIELDS`. Moving
   it is the next real-target check.

## Commits

fuzztla, TLC and Apalache are not involved. Prototype base: vrai `main` ef02766.

## Shortcuts

Deliberately deferred work. Each one has an open [`shortcut`](https://github.com/vrai-lang/vrai/issues?q=label%3Ashortcut) issue that says what was skipped, why, the risk and what closes it.

- [#159](https://github.com/vrai-lang/vrai/issues/159): streamed trace verification has no explicit end-of-stream marker. #153 repairs the incomplete-evidence paths and leaves the marker as a separate design question.
