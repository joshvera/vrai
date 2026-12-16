# spock-trace

Record a Python run with standard `logging`, callbacks or explicit steps, then check
it against a model with [`spock trace`](https://github.com/leostera/spock).
The recorder uses only the Python standard library (Python 3.10+).

For pytest integration (`@pytest.mark.spock` and the `spock` fixture), see
[`pytest-spock`](../pytest-spock/).

## Install

```sh
pip install spock-trace
# or
uv add --dev spock-trace
```

For validation and model-driven runs, use a compatible local `spock` executable.
The package looks for `spock_bin=...` first, then `SPOCK_BIN`, then `spock` on
`PATH`. The examples below use the API in this checkout. Run the ledger examples
from this package directory with its `src` on the Python import path and the
[stock ledger fixture](tests/fixtures/stock_ledger.spock) available.

## Record a run

### Use standard logging

The ledger starts with two free units. Each successful action logs its post-state.
Only the test needs to import `spock_trace`.

```python
import logging
import spock_trace

class Ledger:
    def __init__(self, free: int, logger: logging.Logger | None = None) -> None:
        self.free = free
        self.held = 0
        self.log = logger
        self._record("init")

    def _record(self, event: str) -> None:
        if self.log is not None:
            self.log.info(event, extra={"free": self.free, "held": self.held})

    def reserve(self) -> bool:
        if self.free == 0:
            return False
        self.free -= 1
        self.held += 1
        self._record("reserve")
        return True

    def cancel(self) -> bool:
        if self.held == 0:
            return False
        self.free += 1
        self.held -= 1
        self._record("cancel")
        return True

with spock_trace.expect("tests/fixtures/stock_ledger.spock", model="conserved") as rec:
    ledger = Ledger(2, rec.logger())
    ledger.reserve()
    ledger.cancel()
```

`expect` closes the recorder and checks the trace when the block exits normally.
If the body raises, it closes the recorder and lets the exception propagate.

### Build the same trace explicitly

```python
from dataclasses import dataclass
from spock_trace import Trace, assert_conforms

@dataclass
class Snap:
    free: int
    held: int

trace = Trace(Snap(2, 0))
trace.step("reserve", Snap(1, 1), [])
trace.step("cancel", Snap(2, 0), [])

assert_conforms(trace, "tests/fixtures/stock_ledger.spock", model="conserved")
```

### Connect existing instrumentation

- Use `init={...}` with `expect` if the system emits only transitions.
- `rec.logger()` creates a dedicated logger. Use `loggers=["my.service"]` or
  `rec.attach_logger("my.service")` for existing loggers. Closing removes the
  attached handlers and restores the previous levels. Named loggers are shared.
- Use `log_mapper=fn` to translate a `logging.LogRecord` into `("init", state)`,
  `("step", action, state)`, `("observe", state)` or `None` to skip it.
  `rec.callback(fn)` and `rec.async_callback(fn)` adapt sync and async hooks.
- `Recorder` uses context variables for the active recorder and locks for shared
  state. Tasks can inherit the same recorder. Default sanitization can drop
  non-JSON values, so check that the fields you need reach the trace.

## Validation and coverage

Checks run locally. Leave `daemon` unset or pass `daemon=False`. Requesting
`daemon=True` or supplying any non-`None` `socket` raises `SpockProtocolError`
before the checker starts, even with `daemon=False` and an empty socket string.

`assert_conforms` and `expect` default to `require_all_actions=True`,
`require_all_fields=True` and `max_stutters=0`. Use `model=...` to select the model.

- `partial=True` relaxes all three defaults. Explicit gates still apply.
- `actions=False` relaxes the all-actions default. `fields=False` relaxes the
  all-fields default and makes the recorder emit `{}` states. Passing it to
  `assert_conforms` on an existing trace leaves the recorded states intact.
- `check_trace` returns a report and enables only the gates you request.

Pass `coverage=tracker` with a `CoverageTracker()` to accumulate matching runs.
Use `tracker.assert_coverage(require_all_actions=True, require_all_fields=True)`
to check the reported inventories across the suite. These gates and named
requirements fail with zero recorded traces. A match without a coverage summary
counts toward traces and lines but supplies no inventory or observations. Use
`require_actions=[...]` and `require_fields=[...]` to require specific observations.
A supplied summary missing a required field raises `SpockProtocolError` before
credit. Extra fields are allowed.

The runner reads version 1 and version 3 JSON reports. It presents the fork's
`gate_failed` outcome as `coverage` (exit 16). Coverage describes the runs
observed. Even a match with all coverage gates enabled leaves properties such
as liveness unchecked. The Python report omits the CLI's `unchecked` list.

## Drive the system from the spec (experimental)

`drive` starts a fresh system for each seed. The local `spock trace drive` loop
selects inputs and checks the states returned by the adapter. Reuse the `Ledger`
class above with logging disabled.

```python
from spock_trace import TOOK, Gates, Refused, Unsupported, drive

class LedgerAdapter:
    def __init__(self) -> None:
        self.ledger = Ledger(2)

    def apply(self, action, args):
        if args:
            return Unsupported("ledger actions take no arguments")
        if action == "State::reserve":
            return TOOK if self.ledger.reserve() else Refused("sold out")
        if action == "State::cancel":
            return TOOK if self.ledger.cancel() else Refused("nothing held")
        return Unsupported(action)

    def observe(self):
        return {"free": self.ledger.free, "held": self.ledger.held}

report = drive(
    "tests/fixtures/stock_ledger.spock", LedgerAdapter, model="conserved",
    seeds=range(100), steps=30, gates=Gates(require_all_actions=True),
)
```

Return `TOOK` for an accepted input, `Refused(why)` for a guard that left the
state unchanged, or `Unsupported(why)` when the adapter cannot supply the input.
With no hidden steps, refusing an input enabled in every possible current model
state fails the run. Intermediate states from `emit_observe` during `apply` and
an optional `saw()` must fit a model behavior in order.

Use a contiguous seed range. `Gates` applies across runs. Ordinary drive warns
about actions it cannot enumerate and stops if it must omit every action.
Inspect `report.seeds_run` and `report.taken` for what ran. A drive failure
reported as `DriveFailure` (a `SpockConformanceError`) carries the seed, inputs
and trace. Use `SPOCK_DRIVE_SEED=<seed>` to rerun one seed and
`SPOCK_DRIVE_DUMP=<dir>` to write run traces as JSON lines.

For the separate experimental `spock test` worker protocol (`mode = drive`),
`drive_stdio(reset, step)` reads requests on stdin and writes replies on stdout.
`reset` returns initial state and `step(action, args)` returns post-state.
The worker strips the action prefix by default. `drive_object(factory)` wraps
a stateful object for this protocol.

## Deterministic simulation testing (experimental)

`spock_trace.dst` provides Python guest helpers for `spock-dst-wasm`
(`spock test` with `mode = dst` and `runtime = wasm`).

- `Ctl` needs a host providing `/dev/spock_ctl`. It exposes virtual filesystem
  faults and statistics, virtual time, network partitions and healing, fault
  injection, tracing and snapshots where the host supports them. The controls
  include `vfs_power_loss`, `vfs_inject_write_err`, `vfs_inject_torn_write`,
  `vfs_set_max_bytes`, `vfs_corrupt_file`, `vfs_stats`, `time_now`,
  `time_advance_ms`, `time_jump_wall_ms`, `net_partition`, `net_heal`,
  `faults_chaos`, `faults_clear`, `trace_enable`, `trace_read`,
  `snapshot_save` and `snapshot_restore`.
- `WarmLoop` reads `(seed, steps, faults)` runs from `/dev/spock_seed` in warm
  mode, flushes stdio and acknowledges each completed run with `{"done":true}`.
  Without the device it falls back to one run using environment settings.
- `Rng(seed)` gives a reproducible SplitMix64 stream. `Rng()` uses `SPOCK_SEED`
  when it contains an integer and otherwise draws a seed from `os.urandom`.
- `Emitter` buffers JSON lines. Its `step(action, args, state)` puts arguments
  before state. Use `step0(action, state)` for an action without arguments.
- `Spy` records calls and supports `call_through`, `return_value`, `raise_error`
  and `sequence`. Use `Barrier.run` for cooperative generators
  (`yield barrier.arrive()`) or coroutines (`await barrier.arrive()`).

This guest example requires host snapshot support. It resets the Python counter
for each seed. The snapshot covers the virtual filesystem and clocks.

```python
from spock_trace.dst import Ctl, Emitter, Rng, WarmLoop

with Ctl() as ctl:
    ctl.snapshot_save("boot")
    for seed, steps, faults in WarmLoop(default_steps=30):
        ctl.snapshot_restore("boot")
        rng = Rng(seed)
        count = 0
        with Emitter() as out:
            out.init({"count": count})
            for _ in range(steps):
                inc = 1 + rng.below(3)
                count += inc
                out.step("State::inc", [inc], {"count": count})
```
