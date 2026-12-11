# spock-trace

Zero-dependency pure-Python trace recorder, stdlib `logging` bridge, callback/async adapter, and [`spock trace`](https://github.com/leostera/spock) verifier.

- **Zero runtime dependencies**: pure Python stdlib (`>=3.10`), safe for libraries, `unittest`, scripts, and `asyncio`.
- **Zero-annotation production code**: attach to standard Python `logging` (`rec.logger()` or `rec.attach_logger("my.service")`), wrap sync/async trace callbacks (`rec.callback(fn)`, `rec.async_callback(fn)`), or use the explicit thread-safe `Recorder` / `Trace`.
- **Strict coverage by default**: `assert_conforms` and `expect` enforce `require_all_actions=True`, `require_all_fields=True`, and `max_stutters=0` unless opted out with `partial=True` or `fields=False`.
- **Auto-sanitizing & concurrency-safe**: drops non-JSON objects (locks, sockets, exceptions, functions, cycles) in logging/hook payloads, protects shared state with locks, and isolates concurrent `asyncio` tasks via `contextvars`.

For pytest integration (`@pytest.mark.spock` and the `spock` fixture), see [`pytest-spock`](../pytest-spock/).

## Install

```sh
pip install spock-trace
# or
uv add --dev spock-trace
```

Requires the `spock` CLI on `PATH`, via `SPOCK_BIN`, or `spock_bin=...`.

## Usage

### 1. Context manager with stdlib `logging` (zero Spock import in prod code)

```python
import logging
import spock_trace

class Ledger:
    def __init__(self, free: int, logger: logging.Logger) -> None:
        self.free = free
        self.held = 0
        self.log = logger
        self.log.info("init", extra={"free": self.free, "held": self.held})

    def reserve(self) -> None:
        self.free -= 1
        self.held += 1
        self.log.info("reserve", extra={"free": self.free, "held": self.held})

    def cancel(self) -> None:
        self.free += 1
        self.held -= 1
        self.log.info("cancel", extra={"free": self.free, "held": self.held})

with spock_trace.expect("spec/stock_ledger.spock", model="conserved") as rec:
    ledger = Ledger(2, rec.logger())
    ledger.reserve()
    ledger.cancel()
```

### 2. Explicit recorder or `Trace` builder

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

assert_conforms(trace, "spec/stock_ledger.spock", model="conserved")
```

### 4. Drive the system from the spec, with no logs in it (`drive`)

The recorder checks a run the system logged. `drive` makes the run instead: the model picks
each input from those it enables, an adapter gives it to the system, and the adapter reads the
state back through getters. Each step is checked as it happens.

```python
from spock_trace import TOOK, Gates, Refused, drive

class LedgerAdapter:
    def __init__(self, ledger):
        self.ledger = ledger

    def apply(self, action, args):          # one input, through the system's own API
        if action == "State::reserve":
            return TOOK if self.ledger.reserve() else Refused("sold out")
        self.ledger.cancel()
        return TOOK

    def observe(self):                      # the state, in the model's shape
        return {"free": self.ledger.free, "held": self.ledger.held}

report = drive("ledger.spock", lambda: LedgerAdapter(Ledger(2)), model="conserved",
               seeds=range(100), steps=30, gates=Gates(require_all_actions=True))
assert report.seeds_run == 100
```

`apply` returns `TOOK`, `Refused(why)` (the system's own guard; nothing changed) or
`Unsupported(why)` (the adapter can't give that input). A refusal of an input the model
enables in every state the run could be in fails, when the model has no hidden steps. States
the system reports with `emit_observe` during `apply`, and those an optional `saw()` returns,
are checked too: some behavior must pass through each. A failure raises `DriveFailure` (a
`SpockConformanceError`) with the seed, the inputs and the run as JSON lines;
`SPOCK_DRIVE_SEED=<seed>` replays one seed, and `SPOCK_DRIVE_DUMP=<dir>` writes every run. `spock trace drive`
runs the loop and picks the inputs, so a seed gives the same run as Rust's `spock_trace::drive`
and the other packages'.

### 3. Options

- `model="..."` — target model name in the `.spock` file
- `init={...}` — pre-seed initial state for systems that only emit transition events
- `partial=True` — opt out of strict coverage defaults (`require_all_actions`, `require_all_fields`, `max_stutters=0`)
- `fields=False` — action-only mode (emits `{}` states and disables `require_all_fields`)
- `loggers=["my.service"]` — attach `SpockLogHandler` to existing named loggers and automatically restore levels on exit
- `log_mapper=fn` — translate human-prose `logging.LogRecord`s into `("init", state)`, `("step", action, state)`, `("observe", state)`, or `None`
- `coverage=tracker` — accumulate suite-wide coverage across multiple runs
