# gleeunit_spock (Gleam)

Dual-target (Erlang & JavaScript) Gleam Hex package bridging `gleeunit` and [`spock trace`](https://github.com/leostera/spock), backed by the shared pure-Erlang [`:spock`](../spock/) BEAM core on Erlang and a zero-dep Node FFI on JavaScript.

- **One-line tests**: `use <- spock.expect("spec/stock_ledger.spock", model: "conserved")`.
- **BEAM `:telemetry` built in**: on Erlang, `spock.emit_init` / `spock.emit_step` forward to `:telemetry` via the shared `spock` core (and capture `:telemetry` events from Erlang/Elixir deps too).
- **Strict coverage by default**: `require_all_actions: True`, `require_all_fields: True`, and `max_stutters: Some(0)` are on by default (opt out with `spock.defaults() |> spock.partial()`).

## Install

```sh
gleam add --dev gleeunit_spock
```

Requires the `spock` CLI on `PATH`, via `SPOCK_BIN`, or `spock.with_spock_bin`.

## Usage

### 1. Emit observations from your module

```gleam
import gleeunit_spock as spock

pub type Ledger {
  Ledger(free: Int, held: Int)
}

fn snapshot(l: Ledger) {
  [#("free", spock.int(l.free)), #("held", spock.int(l.held))]
}

pub fn new(free: Int) -> Ledger {
  let l = Ledger(free: free, held: 0)
  spock.emit_init(snapshot(l))
  l
}

pub fn reserve(l: Ledger) -> Ledger {
  let next = Ledger(free: l.free - 1, held: l.held + 1)
  spock.emit_step("reserve", snapshot(next))
  next
}

pub fn cancel(l: Ledger) -> Ledger {
  let next = Ledger(free: l.free + 1, held: l.held - 1)
  spock.emit_step("cancel", snapshot(next))
  next
}
```

### 2. One-line `gleeunit` test

```gleam
import gleeunit_spock as spock
import ledger

pub fn conforms_test() {
  use <- spock.expect("spec/stock_ledger.spock", model: "conserved")

  let _ =
    ledger.new(2)
    |> ledger.reserve()
    |> ledger.cancel()
  Nil
}
```

## Example

See [`examples/stock_ledger`](examples/stock_ledger/) for a standalone runnable Gleam project tested on both Erlang and JavaScript:

```sh
cd examples/stock_ledger
gleam test --target erlang
gleam test --target javascript
```
