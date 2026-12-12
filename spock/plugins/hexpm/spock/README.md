# spock (Erlang / BEAM core)

Shared pure-Erlang/OTP 27+ Hex package for [`spock trace`](https://github.com/leostera/spock) conformance across the BEAM (used directly by Erlang, and as the shared backend for Elixir's `ex_unit_spock` and Gleam's `gleeunit_spock`).

- **Zero required dependencies** (uses OTP 27+ stdlib `json`).
- **Automatic `:telemetry` integration** when `telemetry` is running, with `$callers` / `parent` ownership so parallel tests and spawned child processes never cross-contaminate.
- **Strict coverage by default**: `?SPOCK` / `spock:expect/3` / `spock:assert_conforms/2` enforce `require_all_actions => true`, `require_all_fields => true`, and `max_stutters => 0` out of the box (opt out with `#{partial => true}`).

## Install

In `rebar.config`:

```erlang
{profiles, [
    {test, [
        {deps, [{spock, "0.15.0"}]}
    ]}
]}.
```

Requires the `spock` CLI on `PATH`, via `SPOCK_BIN`, or `spock_bin => "/path/to/spock"`.

## Usage

### 1. Emit observations from your code (via `:telemetry` or `spock:emit_*`)

Production code needs zero Spock dependency when emitting standard `:telemetry` events:

```erlang
telemetry:execute([spock, init], #{}, #{free => 2, held => 0}),
telemetry:execute([spock, step], #{}, #{action => <<"reserve">>, state => #{free => 1, held => 1}}).
```

Or use `spock:emit_init/1` and `spock:emit_step/2,3`, which automatically forward to `:telemetry` when running (and no-op in production when no test collector is active).

### 2. Verify with `?SPOCK` in EUnit (or `spock:expect/3` in Common Test)

```erlang
-module(ledger_tests).
-include_lib("eunit/include/eunit.hrl").
-include_lib("spock/include/spock.hrl").

conforms_test() ->
    ?SPOCK("spec/stock_ledger.spock", <<"conserved">>, fun() ->
        L0 = ledger:new(2),
        L1 = ledger:reserve(L0),
        ledger:cancel(L1)
    end).
```

### 3. Options

Pass a map as the 3rd argument to `?SPOCK(Spec, Model, Opts, Fun)` or `spock:expect/4`:

| Option | Default | Meaning |
| --- | --- | --- |
| `partial` | `false` | Set `true` to relax strict coverage defaults for partial scenarios |
| `require_all_actions` | `true` | Fail unless every leaf action in the model ran |
| `require_all_fields` | `true` | Fail unless every `State` field was observed |
| `max_stutters` | `0` | Maximum allowed pure-stutter observations |
| `telemetry` | `[spock]` | Custom event list (e.g. `[[ledger, init], [ledger, reserve]]`) or prefix atom |
| `map` | built-in | `fun(Event, Measurements, Metadata) -> {init, State} \| {step, Action, State} \| ignore` |
| `spock_bin` | `$SPOCK_BIN` / `PATH` | Explicit path to the `spock` executable |
| `timeout` | `30000` | Subprocess timeout in ms |

## Options

Pass an options map to `?SPOCK/4`, `spock:expect/4`, or `spock:assert_conforms/3`:

- `init => StateMap` — pre-seed initial state when the system only emits transition events
- `telemetry => [[app, event], ...]` — subscribe to domain `:telemetry` events (auto-sanitizes PIDs/refs/structs; treats `start` on line 1 as `init`)
- `gen_event => MgrRef` — attach a scoped `spock_gen_event` handler for classic Erlang `gen_event` buses (e.g. RabbitMQ's `rabbit_event`)
- `fields => false` — action-only mode (disables `require_all_fields` and emits empty `{}` states)
- `partial => true` — relax strict coverage defaults (`require_all_actions`, `require_all_fields`, `max_stutters => 0`)

## Example

See [`examples/stock_ledger`](examples/stock_ledger/) for a complete runnable Erlang project checked against `stock_ledger.spock`:

```sh
cd examples/stock_ledger
rebar3 eunit
```
