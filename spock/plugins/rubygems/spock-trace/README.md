# spock-trace (RubyGems)

Zero-dependency pure-Ruby core bridging stdlib `::Logger`, `ActiveSupport::Notifications`, and explicit state hooks to [`spock trace`](https://github.com/leostera/spock).

- **Zero runtime dependencies** (stdlib only; compatible with Ruby 2.6+ and Ruby 3.x).
- **Zero-annotation production code**: inject `rec.logger` (a real `::Logger` subclass), subscribe to `ActiveSupport::Notifications` with `notifications:`, or feed thread-safe `rec.init` / `rec.step` / `rec.observe` from custom hooks (e.g. `Semian.subscribe`, `Sidekiq::JobRetry`).
- **Strict coverage by default**: `Spock::Trace.expect` and `Spock::Trace.assert_conforms` enforce `require_all_actions: true`, `require_all_fields: true`, and `max_stutters: 0` automatically (opt out with `partial: true` or `fields: false`).
- **Rich multi-line diagnostics**: formats `why:` field diffs, `trace:` step timelines, and coverage `hint:` messages.

## Install

```sh
gem install spock-trace
```

Requires the `spock` CLI on `PATH`, via `SPOCK_BIN`, or `spock_bin:`.

## Usage

### 1. With stdlib `::Logger` (zero Spock dependency in production code)

```ruby
require "spock/trace"

Spock::Trace.expect("spec/stock_ledger.spock", model: "conserved") do |rec|
  ledger = StockLedger.new(2, logger: rec.logger)
  ledger.reserve
  ledger.cancel
end
```

### 2. With prose logs (`logger_mapper:`) — e.g. Sidekiq / Semian

```ruby
mapper = lambda do |msg|
  case msg
  when "start" then [:step, "start", { status: "Running" }]
  when "done"  then [:step, "done",  { status: "Idle" }]
  end
end

Spock::Trace.expect(
  "spec/job.spock",
  model: "job_retry",
  init: { status: "Idle" },
  logger_mapper: mapper
) do |rec|
  config.logger = rec.logger
  run_job!
end
```

### 3. With `ActiveSupport::Notifications` (Rails / Solid Queue)

```ruby
Spock::Trace.expect(
  "spec/queue.spock",
  model: "queue",
  init: { ready: 2, claimed: 0, finished: 0 },
  notifications: /\.solid_queue\z/
) do
  SolidQueue::ClaimedExecution.claim(job_ids)
end
```

Non-JSON Ruby objects in notification payloads (`ActiveRecord` records, `Time`, `Exception`, `Proc`, `Thread`, `Float::NAN`) are automatically sanitized or safely dropped.

### 4. Drive the system from the spec, with no logs in it (`drive`)

The recorder checks a run the system logged. `drive` makes the run instead: the model picks
each input from those it enables, an adapter gives it to the system, and the adapter reads the
state back through getters. Each step is checked as it happens.

```ruby
Drive = Spock::Trace::Drive

class LedgerAdapter
  def initialize(ledger) = @ledger = ledger

  def apply(action, _args)   # one input, through the system's own API
    return(@ledger.reserve ? Drive::TOOK : Drive::Refused.new("sold out")) if action == "State::reserve"

    @ledger.cancel
    Drive::TOOK
  end

  def observe = { "free" => @ledger.free, "held" => @ledger.held }   # the state, in the model's shape
end

report = Spock::Trace.drive("ledger.spock", model: "conserved", seeds: 0...100, steps: 30,
                            coverage: { require_all_actions: true }) { LedgerAdapter.new(Ledger.new(2)) }
```

`apply` returns `Drive::TOOK`, `Drive::Refused.new(why)` (the system's own guard; nothing changed) or
`Drive::Unsupported.new(why)` (the adapter can't give that input). A refusal of an input the model
enables in every state the run could be in fails, when the model has no hidden steps. States
the system reports with `Spock::Trace.emit_observe` during `apply`, and those an optional `saw` returns,
are checked too: some behavior must pass through each. A failure raises `Drive::Failure` (a
`ConformanceError`) with the seed, the inputs and the run as JSON lines;
`SPOCK_DRIVE_SEED=<seed>` replays one seed, and `SPOCK_DRIVE_DUMP=<dir>` writes every run. `spock trace drive`
runs the loop and picks the inputs, so a seed gives the same run as Rust's `spock_trace::drive`
and the other packages'.

### Options

| Option | Default | Meaning |
| --- | --- | --- |
| `model:` | `nil` | Named model in the `.spock` file (`--model`) |
| `partial:` | `false` | Relax strict coverage defaults for partial scenarios |
| `fields:` | `true` | Pass `false` for action-only mode (emits `{}` states, disables `require_all_fields`) |
| `init:` | `nil` | Pre-seed initial state for systems without an `init` event |
| `logger_mapper:` | `nil` | Translate prose `Logger` messages into Spock events |
| `notifications:` | `nil` | Subscribe to `ActiveSupport::Notifications` pattern(s) (or `true` for `/\Aspock\./`) |
| `mapper:` | `nil` | Translate notification/log events into `[:init, state]`, `[:step, action, state]`, or `nil` |
| `coverage:` | `nil` | Suite-wide `Spock::Trace::CoverageTracker` |
| `spock_bin:` | `$SPOCK_BIN` / `PATH` | Explicit path to the `spock` executable |
| `timeout:` | `30` | Subprocess timeout in seconds |
