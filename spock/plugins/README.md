# Test-runner plugins

Upstream's (leostera/spock) per-language `spock-trace` packages, vendored from upstream
v0.18.0 at the same paths, with the fork's changes listed here so a later sync can carry them.

| Package | Upstream | Fork changes |
| --- | --- | --- |
| [`pypi/spock-trace`](pypi/spock-trace) | `plugins/pypi/spock-trace` | `drive` (`spock_trace/drive.py`), report versions, `gate_failed` |
| [`npm/spock-trace`](npm/spock-trace) | `plugins/npm/spock-trace` | `drive` (`src/drive.ts`), `withRecorder`, report versions, `gate_failed` |
| [`rubygems/spock-trace`](rubygems/spock-trace) | `plugins/rubygems/spock-trace` | `Spock::Trace.drive` (`lib/spock/trace/drive.rb`), report versions, `gate_failed` |

- **`drive`** (F0022): the model picks each input, an adapter gives it to the system and
  observes it, and each step is checked as it happens, with no logs in the system. The package
  is a thin client of `spock trace drive SPEC`, which picks the inputs, checks each step and
  keeps the coverage; the protocol has a version (documented in
  `crates/spock/src/trace/drive.rs`), which each package checks first. The tests are `drive`
  tests beside upstream's.
- **Report versions:** the fork's `spock trace --json` writes version 3 (with `mode` and
  `search`); the three packages above accept versions 1 and 3.
- **`gate_failed`:** the fork's name for a failed coverage gate (exit 16), which the runners
  read as v1's `coverage`.

[`compare/quint-connect`](compare/quint-connect) runs the same cache under quint-connect-ts and `drive`, one test per difference.

[`crosscheck.py`](crosscheck.py) drives one system from Rust and from each package and checks
that a seed gives the same run in all four. CI runs the packages' tests and it, in
`spock / rust-tests`.

## Upstream ecosystem packages

Publishable ecosystem packages organized by package registry (`plugins/<registry>/<package>/`). Each registry shares a zero- or minimal-dependency core trace library plus thin, idiomatic test-framework adapters, strict coverage defaults, rich `why:` + `trace:` failure diagnostics, and standalone runnable passing & failing examples (`examples/stock_ledger/`).

| Registry | Package | Path | Description |
| --- | --- | --- | --- |
| `hexpm` | `spock` | [`hexpm/spock`](hexpm/spock/) | Shared BEAM core + Erlang (`?SPOCK`, `:telemetry`, `gen_event`) |
| `hexpm` | `ex_unit_spock` | [`hexpm/ex_unit_spock`](hexpm/ex_unit_spock/) | Elixir ExUnit (`use Spock`, `@spock`, `:telemetry`) |
| `hexpm` | `gleeunit_spock` | [`hexpm/gleeunit_spock`](hexpm/gleeunit_spock/) | Gleam (`use <- spock.expect(...)`, Erlang & JS) |
| `go` | `spocktest` | [`go/spocktest`](go/spocktest/) | Go `testing` + `log/slog` (`spocktest.Expect`, `t.Cleanup`) |
| `pypi` | `spock-trace` | [`pypi/spock-trace`](pypi/spock-trace/) | Shared pure-Python core (`logging`, `structlog`, OTel, `contextvars`) |
| `pypi` | `pytest-spock` | [`pypi/pytest-spock`](pypi/pytest-spock/) | pytest plugin (`@pytest.mark.spock`, `spock` fixture) |
| `npm` | `spock-trace` | [`npm/spock-trace`](npm/spock-trace/) | Shared JS/TS core (`diagnostics_channel`, `EventEmitter`, OTel) |
| `npm` | `jest-spock` | [`npm/jest-spock`](npm/jest-spock/) | Jest matcher & lifecycle adapter (`toConformTo`, `spockTest`) |
| `npm` | `vitest-spock` | [`npm/vitest-spock`](npm/vitest-spock/) | Vitest matchers & Cloudflare Workers / Durable Objects bridge |
| `npm` | `tear-spock` | [`npm/tear-spock`](npm/tear-spock/) | Tear DST, model-based & property-based testing bridge |
| `rubygems` | `spock-trace` | [`rubygems/spock-trace`](rubygems/spock-trace/) | Shared pure-Ruby core (`Logger`, `ActiveSupport::Notifications`) |
| `rubygems` | `minitest-spock` | [`rubygems/minitest-spock`](rubygems/minitest-spock/) | Minitest adapter (`assert_spock`, `expect_spock`) |
| `swiftpm` | `xctest-spock` | [`swiftpm/xctest-spock`](swiftpm/xctest-spock/) | Multi-product SwiftPM package (`SpockTrace`, `SpockLogging`, `XCTestSpock`) |
| `nuget` | `Spock.Trace` | [`nuget/Spock.Trace`](nuget/Spock.Trace/) | Shared .NET 8 core (`ActivityListener`, `ILogger`) |
| `nuget` | `Spock.Xunit` | [`nuget/Spock.Xunit`](nuget/Spock.Xunit/) | xUnit adapter (`SpockAssert.Conforms`, `SpockCoverageFixture`) |
| `maven` | `spock-trace` | [`maven/spock-trace`](maven/spock-trace/) | Shared Kotlin/JVM core (SLF4J, OTel, Coroutines) |
| `maven` | `spock-junit5` | [`maven/spock-junit5`](maven/spock-junit5/) | JUnit 5 Extension (`@SpockSpec`, `SpockExtension`) |

## Compatibility

Use the CLI built from this tree for the fork extensions. Trace validation
runs locally. The additional upstream adapters may expect a version 1 report
or daemon support. Their presence here does not establish compatibility with
Vrai. The test runner and deterministic simulation features are experimental.
