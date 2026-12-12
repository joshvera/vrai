# Test-runner plugins

Upstream's (leostera/spock) per-language `spock-trace` packages, vendored from upstream
fbd3b4b at the same paths, with the fork's changes listed here so a later sync can carry them.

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
  `search`); upstream's runners read only version 1. They read both.
- **`gate_failed`:** the fork's name for a failed coverage gate (exit 16), which the runners
  read as v1's `coverage`.

[`compare/quint-connect`](compare/quint-connect) runs the same cache under quint-connect-ts and `drive`, one test per difference.

[`crosscheck.py`](crosscheck.py) drives one system from Rust and from each package and checks
that a seed gives the same run in all four. CI runs the packages' tests and it, in
`spock / rust-tests`.

Upstream's other packages (go, hexpm, maven, nuget, swiftpm, and the npm runner adapters) are vendored unchanged; upstream's `plugins.yml` workflow is not, so vrai's CI runs only the three packages above.
