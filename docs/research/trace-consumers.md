# Who would break under streamed trace completion?

Codex · `codex/trace-consumers` · [#159](https://github.com/vrai-lang/vrai/issues/159) · design only.
Refreshed `origin/main` and inspected `802c4aa8a66986896d17add3590d3bb488da6c83`.
The brief's `800b50051b29af7f4453a4484a557cb3516f59c2` is three commits earlier.
The intervening diff changes no trace callers.

**Recommendation for Josh.** Start with experimental opt-in completion. After
validation, prefer complete by default for streaming with explicit prefix mode.
The known migration is one CLI test helper and three tests, including a plan
replay outside the two tests named `check_stream_*`. No tracked SDK, integration,
workflow or runnable example directly selects the flag. A default flip still
breaks **every external raw stream writer**, and keeping the old default leaves
unmodified automation able to pass a truncated run.

## Observed at this SHA

Static review of tracked flag references, argument builders and their callers.
The five files containing the literal `--stream` are the two CLI sources below,
the test file below, `docs/F0022-in-process-driving.md:223-226` and
`docs/research/trace-completion.md:6-9,23-40`. The last includes manual
reproducers. No external usage count, dynamically assembled downstream flags
or recalled caller behavior is assumed. No binary or CI runs for this note.

Paths below are relative to `spock/` unless rooted at `docs/`, `.github/` or
`AGENTS.md`. Bare trace and explicit check share dispatch. A positional file
or stdin dash selects batch. Streaming conflicts with those, multi-log,
refusal checking (`--strict`), depth-first and hidden session mode
(`crates/spock/src/trace.rs:74-105,129-139,183-185`).
`crates/spock/src/trace/session.rs:130-177` skips blanks, pushes raw events,
stops on failure and calls finish at EOF. A read error fails. A failed answer
write can fall through to finish and the final write result is ignored.
The **prior** experiment at a different SHA reports exit 0 for both a full
run and its first line alone, also for lost output
(`docs/research/trace-completion.md:13-18,43-58`). A valid prefix can match.

### Direct callers

All lines here refer to `crates/spock/tests/trace_drive.rs`. Lines 216-238
append newlines or take arbitrary bytes, close stdin after writing and collect
JSON answers and status. No caller sends an end. The right column is proposed.

| Observed input and assertion | Intent and migration under a complete default |
|---|---|
| 186-214 checks seeds 3, 4, 5, applies each plan to a fresh cache, checks each observed run for exit 0 | **Complete per seed.** The replay loop can wrap init and steps and end at 1 + applied inputs after the last observation. Assert terminal scope and count too. The plan generator only knows inputs. |
| 240-252 sends init then invalid UTF-8 and expects took, read error, 150 | **Interrupted evidence.** Frame init, preserve the corrupt bytes and omit end. Keep both answer assertions so rejecting the old first line cannot falsely pass the test. |
| 254-271 sends init, impossible flush and an unread step, expects divergence on line 2 and exit 14 | **Early failure.** Frame the events. No end needed to reject. Keep the two-answer assertion and also check rejection with the writer still open. |
| 273-274 checks init alone for exit 0 | **Ambiguous.** The assertion establishes no intent. Split into deliberate init-only completion (end at 1), framed cut (incomplete, 150) and intentional raw prefix (prefix verdict). |

The manual examples at `docs/research/trace-completion.md:23-54,97-121`
likewise need separate treatment. The controlled full producer can frame both
events and end at 2. Preserve the cuts and faults as negatives, including
output loss. Retain raw input only for compatibility tests.

### Callers that stay on their current protocols

| Observed consumer | Boundary and compatibility |
|---|---|
| Python, TypeScript and Ruby batch SDKs under `plugins/` in `pypi/spock-trace/src/spock_trace/runner.py:282`, `npm/spock-trace/src/runner.ts:73`, `rubygems/spock-trace/lib/spock/trace/runner.rb:107`. Also `npm/vitest-spock/src/node/runner.ts:164-184` and `npm/e2e/consumer/assert-cli-trace.mts:12` | Finite stdin snapshots. Keep single-report parsing. Only the recording application knows whether it captured the intended run. A generic runner cannot certify a supplied string by counting its lines. |
| Rust `crates/spock_trace/src/check.rs:706-725` and `drive.rs:487` in that directory | In-process finite check and driver-owned finish. No wire marker. |
| Runnable examples under `examples/` in `snapshot-order/test_snapshot.py:28`, `reset-cause/reset-cause.test.mjs:28`, `write-options/write-options.test.mjs:24`, `test-runners/stock-ledger.mts:39` | Bounded scenarios using batch stdin. Their harnesses could mark a successful recording if moved to streaming. The sensor file at `examples/README.md:147-161` intentionally omits hidden actions. Partial visibility alone says nothing about tail loss. |
| Worker account at `crates/spock_wasm/workerd/src/index.js:71-87` | **Intentional prefix.** Checks history plus the candidate step via WASM. No final run boundary. Keep prefix semantics. |
| `crates/spock/tests/trace_session.rs:97-126,182-191`, `redteam/trace/trace_oracle.py:742,765,821-830`, `redteam/trace/rich_oracle.py:378-380,416-420`, `redteam/engine/owes_diff.py:8-9,304` | **Prefix probes** and finite comparisons. Session peek, owes, finish and reset operate on reusable state. Never turn finish into an irrevocable stream end. |

All ten integration adapters under `integrations/` use batch stdin. Their
tests can know the scenario boundary. None needs a marker or a new verdict
parser. For example, C# checks coverage of the supplied finite trace
(`csharp/SpockTrace.cs:181`), which cannot detect an upstream cut.

| Adapter | Batch argument construction |
|---|---|
| C#, Elixir, Erlang | `csharp/SpockTrace.cs:65-70`, `elixir/test/support/trace_cli.ex:45`, `erlang/spock_trace.erl:18` |
| Gleam, Go, Jest | `gleam/test/spock_ffi.mjs:16`, `go/check.go:101`, `jest/src/trace.js:241` |
| Kotlin, pytest | `kotlin/src/test/kotlin/SpockTrace.kt:54`, `pytest/spock_trace.py:232`, `pytest/test_stock_ledger.py:105` |
| Ruby, Swift | `ruby/lib/observed_trace.rb:45`, `swift/Sources/StockLedger/SpockTrace.swift:34` |

### Drive and CI

Drive v1 reverses the direction. The checker sends campaign `done`, including
failures, and ignores write/flush errors. Plans are separate output
(`crates/spock/src/trace/drive.rs:1-21,137-142,205-209,277-278`).
The CLI harness checks report and status together at
`crates/spock/tests/trace_drive.rs:72-106`. The seed override test at 278-300
checks starts and status only. No adapter should append an input end.

All three SDKs reject EOF before done and distinguish a failure report.
Python and Ruby wait but discard status. TypeScript returns on done without
waiting for exit. A successful report followed by a failing exit can escape
these checks. If #159 covers drive delivery, require successful done **and**
clean child status, test missing done and late failure, and propagate write
errors separately from stream framing. Evidence under `plugins/` follows.

- `pypi/spock-trace/src/spock_trace/drive.py:155-172,209-212,262-278`
- `npm/spock-trace/src/drive.ts:172,226-254`
- `rubygems/spock-trace/lib/spock/trace/drive.rb:82-109,140-145`

Root `.github/workflows/spock.yml:33,45-62` runs the affected CLI suite
indirectly, plus SDK tests, Quint comparison and four-language drive parity.
Migrate the CLI tests with the default. Keep dumps raw. The parity script
checks test process statuses and compares decoded seed files against Rust
(`plugins/crosscheck.py:69-87`), so it cannot recover discarded child status.
Root `.github/workflows/spock-oracles.yml:99` reaches the session oracle via
`redteam/oracles.sh:40`. Neither workflow needs stream flags.

## Proposed rollout

Follow the experimental design in `docs/research/trace-completion.md:62-95,125-153,164-192`.
Appending a marker alone fails because v1 wraps **every** event. Pin both
ends. Have the original producer number events and emit the counted,
LF-terminated end after successful capture, then flush and close. Drain answers
concurrently. Require clean EOF, terminal matches with complete scope and
expected count, and successful checker and live producer exits. Never seal
legacy EOF or retry incomplete input as a prefix. Raw prefix users must opt
in after a flip and parse `prefix_matches` with prefix scope. Exit-only
automation cannot distinguish scopes if both return zero.

Keep new checks behind an experimental flag, labeled experimental in help
and docs. Before public exposure link a failure on a breaking model and a
clean full-corpus CI run (`AGENTS.md:23-30`). A byte-cut test alone cannot
satisfy the model requirement. Include the migration cases above and the
pipe matrix at `docs/research/trace-completion.md:230-240` in a future
`trace-completion` justfile recipe (proposed name only).

## Open decisions for Josh

- After both gates, switch streaming to complete by default or retain opt-in
  for external compatibility? How long should raw callers have to migrate?
- Allow explicit prefix success to exit 0? Allow explicitly ended init-only
  runs when coverage gates pass?
- Must drive report delivery and SDK status checks land before #159 closes?

## Shortcuts

[#159](https://github.com/vrai-lang/vrai/issues/159) remains open. This
inventory adds no check and defers no implementation beyond that issue.
