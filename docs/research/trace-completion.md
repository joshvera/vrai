# Explicit completion for streamed trace evidence

Proposed extension to [F0022](../F0022-in-process-driving.md) for
[#159](https://github.com/vrai-lang/vrai/issues/159). Design only.

**Recommendation.** Make `trace check --stream` require one versioned run.
A complete match needs a producer's end record, clean EOF and a passing
final check. Keep finite-prefix checking available as `--stream --prefix`.
A matching prefix says exactly what it said before about the observations.

## Baseline on main

Detached checkout `b5039ce69052875dc85e8db66863be9c1347b1c7` (includes
`f36bfd5`). After #153, `spock/crates/spock/src/trace/session.rs` returns
150 on a line read error. Ordinary EOF still calls `finish`. A failed answer
write or flush can also break into that path, and the final write result
is ignored. Blank lines are skipped. The line reader accepts a final JSON
object without a newline.

Reproduce in Bash on Linux from the detached checkout's `spock/` directory
(Rust 1.97.0). These are the hook cache and empty flush from the drive tests.

```bash
export CARGO_PROFILE_DEV_DEBUG=0
cargo build --locked -p spock-cli --bin spock -j 4
s='{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}'
i='{"state":'$s'}'
a='{"action":"State::flush","args":[],"state":'$s'}'
check_trace() {
  target/debug/spock trace check --stream --model hook crates/spock_trace/tests/drive/cache.spock
  echo "exit $?"
}
printf '%s\n' "$i" "$a" | check_trace
printf '%s\n' "$i" | check_trace
printf '%s\n%s' "$i" '{"action":' | check_trace
printf '%s\n\xff\n' "$i" | check_trace
printf '%s\n' "$i" "${a/null/\"x\"}" | check_trace
check_trace < .
printf '%s\n' "$i" | target/debug/spock trace check --stream --model hook crates/spock_trace/tests/drive/cache.spock > /dev/full
echo "exit $?"
```

Observed in order. JSON arrays below collect stdout `outcome` objects,
omitting the divergence witness (`misses`). The last command lost all output.

| Input | Outcomes | Exit |
|---|---|---|
| Full intended run | `[{"kind":"took","line":1,"states":1},{"kind":"took","line":2,"states":1},{"kind":"matches"}]` | 0 |
| Cut after first LF | `[{"kind":"took","line":1,"states":1},{"kind":"matches"}]` | 0 |
| Cut inside action | `[{"kind":"took","line":1,"states":1},{"kind":"error","message":"a request is a JSON object: expected value at line 1 column 19"}]` | 150 |
| Invalid UTF-8 after init | `[{"kind":"took","line":1,"states":1},{"kind":"error","message":"can't read trace input from stdin: stream did not contain valid UTF-8"}]` | 150 |
| Invent durable a=x | `[{"kind":"took","line":1,"states":1},{"kind":"diverges","line":2}]` | 14 |
| Directory as stdin | `[{"kind":"error","message":"can't read trace input from stdin: Is a directory (os error 21)"}]` | 150 |
| Init to full device | `[]` | 0 |

The first two reports have `matched` 2 and 1 respectively. The partial
action fails JSON parsing. Invalid UTF-8 fails in the line reader and the
directory produces an OS read error. Neither is clean EOF.
`cargo test --locked -p spock-cli --test trace_drive check_stream_`
passed both baseline tests (9 filtered), including the init-only zero exit.

## Proposed wire contract

One writer, one run per stdin or file. UTF-8 JSONL, one object per line,
mandatory LF (also accept CRLF). No blank lines or comments. Exactly these
envelopes, in order, with unique keys and no extra fields. Key order is free.

1. `{"v":1,"seq":1,"event":{"state":{}}}` illustrates the initial envelope.
   Require a state object on the first event. Apply the current initial-line
   rules, including placement of any named init. Observations may be partial.
2. Zero or more `{"seq":N,"event":E}` records. E is a current session trace
   object, e.g. a named action with arguments and observed post-state, an
   unnamed observation or a stutter. Preserve `ops` and existing unknown-value
   semantics. Validate the raw event with `spock_types::trace_line` before
   pushing it once. Preserve duplicate-key checks inside it.
3. Exactly one `{"end":N}`. N equals the last accepted sequence number,
   counting the initial event and every subsequent event once. The marker
   itself never reaches the model. An initial-only run explicitly ended at
   1 is legal, subject to gates. A marker alone is never legal.

Use decimal JSON integer tokens (no sign, fraction or exponent), 1 through
4294967295 to fit session line numbers. Require consecutive increments
without wrap. Only the first record carries the literal version 1. Reject
unknown versions. There is no handshake or retry on a one-way pipe.

The LF ending the marker is the last byte of a valid run. Every proper byte
prefix therefore lacks a complete marker. EOF alone can't distinguish a
planned stop from a crash. A bare marker would suffice for suffix loss,
but a count also catches a dropped whole event before a surviving marker.
Sequence numbers additionally catch swaps and gaps as they arrive, at the
cost of wrapping each event. A declared length up front requires foreknowledge
and still needs a boundary check. A digest could detect more corruption and
a run ID could help correlate files. Neither is needed for suffix loss or
authenticates a writer. Equal-length substitutions, renumbering, forged or
premature but self-consistent ends and omitted real observations can pass.

## Examples for the hook cache

A successful run (each block includes its last LF) gives two `took` answers,
then `matches` at EOF, exit 0.

```jsonl
{"v":1,"seq":1,"event":{"state":{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}}}
{"seq":2,"event":{"action":"State::flush","args":[],"state":{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}}}
{"end":2}
```

Cut at a newline. The first event conforms. EOF gives `incomplete`, exit 150.

```jsonl
{"v":1,"seq":1,"event":{"state":{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}}}
```

An empty flush cannot create a durable value. Return `diverges` on line 2,
exit 14, without waiting for the marker.

```jsonl
{"v":1,"seq":1,"event":{"state":{"durable":{"a":null,"b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}}}
{"seq":2,"event":{"action":"State::flush","args":[],"state":{"durable":{"a":"x","b":null,"c":null},"pending":{"a":null,"b":null,"c":null}}}}
{"end":2}
```

## Proposed receiver and exits

Keep JSONL answers and existing report fields. In complete mode add
`"evidence":{"v":1,"scope":"complete","count":2}` at report top level
on success (count varies). Consumers require this field, the terminal
`outcome.kind` of `matches`, intact output through EOF and checker exit 0.
A `took` is provisional. For example, after one accepted record and EOF
without an end, the terminal answer is
`{"outcome":{"kind":"incomplete","reason":"missing_end","accepted":1}}`.
For `error` include a message and a reason such as `malformed` or `read`.

Start in **empty**. In **open(n)** exactly n consecutive events have been
accepted. **sealed(n)** remembers a validated end while waiting for EOF.
Named states continue reading. Numeric exits terminate the check.

| State | Input or result | Answer | Next or exit |
|---|---|---|---|
| empty | valid first event accepted | took, line 1 | open(1) |
| open(n) | valid next event accepted | took, line n+1 | open(n+1) |
| open(n) | end equal to n | none | sealed(n) |
| empty / open | clean EOF between lines | incomplete, missing_init / missing_end | 150 |
| empty / open | EOF with unterminated bytes, even valid JSON | incomplete, partial_line | 150 |
| empty / open | blank line, invalid terminated JSON, bad schema/version, reset, repeated init envelope, gap, duplicate or reordered seq | error, malformed | 150 |
| empty / open | end before init, wrong count, bad type, overflow or mixed end and event | error, malformed | 150 |
| sealed | any further byte, including blank, duplicate end or another run | error, trailing_data | 150 |
| sealed | clean EOF | call finish once, apply gates | final result below |
| push or finish | diverges / invariant / step_property / mapping_error | existing report immediately | 14 / 12 / 13 / 17 |
| finish | gate_failed / matches | existing report with success scoped as above | 16 / 0 |
| any | input I/O or UTF-8 read failure, including after end | error, read | 150 |
| any | spec, resource or unexpected checker failure | retain diagnostic | 150 |
| any | detected stdout write or flush failure, even on final answer | best effort stderr | 150 |

Check framing before pushing. Read through delimiters without discarding
whether LF was present. Classify unterminated bytes before decoding them.
After sealing, inspect for a byte or EOF without waiting for another LF.
Stop on the first decisive failure. A delivery failure overrides its exit.
Never finish after an I/O failure. A successful flush cannot prove receipt.
A supervisor must reject missing, partial or conflicting answers and signals.

## Compatibility and operation

- **Prefix mode** takes only the old raw stream grammar, including its blank
  skipping and final-line convention. Keep push failures, read failures,
  final closure and gates. Reject empty input (incomplete, 150). On a passing
  finish emit `outcome.kind = prefix_matches` with `evidence.scope = prefix`,
  exit 0 for that explicit request only. Use the same checked writes.
  A partial JSON object still fails parsing. To inspect a framed prefix
  directly, use complete mode and retain the acknowledgments and incomplete
  outcome. Never turn truncation into an automatic prefix retry.
- **Migration** is breaking for raw stream callers. Move those callers to
  `--stream --prefix` and update result parsing, or have the original writer
  frame events and end deliberately. Never synthesize an end from legacy EOF.
  Raw events lack the required envelope. Old session readers reject the
  envelope keys (`spock_types/src/trace.rs`, `json_line`). Pin the checker
  and verify scope even if an older binary returns zero. Keep batch
  `trace check SPEC FILE`, `-` and bare trace syntax as finite checks.
  Replay saved v1 bytes with `trace check --stream SPEC < run.jsonl`.
  Keep `--strict` for refusal checking, incompatible with streaming.
- **Pipes** require draining answers concurrently. Flush each event for live
  feedback. Emit end only after all intended observations and successful
  earlier writes, flush it and close the writer before waiting for success.
  Buffered loss before end gives incomplete evidence or a read failure.
  A writer left open can block indefinitely. Silence and timeout never pass.
  For stored logs publish after successful close and check a stable snapshot.
  Use separate invocations for multiple runs. A future multiplexed transport
  would need an independently delimited frame per run in place of EOF.
- **Process status** is external. A producer killed after flushing end can
  leave exactly the bytes of a good file. The checker may match. A live
  supervisor must also wait for producer exit 0 and reject pipeline failures
  (inspect both statuses). Offline bytes alone carry no exit status.
- **Other interfaces** stay separate. Hidden session v1 `finish` judges the
  pushed prefix and permits further requests including reset. Neither request
  is a stream record. Rust in-process drive owns its loop. Python, TypeScript
  and Ruby SDKs use drive v1, whose checker sends a campaign `done` report
  (possibly failure) to the adapter. Preserve start/apply replies, required
  post-states, nonempty campaigns, batch failure replay and `--plans`.
  No SDK wire migration. For drive acceptance, test missing/failed `done` and
  require successful process status in the supervising harness. A check-stream
  marker provides no assurance about drive report delivery.

## C7 and review

[C7](../review/headline-claims.md#c7-the-trace-validator-never-rejects-a-conforming-drivers-log)
remains unchanged. Given related initial states, handler and action simulations,
agreeing views, a driver execution (`HSteps`) that explains the supplied lines,
and continued failed attempts that simulate no model change, `verdict_skips`
gives a related end state **if** Lean returns `some ends`. Without that
execution the supplied lines are arbitrary, and replay can return `some []`.
With a shared injective event encoding, `verdict_exact` characterizes those
states for the supplied lines. Fuel
exhaustion can give `none`. Neither theorem establishes which lines arrived
or connects the Lean handlers to the Rust binary. Rust must validate the
frame and pass every event once in order. Incomplete evidence makes no
model accusation. No proof, sign-off or production monitoring claim follows.

## Smallest follow-up after approval

Claim only these paths in one checker PR (relative to repository root).

- `spock/crates/spock/src/trace.rs` for flags, conflicts and migration help.
- `spock/crates/spock/src/trace/session.rs` for a separate stream reader,
  envelope validation, scoped answers, checked output and exit mapping.
- `spock/crates/spock/tests/trace_drive.rs` for migrating raw stream helpers,
  preserving the read-error regression and adding the matrix below.
- `docs/F0022-in-process-driving.md` for accepted syntax and migration,
  coordinating the link and shortcut disposition with Claude.

| Acceptance tests | Required observation |
|---|---|
| Replay the three examples from files and real pipes | same ordered answers and exits as above, including immediate divergence with stdin open |
| Cut the successful file at every byte, including after each LF and before final LF | no proper prefix succeeds, only full file passes |
| Hold pipe open after end, then close or append a byte | no early success, then match or trailing_data |
| Kill synchronized producer after first flush, mid-action, before buffered end flush, after end flush | reject first three, supervisor rejects all four |
| Inject read error after took and after end, break output on took and final flush | 150, no successful process result |
| Exercise every malformed row, including duplicate keys, negative, fractional, string, null, zero and oversized counts | malformed or trailing_data as specified |
| Initial only with end, failing coverage, hidden closure failure | finish once, preserve gate and model exits |
| Raw stream, explicit prefix, batch, old checker, unknown version, framed input in prefix mode | only explicit prefix yields prefix_matches, batch unchanged, no downgrade |
| Session finish then push/reset, drive and SDK smoke tests | unchanged protocols, check done and process status separately |

Today the raw newline cut passes, output failure can pass, and the checker
has no framed success or prefix label. It rejects the examples' envelope
keys before reaching their intended outcomes. Existing read-error and
divergence behavior on raw events must survive migration.

**Josh to decide** whether to take the breaking default now, allow exit 0
for explicit prefix matches and accept initial-only completed runs. An
opt-in complete flag would spare callers migration but leave existing
automation exposed. Also confirm whether #159 requires separate drive
delivery changes before closure given its check/drive wording.

## Shortcuts

[#159](https://github.com/vrai-lang/vrai/issues/159) remains open through
implementation and acceptance tests. Keep the current F0022 entry. Claude
coordinates the eventual link. No additional shortcuts.
