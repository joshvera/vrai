# Experimental stream delivery probes for [#159](https://github.com/vrai-lang/vrai/issues/159)

Codex, `codex/trace-delivery`, origin/main `28028a9a649358750e02e327077ca31976c4d532`.
These reuse the cache events from [trace-cuts](https://github.com/vrai-lang/vrai/pull/231)
at `492808724068e25390c37699c8699ce3679ca532`. Its full device failed
from the first reply and its closed pipe lost the final verdict. Here each
pair uses a fresh pipe and the same input bytes for both readers.

Run `just experimental-delivery` here with Linux, GNU timeout, Python 3 and
rustup 1.97.0. The recipe checks the tracked spock tree and builds the locked
debug CLI. Each recipe below runs one open control and one failure.

| Reproducer | Read complete replies through | Close the only stdout reader before |
| --- | --- | --- |
| `just experimental-delivery initial` | none | sending the initial state |
| `just experimental-delivery intermediate` | took 1 | sending a valid empty flush |
| `just experimental-delivery divergence` | took 1 | sending that flush with durable a changed from null to "x" |
| `just experimental-delivery final` | took 2 | closing stdin to release EOF |

The parent keeps stdin open until exit on each broken event reply and on
the open divergence. Matching controls release EOF after the last took.
Bytes count raw stdout including LF. Terminal kinds come from delivered
JSON alone. A passing run reproduces the pinned statuses and reply sequences.
Control byte counts can vary with report timing (`spock/crates/spock_report/src/json.rs:1452`).

One run with Rust 1.97.0 (`-` means absent):

```text
phase reader exit stdout_bytes took_lines terminal
initial open 0 701 1 matches
initial closed 0 0 - -
intermediate open 0 905 1,2 matches
intermediate closed 0 48 1 -
divergence open 14 1181 1 diverges
divergence closed 0 48 1 -
final open 0 905 1,2 matches
final closed 0 96 1,2 -
```

With strace 6.13, `just experimental-writes` showed EPIPE on stdout
for took 1, took 2, diverges and matches respectively. In particular,
`just experimental-writes divergence` showed a failed diverges write for
line 2 followed by failed matches writes for one accepted event. Repeated
writes of buffered bytes are attempts only. These pipes exercise failed
kernel writes and do not isolate a flush-only error.

## Why delivery changes status

In `spock/crates/spock/src/trace/session.rs:151-158`, line 153 checks
`writeln!` followed by `flush`, but line 154 breaks on either error.
That skips the return at 156-157, even for a divergence already classified
at 152 and 177. Lines 163-165 then finish the accepted prefix just as on
EOF. A rejected push leaves the session unchanged
(`spock/crates/spock_engine/src/trace.rs:918-928`), so the initial state
alone can match. A successful push already advanced the session before
its acknowledgement failed (session.rs:393-405).

Line 164 discards the entire final write/flush result. Line 165 returns
the computed verdict's status even when the reader got nothing further.
This path also runs directly on ordinary EOF after two delivered replies.

## Shortcuts

None added. These are binary observations only. F0022's #159 stays open.
Completion framing, defaults and migration policy are unchanged.
