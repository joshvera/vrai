# Experimental drive collisions (#208)

Codex · `codex/replay-collisions` · [design](../../docs/research/agent-loop/replay-loss.md)

The local `build` recipe checks tracked spock files against
`dfe1078006c863c5dc94f80c212a4f7f457b7e9e` and builds the CLI with Cargo.lock.
Use `experimental` for field comparisons or `capture` for JSONL with the raw
stdin, stdout, command and exit status of each process. Both depend on
`build`. The scripts require Python 3 and the workspace Rust toolchain.

Read consecutive capture records as left/right pairs in this order.
All calls start at x = 0. Each row fixes the handshake and seed 31.
Numbers in brackets are hook observations, in order.

| Pair | Left | Right | Retained after initial state |
| --- | --- | --- | --- |
| refusal | A refused, B unsupported, C took | A unsupported, B refused, C took | stutter 0, named C at 0 |
| rewind | C took [] | C took [0] | named C at 0 |
| tail | C took [1], end 0 | C took [1,0], end 1 | unnamed 1 |
| control | C took [0], end 1 | C took [0,1], end 0 | unnamed 0, unnamed 1 |

The adapter checks the actual requests against the scripted reply slots.
It decodes trace lines as JSON and masks only the elapsed seconds in the
rejection summary. The control moves a failure from the end of C to its
second hook. Only the message distinguishes these phases.

On the pinned build all eight runs returned conformance failures (exit 14).
All three collisions agreed with the design on every compared field.

## Shortcuts

[Issue #208](https://github.com/vrai-lang/vrai/issues/208) remains open for
versioned capture and replay parity. These fixtures exercise streamed drive
only and make no claim about a replay reader or unchecked observations.
