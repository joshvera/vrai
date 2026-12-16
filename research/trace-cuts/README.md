# Experimental stream cuts for [#159](https://github.com/vrai-lang/vrai/issues/159)

From this directory, run `just experimental-cuts` on Linux with Python 3,
GNU coreutils and rustup's 1.97.0 toolchain. Its `build` dependency checks
tracked spock sources (including Cargo.lock and the cache model) against
origin/main at dfe1078006c863c5dc94f80c212a4f7f457b7e9e. Use a clean
checkout of that revision plus these fixtures if spock has since changed.
The recipe copies the locked debug binary for the sweep and compares its
observations with baseline.txt. A passing comparison reproduces the bug.

Each row records bytes retained, producer and checker return codes in that
order, and delivered JSON outcome kinds with input line numbers. Ranges
are inclusive and combine adjacent identical results. Each offset gets
fresh processes. A successful verdict requires both checker exit 0 and
terminal `matches`. The producer can still have failed.

Of 214 proper prefixes, 89 and 90 bytes match with only init (without
and with LF). At 213 both events survive but the final LF is gone. At
214 the trace is intact. Changing durable a from null to "x" in the empty
flush makes line 2 diverge. Dropping that line gives the same 90 bytes
and a false green for the intended run. Invalid UTF-8 exercises read failure.

The producer signals readiness on stderr after flushing the prefix and
buffering any remaining bytes for the kill cases. It blocks on a separate
pipe until released or killed (SIGKILL appears as -9). Only the mid-action
kill breaks JSON. Even a kill after all bytes leaves a matching verdict.

`full-first` sends the divergent trace with stdout on /dev/full from the
first reply. No answer arrives. `close-final` closes the sole stdout reader
after two took replies and only then releases the writer to cause EOF.
Both checkers exit 0 without delivering a verdict.

## Shortcuts

#159 remains open. These observations cover the existing raw protocol.
[Completion and migration](../../docs/research/trace-consumers.md) remain
separate decisions. No production check or corpus claim is added.
