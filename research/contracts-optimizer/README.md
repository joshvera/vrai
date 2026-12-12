# F0026 experimental optimizer fixtures

The [runtime map](../../docs/research/contracts-runtime.md) in PR #257
(`d7d46a2`) is exercised at the delivery base
`a80f373bcb24e8981b6776a2644d60c52d64260e`. The probes characterize
this revision before runtime instrumentation. Future work should revisit
the expectations when selected models acquire runtime checks.

Run `just experimental` here with Python 3.11+, Cargo +1.97 and a populated
offline Cargo cache. The optional argument is an existing private directory
directly under /private/tmp for reusing its target directory. The default
removes the temporary directory on exit. `just fmt` checks the Rust probe.

The runner disables Git replacements and checks out that commit twice.
It adds a test module in each disposable checkout for access to private
engine types. It builds only the engine library test target, pins the
resulting executable by SHA-256 before each case, and requires one test
result per name under optimized Python. Paths in debug builds can change
the digest. No production source in this worktree changes.

## What survives

Each model uses the experimental M0 loader. The static walk starts at init
for the constructor and next elsewhere. It follows binds and pure calls by
resolved ID, including disabled arms, and checks the subject's literal
argument. Spans below are half-open byte offsets in the fixture. The VM
runs init and one full next enumeration. P means room and Q means the
selected return promise.

| Model | Selected site in original IR | Observation | Future runtime obligation |
| --- | --- | --- | --- |
| constructor | Handler::new → make(255), 347..358 | Handler SROA leaves zero sites reachable from init. Both executions read back 255 and room returns false. | At init blame the caller once, before make or stored runs. |
| unused | State::next → bump(255), 324..335 | COI projects scratch and leaves zero sites. The reached transition changes admitted from true to false. | Blame the caller once, no body or same, with either, both or neither of COI and POR requested. |
| direct | State::direct → bump(0), 429..438 | One let site, two yields. Entry counts change from [1, 1] to [1, 0] with caching. | P, body, Q in order for each iteration, six events. |
| guarded | ready → bump(0), 224..233 | One site behind a helper in a require. Same two yields and counts as direct. | Same six events through the helper. |
| disabled | State::disabled → bump(255), 729..740 | One static site, no body entry, unchanged state. | No P, body, Q or blame. |

The effect checker rejects a free function returning the concrete handler
(`spock_types/src/effects/mod.rs`). The constructor therefore returns
Payload, a single-use nested struct flattened with Handler. Its result
alone qualifies make for inlining. The probe invokes the handler pass
directly, with no COI or POR, and compares reconstructed fields. For
selected models the map recommends bypassing flattening even with
`SPOCK_SROA=handlers`, and disabling COI and POR in check and cover.

The admission observations come from explicit room calls in the models.
The current engine still executes the unchecked transition. No contract
event or blame is inferred from an engine diagnostic. The two loop models
use a branch in bump equivalent to checked increment. In the compiled VM
code, the probe replaces every Hit for either arm of that decision with
an integer increment using two fresh registers. This keeps instruction
positions fixed. It records the counter delta at each yield, requires
complete enumeration, and checks the remaining delta on return. The
counts measure executions of the branch markers, including repeats
between yields, even if the compiler inlines the call. The uncached
control redirects the sole resolved
Cached jump in memory to its fall-through instruction. Both versions
yield (0, true) and (1, true). A surviving IR site need not become a
bytecode call instruction.

## Negative controls

The red checkout feeds original sites to the two post-pass checks,
forces cache misses for both loops, admits 255, and enables the disabled
arm with a safe fallback for 255 so its successor stays unchanged. Two additional
controls in `red.rs` extend the choice domain by one iteration. The
direct case rejects the first iteration after evaluating bump and shifts
the yielded indices back by one. The guard case rejects the third
iteration after ready. Both controls exercise the uncached path first.
They must yield the original two states before failing the count check.
The expected deltas are [2, 1] with zero trailing entries and [1, 1]
with one trailing entry, respectively.

The runner requires eight named failures (exit 101 each) in the seeded
checkout and six passes (exit 0 each) in the clean checkout. It checks
the exact test name, summary counts and failure reason. The log includes
the base of each checkout, tool versions and the SHA-256 of each test
executable. Capture the log with the run because build paths affect
these digests. These are sensitivity checks on existing behavior. They
do not demonstrate a runtime fix, native backend parity, Lean results,
SMT results or corpus coverage.
