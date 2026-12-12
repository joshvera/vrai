# F0026 experimental optimizer fixtures

The [runtime map](../../docs/research/contracts-runtime.md) in PR #257
(`d7d46a2`) is unchanged at the tested revision
`026b3b7d83910f67043a9cea2dc61aa9182c3b4e`. The delivery base is
`a80f373bcb24e8981b6776a2644d60c52d64260e`, the updated local origin/main.
Both commits have the same Spock tree and runtime map. The probes characterize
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
| direct | State::direct → bump(0), 429..438 | One let site, two yields. Entry flags change from [true, true] to [true, false] with caching. | P, body, Q in order for each iteration, six events. |
| guarded | ready → bump(0), 224..233 | One site behind a helper in a require. Same two yields and entry flags as direct. | Same six events through the helper. |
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
use a branch in bump equivalent to checked increment. The probe reads
and clears its coverage bits at every yield. Each iteration contains a
single possible call and yields exactly once, so a hit identifies entry
in that iteration. The uncached control redirects the sole resolved
Cached jump in memory to its fall-through instruction. Both versions
yield (0, true) and (1, true). A surviving IR site need not become a
bytecode call instruction.

## Negative controls

The red checkout feeds original sites to the two post-pass checks,
forces cache misses for both loops, admits 255, and enables the disabled
arm with a safe fallback for 255 so its successor stays unchanged. Each
case must fail at its named assertion. The green checkout uses the
unmodified fixtures and probe. These are sensitivity checks on existing
behavior. They do not demonstrate a runtime fix, native backend parity,
Lean results, SMT results or corpus coverage.

## Local evidence

On 2026-12-12, `just fmt` passed and
`just experimental /private/tmp/contracts-opt.DiLLMkqc` produced six
expected assertion failures followed by six passes. Each exact invocation
filtered out 104 other tests and ignored zero. The red fallback uses
checked subtraction so the hoister still treats the function as potentially
fallible. A first attempt with an identity fallback lost the loop cache
and was rejected before the multiplicity assertion.

| Test executable | SHA-256 |
| --- | --- |
| Red | `414b7565cac145bf317fab737bebd8e2ec19b9d279758870875c915b51973472` |
| Green | `af89185d60fba36c168f597f68d85b174f46f560c3b427ef6eb022fc0c614f1f` |
