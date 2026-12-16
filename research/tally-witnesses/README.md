# Experimental F0024 Tally batch witnesses

Run `just experimental` here in the dedicated worktree, or
`just experimental /absolute/path/to/vrai-demo` elsewhere. The default recipe
only lists recipes. The experimental recipe runs Python with optimization
enabled and requires the exact demo checker and model below. It feeds traces
on stdin to the system model with a limit of 1,000,000 states.

| Input | SHA-256 |
| --- | --- |
| Recorded `backend-867.jsonl` (2,741 bytes without final LF) | `c77a4798f1b3adb018cce43dc8fb81348735242d5e4aa64271dfd49ac770dd57` |
| Demo `.spock/bin/spock` 0.15.0 (5a7939a) | `5f0f116408eecdcf20362f4dde949174af984ed59746e1bb0cd5ca2061e2326c` |
| Demo `model/sync.spock` | `a80d02275b3014bfd7214e5394eed9ce05e13fb38cd2c05d8b37733c5d42d7d0` |

The [reviewed table](https://github.com/vrai-lang/vrai/blob/ddca2b691c86af6493402bcae915447f7f49a959/docs/research/agent-loop/tally-replay.md)
identifies the retained Swift system trace at seed 867. The batch invocation
follows [M1](https://github.com/vrai-lang/vrai/blob/25262363550c9493ae3e7e62c82b80d14e227983/spock/crates/spock/src/trace/package.rs#L668-L705).
The fixture branch starts at local origin/main `caff28afb029ed9370a2e0c3029b7d782eb1180b`.

Both synthetic controls preserve rows 1 through 16 and the final deliver(0,1).
The client restores store total to 2, counts and display to [2,0]. The clean
control also restores ack to [2,0]. The recorded backend and synthetic client
must each diverge at line 17 with one predecessor, deliver(0,2). Its differences
must contain store, ack and display for the backend and only ack for the client.
The clean trace must match all 17 rows with no unchecked properties.

The runner checks all seven observations on every row and pins all three
traces. A client row missing the final ack and a prefix ending at line 16
both match in raw batch mode. Neither qualifies as complete evidence.
The runner also alters the real backend report to exercise rejection of
missing or duplicate predecessors and a shortened difference list.

## Regression evidence

The external driver in `regression.py` uses the same fixture bytes, checker
and model for both checkouts. It loads each checkout's version-3 report parser
from `spock/plugins/pypi/spock-trace`. Raw acceptance means the parser returned
a report with the expected exit and kind. That parser makes no Tally completeness
claim. Guarded acceptance additionally requires the fixture's observation and
report checks. The three report changes happen after the checker exits.

Run from the corrected checkout's fixture directory. The recorded run used
just 1.50.0, Python 3.14.7 with `PYTHONOPTIMIZE=2`, and the pinned Spock above.
The first path is a separate checkout of the base SHA above. The literal
`$copy` path is a symlink to the demo with the shell variable `copy` unset.

| Recipe | Result |
| --- | --- |
| `just regression raw /private/tmp/tally-round1.b0rB3ara/base '/private/tmp/vrai-demo$copy'` | Exit 1, 3 passed and 5 failed |
| `just regression guarded ../.. '/private/tmp/vrai-demo$copy'` | Exit 0, 8 passed |
| `just experimental '/private/tmp/vrai-demo$copy'` | Exit 0, 8 passed. Before the positional argument fix the shell failed with `copy: unbound variable`. |

Both runs accepted the intact backend (14), client (14) and clean (0).
On base, the missing final ack and 16-row prefix produced matches (0).
The missing predecessor, duplicated predecessor and shortened differences
each retained a divergence (14). All five failed the requirement to reject
incomplete or altered evidence. The guarded run rejected each.

## Shortcuts

Batch evidence alone leaves the [F0024 replay shortcuts](../../docs/research/agent-loop/failure-replay.md#shortcuts)
open. No Swift client capture, trusted host receipt, M1 publication, live
reproduction or repair is established here.
