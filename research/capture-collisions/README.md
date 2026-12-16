# Experimental capture against the #208 collisions

Codex on `codex/capture-collisions`, based on local `origin/main`
`0df64d484704cc841f32d1a5a67dfc525dc84e83`.
This checks the F0024 [drive collisions](../../docs/research/agent-loop/replay-loss.md)
at the protocol 1 boundary.

Run the local `experimental` recipe with Just, Python 3.10+ and Rust 1.97.
It uses the following sibling worktrees under `.worktrees/` read-only.

| Input | Checkout | Revision |
| --- | --- | --- |
| [#208](https://github.com/vrai-lang/vrai/issues/208) | codex/replay-collisions | ebcdf737e15aa69b57b980f322f7a41714b8bc56 |
| Replay M1 | review/replay-m1 | ae3983faf1c574832455c797bc3b4357b922776c |
| Replay M1 revision (default) | review/replay-m1 | 25262363550c9493ae3e7e62c82b80d14e227983 |

For incremental runs, give `build`, `matrix` and `seal` the same absolute
temporary directory in that order. To recheck a revised M1, override
`m1` with its checkout and `revision` with its full SHA. The expected
results below cover both review candidates.

- `build` checks the revisions and verifies the #208 Spock sources against
  `dfe1078006c863c5dc94f80c212a4f7f457b7e9e`. Each CLI gets its own Cargo target.
- `matrix` runs the original adapter on both CLIs. It compares arguments,
  stdin, exit and decoded stdout, masking only elapsed seconds. It then
  feeds each M1 exchange back with experimental capture in a fresh directory.
  Since drive can stop early, the request prefix determines what it consumed.
  Each rejection must match the reason below in `done.message`, independently
  of the checker exit and any trailing-output diagnostic on stderr.
- `seal` runs M1's cache integration test. It exercises host receipt,
  finalization, relocation and batch rechecking with a supported mapping.
  It clears inherited CLI, lockfile and evidence overrides and requires
  exactly one passing test named `relocated_flush_failure_agrees_with_batch`.
- After `build`, give `controls` the same absolute target directory. An
  optional second argument selects another checkout's
  `research/capture-collisions` directory. All four controls failed on
  17594fd and passed after the review fixes against M1 25262363. They
  check a forwarding CLI with an invocation marker, a missing lockfile
  override, a stale test filter and a proxy that substitutes only the
  rewind/R rejection message with `adapter I/O failure`.

## M1 review observations

Seed 31, disabled-every 0. All eight original ordinary runs on M1
returned conformance failure (14) and matched the baseline after masking
only elapsed seconds. The refusal, rewind and tail pairs
collide. Only the message differs in the control (after C versus during C).

| First apply reply | Cases | Experimental capture result |
| --- | --- | --- |
| refused | refusal/L | 150 runtime, `capture requires sequential took replies` |
| unsupported without state | refusal/R | 150 runtime, `missing field` for `state` |
| took with empty saw | rewind/L | 150 runtime, `unknown field` for `saw` |
| took with nonempty saw | rewind/R, tail/L, tail/R, control/L, control/R | 150 runtime, same unknown field |
| took with saw omitted (extra control) | rewind/L | 14 conformance, pending capture and digest |

All eight original capture runs stopped on the first apply with no
capture digest, pending file or sealed directory. The two orderings
exercise refusal and silent unsupported separately. Neither reaches C.

**Review discrepancy.** The original adapter sends `"saw":[]` for zero
observations. On both revisions, `spock/crates/spock/src/trace/package.rs`
(`Took`, `Capture::answer`) rejects the field even when empty. Omitting
just that field permits capture of the same named C failure on line 2.
The reviewer should confirm whether the experimental profile requires
wire omission or permits an explicit empty list. A second diagnostic
detail is that a silent unsupported reply fails decoding for lack of
state before the took-only check. Both exclusions fail closed.

The revised EOF check leaves the matrix unchanged. For the refusal pair,
25262363 also receives the unused replies already queued by the adapter.
The runtime done still identifies the rejected first call.

The cache control passed once per revision (six filtered out at ae3983f,
15 at 25262363). It sealed a
`drive-took/1` package and reproduced the divergence after relocation.

## Shortcuts

The [#208](https://github.com/vrai-lang/vrai/issues/208) model has one
field, `x`. M1 accepts only cache and Tally mappings at finalization.
The omitted-field probe therefore checks pending evidence only. The
cache control covers actual publication. These checks make no claim
about an offline replay reader or an accepted revision beyond the SHAs above.
