# Effects evaluation (paper A, RQ1 and RQ2)

Benchmarks and scripts for the evaluation of F0014's user-defined effects in the Vrai paper.
CI runs both in `.github/workflows/effects-eval.yml` (on a push that changes this directory,
or by hand); nothing here is gated on time.

## Models

| file | effect | effect-free twin |
|---|---|---|
| `token_ring.spock` | `Net` bound to `Bag`, `Fifo`, `Lossy` | `token_ring_inline.spock` |
| `two_phase.spock` | `Msgs` (broadcast, never consumed) | `two_phase_inline.spock` (`specs/two_phase.spock` + `eight_rms`) |
| `chang_roberts.spock` | `Chan` (a mailbox per node) | `chang_roberts_inline.spock` (`specs/chang_roberts.spock` + `seven`) |
| `echo.spock` | `Net` (an inbox per node) | `specs/echo.spock` |
| `huang.spock` | `Net` (a queue per process) | `specs/huang.spock` |
| `lamport_mutex.spock` | `Net` (FIFO channels) | `specs/lamport_mutex.spock` |
| `voucher_transaction.spock` | `Msgs` (`recv` of a set of messages) | `specs/voucher_transaction.spock` |

`token_ring.spock` is `examples/effects/token_ring.spock` with `H` initial holders: the
example's three models (`H = 1`, `N = 3`) and `*_big` models where every node starts with a
token. `voucher_life_cycle.spock` is a copy of the spec `voucher_transaction.spock` uses.

The six corpus rewrites follow one rule: the network becomes an interface whose handler holds
the corpus model's own network field, unchanged, and each action does the same sends and
receives as operations. Two rewrites needed more than renaming: `voucher_transaction`'s
`vtp_rcv_prepared` waits for two messages, and a second blocking `recv` after the first would
break the commit rule, so `recv` takes a set; `echo`'s `n1` built a state in a value's place
(`let s = Self { .. }`), which the one-name rule refuses, so its two cases are written out.

## RQ1: `rq1.py`

Per benchmark, three programs: **effect** (as written), **wrapped** (the interface deleted
and renamed to the handler, so the handler is an ordinary struct with actions) and **inline**
(effect-free twin). The script checks that the effect program's IR equals the wrapped one's
up to operation marks and source names, that all three give the same verdict, distinct states
and depth, and reports the median search time (`seconds` in `--json`) of `--repeats` runs on
one worker, the variants taking turns, for the JIT and the VM.

```console
$ python3 bench/effects/rq1.py --spock target/release/spock --repeats 7 --backends jit,vm
```

## RQ2: `rq2_mutants.py`

`cargo mutants -p spock_types -f 'crates/spock_types/src/effects/*.rs'`, killed by
`cargo test -p spock_types` (sharded 8 ways in CI). The script sorts each mutant by the function it is in
(found in the sources, so edits that move lines don't matter) into a check (`FNS`: opacity, linearity, commit, constructors, types, binding, typed
opacity, typed linearity, driver) and writes the kill table and the missed mutants.

CI also runs each half of the checks alone (`config: walk`, `config: typed`): the syntactic
checks with the typed check off (`patch_walk_only.py`), mutating them, and the typed check
with the syntactic checks off (`patch_typed_only.py`), mutating it, skipping the tests of the
half that is off. `--alone` then sorts each mutant the full run missed into "covered by the
other half" (caught alone) or "missed alone" (a test gap or an equivalent mutant).

RQ1 runs twice in CI: with this branch's engine and with PR 1's (644a87d), whose run-time
commit check and operation records were not yet cut (F0014 §1).

```console
$ python3 bench/effects/rq2_mutants.py mutants.out --md rq2.md
```

### Pinned verdicts

`spock_types`' unit test `effects::cases` loads every program in `tests/typed_cases` (Fable's
rev 2.7 set) and `tests/effect_cases` (cases for the gaps the first mutant run showed) three
times: both halves on, the walk alone, the typed check alone (`SKIP_SYNTACTIC`,
`SKIP_TYPED`), and compares the three results, `ok` or the refusal's first line, with
`tests/effect_cases/VERDICTS` (`SPOCK_BLESS=1` rewrites it). Pinning both halves found two
programs the design allows that the walk refuses (`ok_alias_bind`, `s_ok`), and that the walk's
refutable-`let` rule is behind the language's own (a `let` binds only names or tuples).
