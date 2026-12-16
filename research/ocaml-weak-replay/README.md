# Replaying the weak-slot race on real OCaml 5.4.0

Research, not a Vrai feature. [`../ocaml-weak-slot/`](../ocaml-weak-slot/)
found two schedules in a Spock model of OCaml's weak arrays
([ocaml/ocaml#15304](https://github.com/ocaml/ocaml/issues/15304)): the GC
reads a slot, the mutator completes a `Weak.set`, then the GC writes a value
computed from its stale read. This directory replays those two schedules
against the real OCaml 5.4.0 runtime (tag `5.4.0`, `907eec0b`), so a model
counterexample becomes a run that fails every time.

## How

`hook.patch` adds a test-only pause hook (about 70 lines in `weak.c`, one
call in `major_gc.c`). A test arms one ephemeron and a set of sites; the
first GC store to that ephemeron at an armed site spins between its read and
its write until the test releases it, or for 5 s. Sites: the dead-key store
in `caml_ephe_clean` (sweep), and the `Forward_tag` short-circuit stores in
`ephe_mark` (mark) and `caml_ephe_clean`. The hook changes no store.
`hook-cas.patch` is the same hook plus the fix the model checked: each of
those stores, and the one in `do_check_key_clean`, becomes a compare-and-swap
from the value read.

`replay.ml` runs one schedule per process. Domain D0 allocates the weak
array, so its GC cleans it; domain D1 is the only domain that calls `Weak`
on it. D0 arms the hook and runs incremental `Gc.major_slice`s (a
`Gc.full_major` runs inside a stop-the-world section where D1 cannot act).
D1 runs slices while it waits, then, inside the window, one `Weak.set` and
the release. D0 then checks `Weak.get`.

| mode | slot before | D1 in the window | correct `get` |
|---|---|---|---|
| `sweep` | a dead key | `Weak.set a 0 (Some x)` | `Some x` |
| `mark` | a forced lazy (Forward block) | `Weak.set a 0 None` | `None` |
| `sweep-control`, `mark-control` | same | nothing; the set runs after the GC | same |

Each run prints `RESULT <mode> <verdict> site=<n>`: `OK`, `LOST_SET`,
`UNSET_RETURNED`, or `NOWINDOW` if the GC never reached an armed store.
`run.sh` (and so the workflow) fails unless every run gives the expected
verdict: `LOST_SET` and `UNSET_RETURNED` for the two race modes on the hook-only
build, `OK` everywhere else.

## Results

GitHub-hosted `ubuntu-24.04`, 20 runs per mode and build
([run](https://github.com/vrai-lang/vrai/actions/runs/49044540463), head e711ec2):

| mode | hook only (5.4.0 stores) | hook + CAS |
|---|---|---|
| `sweep` | `LOST_SET` 20/20 | `OK` 20/20 |
| `mark` | `UNSET_RETURNED` 20/20 | `OK` 20/20 |
| `sweep-control` | `OK` 20/20 | `OK` 20/20 |
| `mark-control` | `OK` 20/20 | `OK` 20/20 |

Every run paused at the expected site (`site=1`, the sweep dead-key store;
`site=2`, the `ephe_mark` short-circuit). A local run in a 4-core container
gave the same verdicts in 200 of 200 runs per cell.

The race modes never needed timing luck: the hook pauses the GC at the
store, so the schedule is the model's. The controls run the same pause with
the set moved out of the window, and pass, so the hook alone does not lose
values.

## Limits

- The hook decides the interleaving. This shows the 5.4.0 code loses a
  store under the model's schedule; it does not measure how often the
  schedule occurs unhooked (the issue reports 3 losses in 150 rounds of 15M
  stores on trunk).
- Only the two GC-side schedules are replayed. The `do_check_key_clean`
  schedule from the blind model needs two mutator domains and is not here,
  though `hook-cas.patch` changes that store too.
- `hook-cas.patch` is the fix the model checked, not a reviewed runtime
  patch. Nothing here has been sent upstream.

Run: `just build` then `just replay` (`RUNS=20` by default; the hook fixes the schedule, so runs check the setup, not a rate), or the
`ocaml weak replay` workflow on GitHub-hosted runners.
