# OCaml weak-slot race (ocaml/ocaml#15304)

Research model, not a Vrai feature. It asks whether a small Spock model finds
the race that Ethan Chou reproduced in OxCaml with a hashcons program under
Antithesis (about 540,000 stores there, 22 minutes of local stress).

[ocaml/ocaml#15304](https://github.com/ocaml/ocaml/issues/15304): the major GC
on one domain reads a weak-array key, decides what to write, and then writes
without checking that the slot still holds what it read. A `Weak.set` by the
owning mutator between the two steps is lost (dead key replaced by none), or a
`Weak.set None` is undone (a Forward key short-circuited to its target). The
issue says a Veil model of ephemeron marking found it once an atomic step was
split in two. Without a test hook it is rare on hardware: 3 lost stores in 150
rounds of 15M stores on trunk.

`weak_slot.spock` keeps one slot, one mutator and one GC. A slot holds
`Empty`, `Dead` (reads as empty), `Live`, or `FwdLive` (a Forward block to a
live value, reads as `Live`). The invariant `get_sees_last_set` says
`Weak.get` returns what the last completed `Weak.set` stored.

| model | GC step | result |
|---|---|---|
| `atomic_clean` | test and write in one step | ok, 56 states |
| `split_clean` | test, then unconditional write | violated in 5 states |
| `split_cas` | test, then compare-and-swap | ok, 106 states |
| `split_forward` | split, no dead key at start | violated in 5 states |
| `split_forward_cas` | as above with compare-and-swap | ok, 80 states |

Each model checks in about 0.01 s. The `split_clean` trace is the issue's
scenario: GC tests a dead key, the mutator cleans and stores `Live`, the GC
writes none. The `split_forward` trace is the "unset came back" case.

Run `just check` (expectations) or `just traces` (counterexamples).

## Blind model

A second attempt, [`../ocaml-ephemeron-blind/`](../ocaml-ephemeron-blind/),
was written without hindsight: from the OCaml 5.4.0 runtime source only
(`907eec0b`), with no issue, PR or changelog read, and with its scope,
atomicity rule and invariants pre-registered in `569c0b8` before the spec
existed. It treats each shared load and store as its own step and models
three domains, the minor GC's key locking, and four invariants (one
linearizability property, two memory-safety properties and their combination).

Is it the same bug as #15304? Yes. All three sites the issue lists turn up:

| #15304 site | blind model | states to violation |
|---|---|---:|
| `caml_ephe_clean` dead-key store in `Phase_sweep_ephe` (weak.c:177) | `handoff_dead_key` | 16 |
| `Forward_tag` short-circuit store in `ephe_mark` (major_gc.c:557-567) and `caml_ephe_clean` | `handoff_forward` | 10 |
| `do_check_key_clean` on the get/set path (Nov 17 comment) | `cas_gc_only` and a scratch variant | 17 |

Its candidate fix is the issue's: a compare-and-swap from the value read.
CAS on both the GC and the mutator side passes all invariants
(`cas_clean`, 6.7M states, 18 s); CAS on one side only still fails. Memory
safety holds (`memory_safety`, 11.0M states, 31 s), and the minor-GC locking
protocol checks clean (`young_only`). Like this model, it does not reach
#14349: orphaned ephemerons of a terminating domain are out of its scope.

What decided it was the same choice as here: one step per shared access. The
blind README says collapsing each clean to one step "is a natural
simplification", and with it (equivalently, with CAS) nothing is found.
Caveat: after the first run, P1 (linearizability) was loosened to accept the
value of a `set` still in flight; the violations above have no set in flight.
Scope switches and CAS variants were also added after the first run.

The pre-registration commit, rules and departures are in that directory's
`RULES.md` and `README.md`. `spock check --no-cache` on it at this branch:
13 models, 13 graded as recorded, 30 s.

### Timing of the blind counterexamples

`spock check research/ocaml-ephemeron-blind/ephemeron.spock --model <m> --no-cache --json`,
release build at e711ec2, 4-core cloud container, median of 10 runs:

| model | trace length | distinct states | wall, cold | engine | wall, warm cache |
|---|---:|---:|---:|---:|---:|
| `handoff_dead_key` (sweep) | 16 | 2,609 | 77 ms | 69 ms | 7 ms |
| `handoff_forward` (mark) | 10 | 1,563 | 68 ms | 60 ms | 7 ms |

"Trace length" is the counterexample's number of states (the "16 states"
and "10 states" above); the search visited the distinct states listed. The
engine time is spock's own `seconds`: lowering, Cranelift compilation and
search together; spock does not report them separately. The rest of the
cold wall time is process start, parsing and type checking. A warm run
replays the cached report without searching. With `SPOCK_WORKERS=1` the
engine time is about 50 ms for both.

## Caveats

The model in this directory was written after reading the issue, so it shows the
model route is cheap and fast, not that it was found blind. What finds the bug
is the decision to make the GC's test and write separate steps;
`atomic_clean` passes. The model leaves out GC phases, the data field, young
values, `ephe_mark` budgets, and the mutator-side `do_check_key_clean` race
the issue lists on Nov 17. It does not cover #14349, which is a different bug.
It says nothing about the real runtime beyond the protocol: no run of OCaml
is involved.

Checked at vrai 4fa98e7 with `spock` built from `spock/` at that commit.
OCaml source read: `runtime/weak.c` on ocaml/ocaml trunk, Dec 12 2026.
