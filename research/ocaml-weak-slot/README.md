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

Caveats. The model was written after reading the issue, so it shows the
model route is cheap and fast, not that it was found blind. What finds the bug
is the decision to make the GC's test and write separate steps;
`atomic_clean` passes. The model leaves out GC phases, the data field, young
values, `ephe_mark` budgets, and the mutator-side `do_check_key_clean` race
the issue lists on Nov 17. It does not cover #14349, which is a different bug.
It says nothing about the real runtime beyond the protocol: no run of OCaml
is involved.

Checked at vrai 4fa98e7 with `spock` built from `spock/` at that commit.
OCaml source read: `runtime/weak.c` on ocaml/ocaml trunk, Dec 12 2026.
