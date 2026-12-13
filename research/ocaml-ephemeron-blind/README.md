# Blind model of OCaml 5 weak arrays under concurrent GC

Question: would someone who knows of no ephemeron bug write a Spock model of
OCaml 5's `Weak` runtime that finds a concurrency bug? This directory is one
such attempt. The model was written from the runtime C source at tag `5.4.0`
(`907eec0b75c5bcf0fe6da5f4b9f11c5c22995a16`, Oct 9 2025) and nothing else:
no issue, PR, changelog, commit message or write-up about ephemeron or `Weak`
bugs was read, and no project notes about OCaml. The scope, the atomicity rule
and the invariants are in [RULES.md](RULES.md), committed and pushed as
`569c0b8` before the spec existed.

Files read: `runtime/weak.c`, `runtime/caml/weak.h`, the ephemeron code of
`runtime/major_gc.c` (`ephe_mark`, `ephe_sweep`, `major_collection_slice`,
`stw_cycle_all_domains`, phase completion) and of `runtime/minor_gc.c`
(`oldify_mopup`, `ephe_clean_minor`).

Run `just check` (all models, each graded against its recorded outcome) or
`just trace <model>` for a counterexample. `just build` builds spock.

## Result

On the 5.4.0 code the model finds two lost-update races on a weak array's key
field. Both are a plain read, then a plain store computed from the stale read,
with no CAS between them. Memory safety holds in the model: no `get` returns a
block the GC has decided is dead, and no dangling pointer survives the cycle.

1. **Sweep clean erases a `Weak.set`** (`handoff_dead_key`, 16 states).
   The array's slot holds a block that became unreachable. In
   `Phase_sweep_ephe` the owning domain D0 runs `ephe_sweep` →
   `caml_ephe_clean`, reads the dead key, and is about to store
   `caml_ephe_none`. Domain D1 calls `Weak.set a 0 (Some x)` with `x` live and
   completes. D0's store lands and erases `x`. D1's next `Weak.get a 0`
   returns `None` while D1 still holds `x`. D0 only runs GC here: the user
   program has no race on the array.
2. **Mark short-circuit resurrects an old value** (`handoff_forward`,
   10 states). The slot holds a forced lazy (`Forward_tag`). During marking,
   D0's `ephe_mark` reads it and short-circuits it with
   `Field(v, i) = key = f`. In between, D1 runs `Weak.set a 0 None` and
   completes. D0's store puts the lazy's target back, and D1's next `get`
   returns `Some` of a value it removed. `caml_ephe_clean` has the same
   short-circuit store in the sweep phase.

Two more shapes of the same race appear once other domains also call `Weak`.
A concurrent `Weak.set`'s clean store can make another domain's `get` see a
transient `None` that no linearization explains (`cas_gc_only`, 17 states).
And a pure `Weak.get` can erase another domain's completed `Weak.set`: its
`do_check_key_clean` reads the dead key, the other domain sets and returns, and
the getter's store of `caml_ephe_none` lands (seen in a scratch copy of
`cas_gc_only` with only the set-side clean made a CAS, 17 states).

A candidate fix, making every cleaning or short-circuit store a CAS against the
value read, passes all four invariants (`cas_clean`). Fixing only the GC side
or only the mutator side leaves a violation.

All runs: `spock check --no-cache` at vrai `b694126`, release build, 4 cores.

| Model | Scope | Outcome | Distinct states | Depth | Seconds |
|---|---|---|---:|---:|---:|
| `weak_slot` | everything | P4 violated | 39,024 | 7 | 0.23 |
| `no_forward` | no `Kf` | P4 violated | 279,069 | 12 | 0.76 |
| `dead_key_only` | `Kd` only | P4 violated | 177,827 | 12 | 0.56 |
| `forward_only` | `Kf` only | P4 violated | 22,605 | 7 | 0.21 |
| `young_only` | `Ky` and the minor GC lock only | ok | 916,028 | 29 | 2.34 |
| `observed` | everything, P1-P3 only | P1 violated | 176,504 | 10 | 0.45 |
| `handoff` | one user domain, P1-P3 | P1 violated | 2,365 | 10 | 0.05 |
| `handoff_forward` | as above, `Kf` only | P1 violated | 1,563 | 10 | 0.04 |
| `handoff_dead_key` | as above, `Kd` only | P1 violated | 2,609 | 16 | 0.05 |
| `memory_safety` | everything, P2 and P3 only | ok | 11,038,789 | 42 | 31.48 |
| `cas_clean` | CAS on both sides (not 5.4.0) | ok | 6,674,287 | 36 | 17.79 |
| `cas_gc_only` | CAS in GC only | P1 violated | 1,458,535 | 17 | 3.38 |
| `cas_mutator_only` | CAS in set/get only | P1 violated | 176,504 | 10 | 0.40 |

P2 and P3 are not vacuous: deleting the clear in `caml_ephe_clean` (the
`SweepClear` branch) violates P3, and deleting the clear in `get`'s
`do_check_key_clean` violates P2. Those were one-line edits to scratch copies,
not kept here.

## Modelling choices that mattered

- **One step per shared access** (rule 1). Both races need the read and the
  store of a clean to be separate steps. Making each clean store a CAS
  against the value read, which is equivalent to making the read and store
  one atomic step, finds nothing (`cas_clean`). Collapsing each clean to one
  step is a natural simplification, since each is a few lines with no lock.
- **Who touches the field.** Reading `major_collection_slice` shows that the
  owner domain sweeps its own ephemeron list in slices while other domains run
  OCaml code, so GC stores and mutator stores to the same field interleave.
  The model lets any domain call `Weak` and only D0 run the GC side.
- **A dead key in the slot at the start of the sweep.** Race 1 needs the
  slot to hold an unmarked block when `Phase_sweep_ephe` begins, which is the
  ordinary case for a weak pointer whose target died.
- **Forward blocks.** Race 2 exists only because `ephe_mark` and
  `caml_ephe_clean` short-circuit `Forward_tag` keys with a plain store. The
  modeller included `Kf` because that store was the only GC write to a key
  outside the sweep phase.
- **The minor GC protocol** (`caml_ephe_locked`, staggered exit) checked clean
  in this scope (`young_only`). Rule 6 put it in; it found nothing.

## Departures from RULES.md

- P1's first encoding fixed a set's linearization point at its final store.
  The first run then flagged a legal history: a `get` that returned the value
  of a `set` still in flight. P1 now also accepts the value of any `set` in
  flight when the `get` reads. This only weakens P1, and the P1 violations
  above are all with no `set` in flight.
- Scope switches (`FORWARDS`, `DEAD_KEY`, `YOUNG`, `MUTATORS`) and the CAS
  variants were added after the first run, to attribute each violation to one
  mechanism and to test a fix. The 5.4.0 behaviour is the models with both CAS
  constants false.

## Limits

- Sequential consistency (rule 2). Weak-memory reorderings could add
  behaviours; they cannot remove these.
- One key, no data, one major cycle, three domains. `Ephemeron` data,
  `blit`, `get_copy`, orphaning of a terminating domain's ephemerons and the
  `todo`/`live` list manipulation are not modelled. The ephemeron itself is
  always live.
- Marking is abstracted to reachability; `Kf` and `Kd` are treated as
  reachable only through the slot.
- These are model counterexamples. They have not been reproduced against an
  OCaml binary, and the model has not been compared with any known report.
