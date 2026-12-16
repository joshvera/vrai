# Can cleanup erase a live replacement?

Yes in the model. The smallest public example needs a one-cell weak array,
one client, and a major collector on another domain. The array stays rooted.
The old referent is dead. The client keeps the replacement strongly reachable
through the final read.

| Step | Collector | Client | Cell |
| --- | --- | --- | --- |
| 1 | Reads the dead key and decides to clear it | | old |
| 2 | | Finds the old key dead and clears it and the empty data slot | empty |
| 3 | | Completes `Weak.set a 0 (Some fresh)` | fresh |
| 4 | Clears the key using the decision from step 1 and finishes cleanup | | empty |
| 5 | | `Weak.get a 0` returns `None` | empty |

These rows group the individual accesses in `weak_key_store`.
[Weak](https://github.com/ocaml/ocaml/blob/5.4.0/stdlib/weak.mli#L21-L62)
allows erasing an unused referent. That does not explain losing this one.
[Weak.set](https://github.com/ocaml/ocaml/blob/5.4.0/stdlib/weak.ml#L39-L50)
uses the ephemeron key setter. Compare the collector's
[load and unconditional clear](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/weak.c#L145-L185)
with the client's [key cleanup](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/weak.c#L127-L143)
and [release store](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/weak.c#L219-L257).
The store does not revalidate the collector's earlier read.
`major_key_store` finds the same loss with data present.

## What the checks mean

[Rules fixed before search](RULES.md) · [Exact runs and traces](OUTPUT.md)

* **Sequential operations.** `api.spock` uses the
  [field offsets](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/caml/weak.h#L59-L91)
  and [primitive bindings](https://github.com/ocaml/ocaml/blob/5.4.0/stdlib/obj.ml#L94-L155).
  Two one-key objects, two distinct boxes and empty slots allow arbitrary
  sequences of valid reads, checks, writes, unsets and one-slot blits in
  either direction. The step property checks replies and untouched fields.
  It also applies the [K1.query comparison](https://github.com/ocaml/ocaml/blob/5.4.0/stdlib/ephemeron.ml#L404-L414)
  to each shape. This tests [physical identity](https://github.com/ocaml/ocaml/blob/5.4.0/stdlib/ephemeron.mli#L149-L157).
  Mutating a K1 through its public interface is not assumed.
* **Stable major collection.** `marking.spock` tests the
  [least fixed point and slot rules](https://github.com/ocaml/ocaml/blob/5.4.0/stdlib/ephemeron.mli#L35-L55).
  E has two slots drawn from empty, A, B and C, and data C. F has key B
  and data A. An optional ordinary edge C to B closes a cycle when E
  needs A. All eight root sets give 256 initial graphs in total.
  Each productive [visit](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/major_gc.c#L331-L395)
  or ordinary scan marks one object. At quiescence, the mark set must be
  closed and contained in every closed superset of the roots. Sweeping
  must keep the live keys and remove data if any full key died, even if
  the data itself is rooted. Both checks hold. The deliberate
  `one_key_suffices` mutation fails by marking C with one empty slot and
  one dead A. It tests the oracle.
* **Major overlap.** `overlap.spock` starts at
  [ephemeron sweep](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/major_gc.c#L1955-L1989).
  The [runtime comment](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/weak.c#L94-L122)
  calls for access as if all cleaning happened together.
  `major_data_load` and `major_data_check` see independently rooted data
  after the collector clears the dead key but before it clears data.
  The client's cleaner sees no dead key. In `major_data_store` the
  collector's pending clear overwrites fresh data. A subsequent get
  observes the loss. `major_white` reaches the same read window with an
  unmarked payload. White denotes its color at the [load before darkening](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/weak.c#L288-L305).
  A debug build also has an [assertion](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/weak.c#L181-L195)
  on this path. No memory fault is inferred. `major_keys` checks key
  reads and retention for surviving keys. `after_sweep` delays the
  client until cleanup ends. Both pass.
* **Minor overlap.** After the [promotion barrier](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/minor_gc.c#L685-L728),
  another domain can run while the owner [clears data and unlocks a key](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/minor_gc.c#L733-L760).
  We start with a [successfully locked local key](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/minor_gc.c#L428-L475)
  and vary whether promotion succeeded. Key access waits. Data access
  outside major sweep does not inspect that lock. `minor_keys` and
  `after_unlock` pass. The three `minor_data_*` traces refute treating
  the barrier as the instant cleanup becomes visible. The public API
  does not specify this instant. Ordering the data access before cleanup
  could explain those observations.
* **Last mark visit.** `last_visit.spock` assumes a final unsuccessful
  marking visit, no new marking work and no further ephemeron round.
  A replacement can arrive after the owner reads the white key and before
  the phase change. The setter skips sweep cleanup. The new key is live,
  so sweep leaves an unmarked payload in place, contrary to the debug
  assertion above. `extra_round` avoids this outcome. This is conditional
  on [round accounting](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/major_gc.c#L1917-L1953)
  and [phase completion](https://github.com/ocaml/ocaml/blob/5.4.0/runtime/major_gc.c#L1743-L1790)
  permitting that schedule. The model does not establish that they do.

## Evidence boundary

From the repository root, run `just research/ephemeron-model/build` once.
Then run `just research/ephemeron-model/check` for named expectations and
`just research/ephemeron-model/raw` for ungraded outcomes. The latter
exits 12 on the counterexamples. I added the named expectations after
the initial exploration to pin the observed results.

These are finite explicit searches with Vrai's Rust checker. Locked,
dead, marked and rooted inputs stand for states at the indicated cuts.
No concurrent client writers, callbacks, copy getters, overlapping array
ranges, moving heap, weak memory, allocation failure or scheduler model.
The checks run no OCaml code. They establish no C refinement or Lean theorem.
