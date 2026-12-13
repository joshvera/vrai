# Modelling rules, written before the model was checked

Purpose: a blind modelling exercise. The modeller read only the OCaml runtime C
source at tag `5.4.0` (`907eec0b75c5bcf0fe6da5f4b9f11c5c22995a16`, Oct 9 2025):
`runtime/weak.c`, `runtime/caml/weak.h`, the ephemeron parts of
`runtime/major_gc.c` (`ephe_mark`, `ephe_sweep`, `major_collection_slice`,
`stw_cycle_all_domains`, phase completion) and of `runtime/minor_gc.c`
(`oldify_mopup`, `ephe_clean_minor`). No issue tracker, PR, changelog, commit
message, blog post or other write-up about ephemeron or `Weak` bugs was read.
These rules were committed before the spec was first run.

## Scope

- One weak array of length 1 (an ephemeron with one key and no data), created
  by domain `d0`, so it sits on `d0`'s ephemeron lists. Only `d0`'s GC slices
  mark or sweep it.
- Three domains. Each runs one primitive at a time: `Weak.set` or `Weak.get`,
  or (for `d0`) a slice of ephemeron GC work. Domains loop forever.
- One major cycle, collapsed to three phases: `Mark` (stands for
  `Phase_sweep_and_mark_main` and `Phase_mark_final`, where `weak.c` does no
  cleaning), `SweepEphe` (`Phase_sweep_ephe`) and `Done` (the next cycle's
  STW, after which unmarked blocks are garbage). At most one minor GC.
- Values: `ka`, `kb` are major blocks held by mutators (marked by the end of
  marking). `kd` is a major block reachable only through the weak slot
  (unmarked unless a `get` darkens it). `kf` is a `Forward_tag` block (a
  forced lazy) whose target is `ka`; `kf` itself is reachable only through the
  slot. `ky` is a block on `d1`'s minor heap; whether `d1` still holds it at
  the minor GC is chosen at init. `kyp` is its promoted copy.
- Mutators store values they hold: any domain may store `ka`, `kb` or clear
  the slot; `d1` may also store `ky`.

## Atomicity rule (chosen a priori)

1. Every load, store or CAS of a shared word (an ephemeron field) is one
   step. Thread-local computation (tag tests, `is_unmarked` on a fixed mark
   bit, branching) folds into the adjacent step.
2. Plain C accesses to ephemeron fields are indivisible word accesses under
   sequential consistency. This hides weak-memory reorderings, so anything
   found is reachable on real hardware; things missed might still exist.
3. `caml_ephe_await_key` is a load that blocks while the field holds
   `caml_ephe_locked`. In `do_check_key_clean` the await and the later
   `Field(e, offset)` read are two separate loads.
4. `caml_gc_phase` changes only in stop-the-world sections. A phase change or
   a minor GC is taken only when no domain is inside a primitive.
   Allocation points inside `get` after the field read are ignored (the read
   value is a local root and stays valid).
5. Mark bits are fixed after marking. The mark loop itself is abstracted to
   the reachability above. A `get` that returns an unmarked block during
   `Mark` darkens it (it becomes marked).
6. Leaving the minor GC is staggered, as the comment above
   `caml_ephe_await_key` says: after the STW promote phase other domains may
   resume while `d1` still has to run `ephe_clean_minor`.

## What the API promises (invariants)

- P1, linearizable slot: a `Weak.get` returns a value the slot held at some
  instant during the call, or `None` when that value is unreachable.
  `kf` and `ka` count as the same value (forwarding is transparent), and
  `ky` and `kyp` likewise.
- P2, no resurrection: `Weak.get` never returns a block the GC has decided
  is dead (unmarked during `SweepEphe`).
- P3, no dangling pointer: when the cycle ends, the slot holds no unmarked
  major block.
- P4, quiescent agreement: when no primitive is in flight and the abstract
  slot value is live, the field holds it.

The ghost state behind P1 is the abstract slot value, updated at the store in
`ephe_modify`, and per in-flight `get` the set of abstract values seen since
the call began.
