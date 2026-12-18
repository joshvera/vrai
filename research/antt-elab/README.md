# AnTT's elaborator vs Lean's on vrai tactic proofs

Experiment, not product code. Question: do the same theorems elaborate and check faster in AnTT
(anthropics/rattle `3237c1496bb7`, `antt/`) than in Lean 4.37.0, and how long are the proofs?

Two slices of `formal/TypedTLA`, ported by hand with the same statements (`Prop` as `Type 0`,
`∃` as Σ, `∨` as `⊎`, Lean's `i + 1` as `suc i`, which AnTT's native numbers need):

| slice | Lean source | AnTT port | Lean (container) | AnTT (container) |
|---|---|---|---|---|
| StutterMap `mono`, `surj`, `last`, `ivt`, `last_lt` | Temporal.lean 98-145, Past.lean 38-66 | `antt/src/Stutter.antt` | 230-270 ms | 29-30 ms |
| all of `Trace.lean` (frontier simulation sound and complete) | `lean/Trace.lean` | `antt/src/Trace.antt` | 290-390 ms | 19 ms |

Lean: `leanprof.py FILE`, the profiler's cumulative times without import and initialization
(includes linting, about 5% here). AnTT: `antt report`, per-declaration `elab_micros` plus
`kernel_micros`, with an empty cache (imports from the library's cache). Both ports were
accepted with no axioms beyond the library's.

The ports differ in proof shape: AnTT has no tactic scripts (`induction`, `cases`, `intro`
sequences), so induction is a recursive function and case splits are clauses or `elim`. Trace's
forward direction folds the frontier from the front instead of Lean's snoc induction. `omega`
and `rw` carried most steps; definitions are shut until named on an `unfolding` line, and
AnTT's refusals named the line to add each time.

`antt-project.json` names the mounts as `RATTLE/antt/lib`; replace `RATTLE` with a checkout.
