# Experiments for the AnTT route review

Experiments, not product code. Commits: vrai `72f99b7` (branch `claude/project-thread-wrsou6`),
rattle `3237c1496bb7` (AnTT built at `/tmp/ext/rattle/antt/target/release`), Lean 4.37.0.
No TLC, Apalache, fuzztla or generic checker is involved. All timings are from the review's
container (4 cores, 15 GB), one run each, so treat differences under 2x as noise.

## `reflect/`: proof by reflection for every N

A Petri net over counters (one counter per local state, so any number of identical processes),
a certificate (a finite basis of an upward-closed set that holds the bad markings, is closed
under predecessors and meets no initial marking `c + N·m` for any `N`), a checker `check`, and
`check_sound`: if `check net bad B = true` then for every `N` no reachable marking covers a bad
one. The instances are `k` copies of a lock-protected critical section (3k places, 2k
transitions, 3k basis vectors); the check costs about `54 k^4` comparisons. `K16bad` drops one
basis vector, and the check must answer `false`.

- `lean/Cover.lean`: checker and soundness, 163 lines, standard axioms, elaborates in 0.45 s.
  `lean/K*.lean`: instances proved by `decide +kernel` (Lean's kernel evaluates the checker).
- Translation: `mathlib/tools/translate` carries `Cover.check_sound` and the K4 to K16 instances
  to AnTT (1,878 items, no failure, 10.3 s); AnTT checks all 1,756 declarations in 3.4 s.
- `tools/emit.py`: instances as AnTT text over the translated names, as a host would emit them;
  Lean never sees these.
- `antt/src/Cover.antt`: the same checker and soundness written by hand in AnTT over native ℕ
  and std lists, 272 lines, about 25 minutes of work; it rests on no axiom. `tools/gen.py` writes
  its instances (and the Lean ones).
- `run.sh RATTLE WORK` reruns all of it (it builds the translator's dump program and `tr`).
  Each step was run by hand for the numbers below; the script as a whole has not been run end to end.

| instance (k) | Lean `decide +kernel` | Lean `native_decide` | AnTT kernel, translated checker | AnTT kernel, hand-written checker |
|---|---|---|---|---|
| 8 | 2.37 s, 779 MB | | (cached) | |
| 12 | 9.17 s, 2.3 GB | | 33 ms | |
| 16 | 27.5 s, 6.1 GB | 1.82 s | 87 ms kernel, 0.32 s process, 79 MB | 67 ms |
| 16bad (must be `false`) | | | 82 ms, `false` proved | 62 ms, `false` proved |
| 24 | killed at 12 GB after 52.6 s | 1.12 s | 357 ms, 112 MB | 279 ms |
| 32 | not run | 2.27 s | 1.08 s, 163 MB | 0.78 s |
| 48 | not run | | 5.25 s, 297 MB (needs `--step-limit`) | 3.78 s, 242 MB |

Lean times are whole `lean` processes (about 0.2 s of start-up); AnTT kernel times are the
declaration's `kernel_micros` from `antt report`. The proved kernel (`antt-core --kernel proved`,
empty cache) rechecks the whole translated tree (6,385 items, K4 to K16) in 0.67 s and the whole
hand-written tree with std (5,380 items, K8 to K48) in 14 s. Translated items rest on
`Prim.Axiom.lem` and `ml.Base.Choice.eps` (the translator's encoding of `Prop` and choice), even
`K16-ok`, a pure evaluation; the hand-written ones rest on none, so only they fall under the
proved kernel's theorem.

## `ewd-vc/`: the ewd998 consecution VCs, Lean `grind` vs AnTT tactics

The generated shallow model of `ewd998` at N = 4 (`formal/Pipeline/Pipeline/Proofs/Ewd998/Shallow.lean`)
and its consecution VCs (`step_inv`, `Four.lean`): every successor of a state of `C ∧ I` holds
`I ∧ Near`; 24 successors, 96 goals after Lean's split on the token position.

- `lean/EwdVC.lean`: a standalone copy (no Pipeline import). `lean EwdVC.lean`: 4.6 s wall;
  profiler: kernel 1.99 s, `grind` 0.91 s plus its `simp` 1.36 s, `simp` 0.98 s. One generic
  script (`simp only` on the definitions, then `grind`) closes all 96 goals.
- `antt/src/Ewd.tmpl`: the same model hand-ported (native ℤ, `cond` for Lean's decidable `if`,
  one lemma per successor). `tools/search.py` and `tools/leaves.py` try proof shapes as a
  generator would and write `antt/src/Ewd.antt`. Rerun: `ANTT_CACHE_DIR=$(mktemp -d) python3 -I
  tools/leaves.py ANTT_BIN antt` (edit the mount paths in `antt/antt-project.json` first).
  `antt/src/Ewd.antt` as left on disk is the round-0 file of `leaves.py`. `search.py` regenerates
  row 1. Rows 2–4 came from hand edits of the proof terms between runs and are not kept as
  scripts; `leaves.py` keeps the row-4 case structure (`omega` on the linear fields, splits by
  `pos4` and the old disjunct) and moves each branch into a lemma of its own.

| AnTT proof shape, per VC | VCs admitted (of 24) | run |
|---|---|---|
| `grind linear` on each field of `Good` | 4 (the `deactivate` VCs) | 39 s |
| `omega linear` on the linear fields, split on the old disjunct, `grind linear` per branch | 5 | 8 s |
| the same, `grind … steps 12800000` | 6 | 40 s |
| the same, also split on the token position, `unfolding computes` | 10 | 43 s |
| one lemma per (position, old disjunct), injection chosen by search (`leaves.py`) | not measured: round 0 (384 leaves) unfinished after 21 min CPU, stopped | >21 min |

Every refusal was a step limit (`grind` stopped at 4,000,000 or 12,800,000 steps), not a
counterexample. Lean's `grind` chooses the disjunct and splits the conditionals itself.
