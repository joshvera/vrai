# Where the formal/Pipeline Lean build spends its time

Research for the AnTT comparison (`research/antt-kernel/`), not a gate. The question: of the
Pipeline build's wall time, how much is tactic elaboration, how much kernel type checking and
how much compilation (`precompileModules`, `native_decide`). Only the first is what porting
proofs to AnTT's elaborator could speed up; only the second is what AnTT's kernel speeds up.

`.github/workflows/lean-profile.yml` runs a cold `lake build` of formal/Pipeline (default
targets; not `Proofs.Big`/`Proofs.Nightly`) on a GitHub-hosted runner with Lean's profiler on
(`enable.sh`: `-Dprofiler=true -Dprofiler.threshold=50` in every package), stamps each line, and
uploads `build.log` and `summary.txt` (`summarize.py`): module wall times, profiler categories
summed over modules, time per tactic (events of 50 ms or more), and the slowest source positions.

The profiler counts CPU per category inside one `lean` process; Lake runs modules in parallel,
so summed module wall exceeds the job's wall.

## Result (run 50366344723, vrai `724c684`, ubuntu-latest, 4 cores)

The cold build step took 21.6 min wall; Lake ran 2,419 jobs, 58.1 min summed. Of those, 855 C
compiles of precompiled modules (`:c.o`) are 13.4 min summed.

Profiler categories summed over modules (CPU inside `lean`; "blocked" is the main thread waiting
on parallel tasks and overlaps the rest):

| category | s | share |
|---|---:|---:|
| blocked (unaccounted) | 2,824 | 44.5% |
| type checking (kernel) | 836 | 13.2% |
| tactic execution | 799 | 12.6% |
| simp | 529 | 8.3% |
| interpretation (`native_decide`, `#eval`) | 332 | 5.2% |
| import | 258 | 4.1% |
| elaboration | 207 | 3.3% |
| linting | 103 | 1.6% |

The slowest positions: one linter run of 57 s (`Surface/Check/Expr.lean:295`); compiled
verdicts in `Proofs/ElabNative`, `ElabRefineNative`, `Native` (interpretation, 33 to 41 s
each); kernel verdicts in `Proofs/Kernel`, `Sym`, `SymRefine`, `IR`, `NonvacuityTokenRing`
(15 to 25 s each); tactic proofs in `Proofs/Ewd998/Live.lean:529` (27 s) and
`Surface/Tr/Fuel.lean:270` (11 s, `partial_fixpoint` monotonicity). The slowest module is
`Surface/Tr/FragmentGuardSequence` (9,492 lines, 206 s), which serializes the build.
