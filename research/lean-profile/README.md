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
