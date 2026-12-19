# Experimental specialization independence tests (#551)

Each family runs each type alone, alongside the other type in both orders,
twice around the other type, with an unrelated generic owner, and with all
three. Only the target executes in the model. Calls in unselected branches
still go through checking and translation. A sibling that would fault cannot
hide the target's outcome.

The Rust CLI exposes the initial value through a second model with a false
invariant. The safety model has one initial state and only a guarded self-loop.
For a safe model, one generated state means refusal and two mean the step
was enabled. The Lean driver observes the same state and successors directly
and uses `verifyCN` and `refuteCB` for safety. Initial evaluation faults are
separate. Collection cases compare the entire singleton to each possible
result before projecting to an integer.

F0029 at `b97ea61d6` supports explicit scalar requests on the parsed impl.
Compare those values and faults with the current translator's function
body before inlining. This catches a missing narrowing even when the
inlined function checks the return type again. Collections, caller-side
assignment, step refusal and safety use Rust and the current Lean path.

## Reproduction

* `just fuzz-test` runs the offline comparison and generator controls.
* `just experimental-specialization-prepare` takes a fresh absolute output
  path, Spock and surface_ast_dump binaries, then optional first seed and
  count. The deterministic matrix always runs.
* `just experimental-specialization-lean` takes the pinned F0029 source
  directory, prepared path, production Lean import path and lane_lean.py.
  It runs the #550 guards and compiles four separate drivers. The three
  controls change copies of the recording state before translation.
* `just experimental-specialization-check` takes the output path. It reports
  the exact #550 mixed-layout refusal separately. Add `--strict` to fail on
  those rows too. A different error, changed sibling or incorrect successful
  result fails in both modes. Remove the exception when #550 is resolved.

The fuzz workflow uses `just experimental-specialization-hosted` on pull
requests and adds 16 generated families nightly. Failure artifacts contain
the source programs, exported input graphs and observations. These are
finite tests. The M5 theorem requirement belongs to the F0029 lane.
