# Experimental scalar replay for #273

The single request in [capture.spock](capture.spock) is `demo` / `S::safe`.
A two-slot counter must keep one slot free (`self.n < 2`). The state is a
single signed integer, initially 0. The constraint always admits, deadlock
checking is on and there is no terminal exemption. The first binding computes
two checked increments. A second binding shadows it with 2. The first step
violates the invariant. Changing byte 153 from 2 to 1 gives a safe control
with the same request name. Preserve whitespace for the exact witness spans.
Neither run uses the KVS model, its results or a different example's verdict.

## Run from the parent directory

Use Python 3.11+, the existing AST and IR exporters, pipeline, Lean 4.36.0
and two **separate** prebuilt Lean import paths. Use #248 at
`95c930e0e6d4810eddba72b5884674cbed7fc082` for FRAGMENT and #249 at
`fce6adf6fb4ec73cd5c75ffff827b9088b6e1aaf` for PRESERVATION. Each can be
a colon-separated search path. Use trusted local paths for all tools.

1. `just experimental-scalar-build DRIVER TRACE_RLIB` links [drive.rs](drive.rs)
   with Rust 1.97 and an existing Spock 0.15.0 spock_trace rlib with the
   check feature and matching dependencies alongside it.
2. `just experimental-scalar OUT AST IR PIPELINE DRIVER LEAN FRAGMENT PRESERVATION`
   requires a fresh OUT. Keep the printed SHA-256 receipt independently.
3. `just experimental-scalar-check RECEIPT OUT AST IR PIPELINE DRIVER LEAN FRAGMENT PRESERVATION`
   requires the same tool paths. It validates the receipt and regenerates the
   evidence in private scratch using the verifier's inputs. It executes no
   commands from OUT. Only the three lowercheck timings may vary on replay.

The manifest binds a random run ID and relative file names to SHA-256
digests via canonical compact JSON. Inspect the exact sources, graph, IR,
states, tool hashes and per-command argv, output, error and exit files.
Swapping the two verdicts breaks the receipt. Even with a new receipt,
the swapped verdicts disagree with fresh execution. Identical report bytes
from different executions are indistinguishable in isolation.

## What can be checked

| Case | Raw init and next | Typed checks at fuel 16 | Rust observations from reset |
|---|---|---|---|
| two | 0 → 2 → 2 | refuteCB true, verifyCK false | 0 → 2, invariant violation on line 2 |
| two, capacity set one too low | same model | same request | 0 → 1, wrong transition on line 2, replay twice with seed 273 |
| one | 0 → 1 → 1 | verifyCK true, refuteCB false | both steps matched |

[Bounded.lean](Bounded.lean) runs #248's independent bounded judgment, checks
the four selections and runs acceptance. See `Fragment.lean:351–359` at #248.
Both graphs have 58 nodes and depth 9. Validity alone does not supply
the body premises of `FragmentComplete.lean:271–287`.

[Replay.lean](Replay.lean) specializes existing #249 results on the Lean
term `Cases.letGraph true`. See `Preservation/StrictLet.lean:17–23,361–396`
and `Preservation/Front.lean:109–127` under
`formal/Pipeline/Pipeline/Surface/Tr/`. On that term, Corresponds includes
acceptance, typing, request retention and ordered source/typed next results
with the error bit. Only **two** matches its re-encoded graph. **One** has
a different literal at the same span. The specialization does not cover it.

The executable checks independently decode each pinned IR and compare the
complete raw init and successor lists, constraints and invariant on both
members against source and typed evaluation. Any error, empty expansion or
extra candidate fails. For **two**, the first edge suffices and the endpoint
violates exactly the selected predicate. For **one**, both admitted states
are safe and the set is closed. The differential and search counts alone
would not establish either result.

## Boundary for proof authors

The first unproved bridge on the primary input is from the trusted parser
export to the witness term. Equality of `Surface.encGraph` outputs is an
execution check. For this file show that decoding the pinned export gives
`Cases.letGraph true`, including all spans and file identity, or prove the
required round trip on these graphs. A one-byte change at 153 preserves
validity but reverses the verdict. It must fail this identity check.
Even assuming graph identity, Corresponds alone does not transfer init,
predicates, raw IR expansion or a safety answer. Relate those to the same
accepted model on 0 and 2, then transport the error-free violating edge.
For **one**, first generalize the shadow literal and then transport closure.

The adapter exercises an independent checked increment with a capacity cap
on these reset paths only. It stops on the model violation. The trace
driver checks named behavior separately from the safety checks. This is
bounded execution evidence. The collector, tool and import selection,
compilation, runtime, capture and hashes remain trusted. Only selected
imports are hashed. No authenticated build, release invocation, general
source-to-IR theorem or Rust refinement follows.
