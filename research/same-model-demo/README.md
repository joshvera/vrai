# Experimental KVS begin and rollback demo

Use Python 3.11+ and prebuilt tools. From this directory run
`just experimental-demo OUT AST_DUMP IR_DUMP PIPELINE DRIVE_KVS` with a fresh
scratch directory and paths to the two exporters, the Lean pipeline and the
F0022 integration test binary. For the independent Surface D0 comparison run
`just experimental-d0 OUT LEAN SURFACE_IMPORTS` with the Lean executable and
the matching Surface build's lib/lean directory. These two recipes use the supplied binaries.

## Hosted run

A push to `codex/same-model-demo` runs the experimental workflow on GitHub.
It checks out the push SHA and runs `just experimental-hosted` with a fresh
evidence directory. The recipe builds the four tools and Surface imports
from a clean archive of that commit. It uses the tracked AST exporter and
stages the IR exporter as a Cargo example in the temporary copy. It restores
no build outputs and consults no suite memo.

Download `same-model-<sha>-<run_id>-<attempt>` even on failure. Compare
`expected-sha` and `checkout` with the reviewed head. Inspect the model,
version and hash files, setup and build logs, `demo.log`, `d0.log`, `d0.err`
and the raw evidence under `run/`. Require a successful job and zero
`hosted.exit`, `demo.exit` and `d0.exit`. A missing result leaves the run
incomplete. Early failures can have only the Actions log. The artifact
records one execution and does not authenticate a release.

## D1. One request

The source base is Vrai `225c559b3cf3faa9a0f920c41de70d6cd42ee3c0`,
Spock workspace 0.15.0. [kvs.spock](kvs.spock) retains the five fields, domains,
initialization, begin and rollback bodies of the [F0022 model](../../spock/crates/spock_trace/tests/drive/kvs.spock).
It restricts next to those two actions, retaining the outer open-ID binder
on rollback. The only model is `small`, with three transaction IDs, two keys,
two values, deadlock checking on, no symmetry, constraints or fairness.

The only request is the step property `State::one_tx_only`. Every **state-changing**
step must toggle exactly one transaction's membership and preserve the committed
store. Its body and request are pinned by the source SHA-256
`5f884e5ab7bcba90929dc9da5098cb4203f5f7c2a21385fb9904ed36fc05ba18`.
The full model's write and commit operations and lifecycle invariant are out
of scope. No writes occur here, so the store preservation check sees only an
empty store. Refusals are checked separately by the driver.

## D2. Translation and verdict

The recipe places those bytes at `OUT/kvs/tests/drive/kvs.spock`, the relative
path the Rust test opens in its working directory. Both exporters read it there.
Inspect `tools.json`, per-command argv, stdout, stderr and exits, graph and IR.
The recipe checks the exported request, typed census, lowering comparison,
bounded typed/IR differential and verdict. Expect 8 states, 25 generated
including init, depth 4. The differential uses a 16-state limit and zero
additional samples. A successful demo requires the following controls.

- In `clear-all`, rollback clears every open ID. Begin t1, begin t2, roll back
  t1 changes two memberships. Require an unsafe verdict for the same request.
- In `stutter`, rollback keeps the ID. On reachable states this changes nothing.
  [checkStepC](../../formal/Pipeline/Pipeline/Constrained.lean#L186) exempts
  equal states. Require a safe verdict **and** a named-step mismatch with the
  healthy store. These controls have their own source, graph, IR and logs.

## D3. Implementation boundary

The existing [bounded tests](../../spock/crates/spock_trace/tests/drive/kvs_bounded.rs)
drive the real Store through the generated adapter. They compare five fields
from reset and check enabledness against next. Require 48 healthy terminal
pairs, 24 took and 24 refused, plus the existing longer history. Run the
fault test twice in fresh processes. The seeded Store fault
`RollbackKeepsOpen` must leave t1 open on call two of begin(t1), rollback(t1).
Compare the two observed mismatch records. This is a fixed reset path, with
no random seed or universal implementation guarantee. A named wrong state
can be caught even when the step property alone exempts it.

## Where the chain stops

The first unsupported proof link is independent source validity to successful
translation. The [first fragment](../../docs/research/proof-fragment.md)
admits scalar records and one invariant. This slice already exceeds it at the
map-valued store and also uses sets, options, comprehensions, parameterized
actions, bounded choice and a two-state predicate. Binary acceptance is
observable. [accept_iff](../../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L35)
already assumes successful translation on its right side.

- **#248** needs independent syntax and bounds for those constructs, resolution
  of the ID domains and step predicate, and total translation preserving the
  exact request and deadlock policy without fuel exhaustion or dropped cases.
- **#249** needs fieldwise source, typed and decoded IR agreement on init,
  enabledness including the outer rollback binder, ordered successors, errors
  and the nonstuttering predicate. Transfer error-free paths and verdicts in
  both directions. Preserve the difference between refusal and a taken stutter.
- [checkTreeC_sound and refuteCB_sound](../../formal/Pipeline/Pipeline/Constrained.lean)
  concern the typed model. [checkLowering_sound](../../formal/Pipeline/Pipeline/Lowering/Check.lean#L60)
  still requires IR safety. An observed positive comparison supplies no IR
  safety proof. **#273** still needs authenticated invocation and independent
  evidence validation. The parser, exporters, binaries, execution, test adapter
  and report capture remain trusted. The recipe records binary hashes for audit.
  Its success establishes neither release provenance nor Rust refinement.
