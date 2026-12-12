# Experimental verification release checklist

Audit of merges after #212 (`800b5005`) through `origin/main` at
`caff28afb029ed9370a2e0c3029b7d782eb1180b` on 2026-12-12.
References use that tree unless a revision is given. Rust paths start at
`spock/crates/`, Lean paths at `formal/Pipeline/`.

- [ ] Keep each check opt-in and label help and docs experimental until promotion (`AGENTS.md:23-30`).
- [ ] Link a passing control and a model that fails for the intended reason. Distinguish bad inputs, broken adapters and reporting tests from failing models.
- [ ] Link clean full-corpus CI with the check enabled at the candidate SHA. Account for skips and compare the baseline (`docs/F0026-contracts.md:482-494`).

**Hold promotion for every entry below.** No qualifying CI link found in the
reviewed PRs or workflows. This is missing evidence, not a failed run.
Ordinary verdict CI can sample models and compares existing checker verdicts
(`.github/workflows/verdicts.yml:3-9,135-137`). It does not establish coverage
of these opt-ins.

## Main

- **#221 Tally composition.** The standalone example requires
  `--experimental-compose-tally`. Missing or wrong flag gives experimental
  usage and exit 2 before search. Its module docs also say experimental
  (`spock_engine/examples/compose_tally.rs:1-12,78-90`). Strong bounded
  controls exist. Original passes, while stale, drop, start and successor
  break the map with exit 1 and a specific prefix despite both individual
  checks passing (`spock_engine/examples/compose_tally/regressions.rs:4-52`).
  Only the pinned fixture is supported.
- **#224 structured diagnostics. Confirmed help-label violation.** Cargo
  `experimental-diagnostics` forwards to the report crate (`spock/Cargo.toml:18`).
  Default builds hide and reject both flags with exit 2. Enabled builds
  expose `--diagnostics` and `--diagnostics-json` on root, check and prove
  without calling them experimental. Neither output is requested by default
  (`spock/src/suite/mod.rs:39-46,94-95`, `spock/tests/diagnostics_cli.rs:7-29`).
  The design is marked design-only (`docs/research/diagnostics.md:1-6`).
  False invariant and overflow tests check reporting, with overflow skipped
  without Z3 (`spock/tests/diagnostics.rs:80-95,109-118`). No new predicate
  is evaluated (`spock_report/src/diagnostics.rs:1`). #224 explicitly leaves
  enabled corpus CI unrun.

### Lean scope

- **#210 named witness replay.** No experimental switch or product help.
  Only explicit harness invocation runs the matrix (`ci/witness_m0.py:347-351`).
  The M0 design describes standalone use without an experimental label
  (`docs/witness-replay.md:239-252`). The harness accepts a genuine lost-update
  counterexample and rejects a renamed claim (`ci/witness_m0.py:298-317`).
  The theorem concerns accepted reports (`Pipeline/Witness.lean:46-60`).
  Rejection tests mutate evidence. Corpus replay is planned. Resolve the
  flag and labeling gap before exposing this as a user check.
- **#213 EWD998 four.** A fixed certificate imported by the proof build
  (`Pipeline/Proofs/Gen.lean:9`), with no CLI flag or help. F0017 documents
  the instance (`docs/F0017-proof-certificates.md:565-594`). The standalone
  script detects altered source, altered certificate and a missing module
  (`scripts/cert-four.sh:53-70`). These are integrity controls for one proof,
  outside the scope of a general model checker release.

### Offline research on main

Paths in this table start at `research/`. Each README labels the experiment
at line 1. Each Python entry requires `--experimental` (argument error 2
without it) except relational replay, which gates the recipe. None adds
a default Spock check or supplies full-corpus CI.

| PR and directory | Gate and help within directory | Recorded control within directory |
| --- | --- | --- |
| #227 `relational` | `justfile:1-8` rejects wrong flag with experimental usage. Internal `replay.py:7` takes positional inputs directly. | Tally own passes, totals fails. Garage includes failing mutants (`README.md:25-39`). |
| #230 `concurrent-observations` | `observations.py:209-212` | Stale mask and lost update diverge with 14 (`README.md:33-36`). |
| #235 `concurrent-orders` | `orders.py:258-261` | 154 matches and 1,278 divergences including impossible joins (`README.md:50-65`). |
| #229 `replay-collisions` | `collisions.py:75-76` | Eight drive failures cover three collisions and a distinguishing control (`README.md:22-30`). |
| #231 `trace-cuts` | `cuts.py:82-83` | Removing a divergent line yields a false green (`README.md:14-21`). |
| #237 `trace-delivery` | `delivery.py:1,74-76` | Closing the reader changes divergence exit 14 to 0 (`README.md:29-42`). |
| #228 `walk-panel`, #236 `walk-dispatch` | `panel.py:221-224`, `dispatch.py:130-133` | Patch and capture preflights only. No mutant detection established (`walk-panel/README.md:16-21`, `walk-dispatch/README.md:1-4,49-51`). |

## Pending and later revisions

- **#233 replay M1, `25262363`.** Hidden experimental `trace drive --capture DIR`
  and separate `trace experimental-finalize DIR` (`spock/src/trace/drive.rs:84-87,117`,
  `spock/src/trace.rs:85-96`). No opt-in or a successful drive leaves no pending
  capture. Help omits both (`spock/tests/replay.rs:281-290,464-474`). Broken
  flush reproduces exit 14 in batch. Crossed Tally mappings refuse sealing
  with 150 (`spock/tests/replay.rs:197-220,245-273,394-407`). These test
  adapter and package failures. #242 at `ddca2b69` explicitly labels the
  proposed docs experimental (`docs/research/agent-loop/tally-replay.md:9,77`).
- **Related probes.** #239 and #240 merged after the cutoff at
  `eb13559f` and `d76f5c0d` respectively. Both require `--experimental` and document experimental
  results. Eight collisions are refused (`research/capture-collisions/matrix.py:89`,
  `research/capture-collisions/README.md:49-57`). Only omitted `saw` seals
  (`research/capture-wire/matrix.py:144`, `research/capture-wire/README.md:39-45`).
- **Contracts M0.** No matching open PR or remote `contracts-m0` ref found.
  `codex/contracts` at `789c2cf2` is the #216 design. It proposes separate
  default-off flags, contradictory requirements and broken caller/body
  controls, and enabled corpus comparison (`docs/F0026-contracts.md:3-10,465-485,501-505`).
  Flag names, disabled behavior, help and executed evidence remain unverified.
- **#238 constrained initialization, `c0f4596b`.** Treat as a correction to
  existing semantics pending review. No flag or off path. Lean verdict
  returns 150 for empty init and documents it (`Main.lean:115-118`,
  `README.md:985` under `formal/Pipeline/`). Excluded and partial-init twins
  expect 150 and 0 (`ci/init_test.py:27-30`). If classified as a new check,
  its default exposure needs resolution before merge.
