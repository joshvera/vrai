# Experimental verification release checklist

Audit of merges after #212 (`800b5005`) through the requested main snapshot
`caff28afb029ed9370a2e0c3029b7d782eb1180b` on 2026-12-12.
The receiver branch forked from `origin/main` at `e820678ab84490817c1c2cb0f92d60f94db8b0dd`.
References use the requested snapshot unless a revision is given. Rust paths start at
`spock/crates/`, Lean paths at `formal/Pipeline/`.

- [ ] Keep each check opt-in and label help and docs experimental until promotion (`AGENTS.md:23-30`).
- [ ] Link a passing control and a model that fails for the intended reason. Distinguish bad inputs, broken adapters and reporting tests from failing models.
- [ ] Link clean full-corpus CI with the check enabled at the candidate SHA. Account for skips and compare the baseline (`docs/F0026-contracts.md:482-494`).

**Hold promotion.** For every entry below, enabled full-corpus CI is
unverified. No such run was identified in the local evidence. GitHub was
unreachable for live PR links, open status and run results. No CI failure
is inferred. The workflow tree was unchanged from #212 to #237. Even the
full verdict job compares existing modes (`.github/workflows/verdicts.yml:2-11,130-137`).
Test references describe assertions, not fresh run results.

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
  is evaluated (`spock_report/src/diagnostics.rs:1`).

### Lean scope

- **#210 named witness replay.** No experimental switch or product help.
  Only explicit harness invocation runs the matrix (`ci/witness_m0.py:347-351`).
  The M0 design describes standalone use without an experimental label
  (`docs/witness-replay.md:239-252`). The harness accepts a genuine lost-update
  counterexample and rejects a renamed claim (`ci/witness_m0.py:298-317`).
  The theorem concerns accepted reports (`Pipeline/Witness.lean:46-60`).
  Rejection tests mutate evidence. Corpus replay is planned. Resolve the
  scope before release. The missing flag and label are confirmed. Whether
  this internal harness counts as a shipped check remains open.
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

#220 covers an existing binding fix. Its `just replay` takes no experimental
argument (`docs/research/effect-binding/justfile:1-9`). The report records
seven passing focused tests under `just check`. Rust, Surface and discipline
replay remained unverified because `ast_dump`, `surface`, `ir_dump` and
`discipline` were unavailable (`docs/research/effect-binding-regressions.md:8-23,79-111`).
#225 adds ledger tests and fixtures only (`ci/ledger_test.py:80-95`).
Neither adds a verification mode.

## Pending branch snapshots

- **Contracts M0, local `codex/contracts-m0` at `536e5700`.** #216 on main
  is design only (`docs/F0026-contracts.md:3-10`). The branch checks admission
  over 256 bytes with `--experimental-contract-feasibility`. Rust help marks
  it and dependent `--contract-limit` experimental (`spock/src/main.rs:150-156`).
  Surface accepts the same opt-in but omits it from usage
  (`formal/Surface/Main.lean:173-186,196`). The unflagged setting must fail
  with 150. A singleton admits 254, a contradiction fails with 1 after
  exhaustion, and a truncated search returns 20. Lean comparison is optional
  (`spock/tests/contracts.rs:39-61,66-95,137-140`). Experimental docs
  describe the pilot (`docs/F0026-contracts.md:512-545`). Focused recipes
  in `research/contracts` are `just rust`, `just breaking` and `just differential`
  (`research/contracts/justfile:1-11`).

  Independent review found two selector discrepancies at `536e5700`.
  For `counter[Net=Other]`, Lean could report 255 admissions when `Other`
  lacked the required but unused `reset` operation. Rust rejects that handler
  (`formal/Surface/Surface/Check/Contracts.lean:280-293`,
  `formal/Surface/Surface/Effects.lean:17-19`, `spock_types/src/effects/mod.rs:685-723`).
  With `init() -> Self` instead of `init() -> State`, Rust missed the state's
  trait and rejected the expanded selector that Lean accepted
  (`spock_types/src/lib.rs:224-237`, `spock_types/src/lower/traits.rs:257-276`,
  `formal/Surface/Surface/Check/Contracts.lean:231-253`).
  The Contracts M0 return record reports both fixes at `41f4779` and
  44, 34 and 44 passing tests respectively. These results were not rerun
  for this audit. Full-corpus CI remains unverified.

- **#233 replay M1, `25262363`.** Hidden experimental `trace drive --capture DIR`
  and separate `trace experimental-finalize DIR` (`spock/src/trace/drive.rs:84-87,117`,
  `spock/src/trace.rs:85-96`). No opt-in or a successful drive leaves no pending
  capture. Help omits both (`spock/tests/replay.rs:281-290,464-474`). Broken
  flush reproduces exit 14 in batch. Crossed Tally mappings refuse sealing
  with 150 (`spock/tests/replay.rs:197-220,245-273,394-407`). These test
  adapter and package failures. #242 merged as documentation only at
  `e820678a`, labeling both commands experimental
  (`docs/research/agent-loop/tally-replay.md:77,94`). The #233 implementation
  at `25262363` remains outside the ancestry of both the audit target
  `caff28af` and the receiver's merge base `e820678a`.
  The branch also rejects unchecked liveness with 150 before publication
  (`spock/tests/replay.rs:454-461`). Its design describes proposed capture
  (`docs/research/agent-loop/failure-replay.md:3-14`). Check the experimental
  label on implementation instructions before release. The `saw-empty`
  follow-up (`b4b2dbb3`) changes the same gated path, testing empty versus
  omitted observations (`spock/tests/replay.rs:294-301`).
- **#238 constrained initialization, `c0f4596b`.** Treat as a correction to
  existing semantics pending review. No flag or off path. Lean verdict
  returns 150 for empty init and documents it (`Main.lean:115-118`,
  `README.md:985` under `formal/Pipeline/`). Excluded and partial-init twins
  expect 150 and 0 (`ci/init_test.py:27-30`). If classified as a new check,
  its default exposure needs resolution before merge.
- **Stream delivery fix, `4b7d5c1a`.** Existing stream I/O now fails closed
  without a new flag, help or docs. Closing the reader must yield 150 for
  three reply kinds (`spock/src/trace/session.rs:145-166`,
  `spock/tests/trace_drive.rs:245-274`). This exercises delivery failure.

## Later main merges and pending research

Paths start at `research/`. Each script below requires `--experimental`
in its argument parser, so omission stops before the probe. Each README
describes an experiment. These test traces or tooling, with no new default
model check. The first two landed after the cutoff. The rest are pending.

| Revision and directory | Gate in help | Evidence in README.md |
| --- | --- | --- |
| #239 `eb13559f` capture-collisions | `matrix.py:13-14,89` | All eight original capture runs were rejected across three collision pairs and one distinguishing control pair (`../replay-collisions/collisions.py:90-94`, `README.md:49-58`). |
| #240 `d76f5c0d` capture-wire | `matrix.py:144` | Only omitted saw seals (`README.md:1,39-45`). |
| `7f73a7b2` replay-corruption | `fixtures.py:97`, `capture.py:79` | Four corruptions preserve batch failure, truncation passes (`README.md:3-7,31-47`). |
| `819b8a41` capture-id-loss | `probe.py:106` | Closed reader leaves a sealed package despite exit 101 (`README.md:3,34-39`). |
| `504d2b74` tally-witnesses | `witnesses.py:184-187` | Two divergences at row 17 and a clean twin (`README.md:1,20-25`). |
| `ca079187` walk-guard-fixtures | `observe.py:61-62` | Distinct guard failures share an ID (`README.md:1,18-24`). |
| `d9c13aa5` walk-s60 | `s60.py:253-256` | Six clean generation cases only (`README.md:1-7`). |
