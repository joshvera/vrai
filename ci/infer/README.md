# `ci/infer`: L0 of `spock prove --infer`

L0 is the measurement that L1 (safety inference with a solver-free learner) is built and judged
against. It commits the corpus table, the lists that L1's exits read, the learner spike's baseline
rerun on this commit's binary, and the inputs of two L1 gates. Nothing here is part of `--infer`,
and nothing here changes the engine or the prover. The plan is outside the repository
(`plan.md` §3.3 and `l1-build.md` §8 of the unbounded-liveness research folder).

Measured on `spock 0.15.0 (42ee7b6)` (this branch's base, `main`), z3 5.5.0, one Linux container
with 4 cores. z3 5.3.3 was not available and was not run.

## Files

| file | what | made by |
|---|---|---|
| `corpus.tsv` | one row per model of `spock/specs` (columns below) | `corpus.py table` |
| `U.tsv` | list U: one row per model and integer constant its block binds, that binding removed | `corpus.py lift` |
| `R.tsv`, `E.tsv` | the prove-candidates (a failed proof with an unreachable CTI), split by an explicit check: violated, or safety holds | `lists.py` |
| `UA.tsv`, `UB.tsv`, `UR.tsv`, `U_controls.tsv` | list U by class and outcome: data-parametric targets, process-count targets, false for an admitted value, proved as they are | `lists.py` |
| `H.tsv`, `DI.tsv`, `PC.tsv` | the hand-written families, declared-`inductive` models and process-count probes, with the outcomes `l1-build.md` §8 requires | `lists.py` |
| `V.tsv` | list V of `liveness-and-lean.md` §9 (L2's corpus exit) | `lists.py` |
| `models/` | the hand-written models of H, DI and PC, and the NV0 probes `c2`, `nv_some`, `epr_empty`, `epr_guard` | copied from the spikes |
| `sf_baseline/` | the spike's 34 certificates (`certs/`), its list runs on PR 63 (`res/`), and rev 12's runs of the 34 certificate rows with their round obligations (`rounds_rev12.jsonl`; exit 16 (b)) | copied from the spikes |
| `l0_rerun/` | the learner spike (`sf13.py`) on this binary: H twice and all of E, its patch, and `compare.tsv` beside the baseline | `compare.py` |
| `engine_hot.txt` | the functions of the engine's level loop and what they call, which the visitor's hunks must avoid (`l1-build.md` §7 leg 1) | `engine_hot.py` |
| `repin.tsv` | every `file.rs:N` citation of the plan, from `dc4667b` (the commit the plan read) to this commit | `repin.py` |

## Columns of `corpus.tsv`

Identity: `file`, `model`; `model_hash` (the file outside model blocks plus the model's chain of
blocks, comments and names normalised: equal hashes are one model) and `checked_hash` (the same
without the settings `spock prove` does not read). `expect`.

Shape, from the IR (`spock check --ir-json`): `unbound` (the front end's message when a constant
or type is unbound), `int_consts` (the integer constants the block binds: the variants of U),
`constraints`, `fields` (the state type's fields and types), `state_local` (the state type is
declared in the file, not in a used module: `foreign_state_type` otherwise), `symmetry`, `view`,
`invariants`, `step_properties`, `deadlock`, `class` (`bound` for every corpus model; the class of
each constant is in `U.tsv`).

Today's proof, `spock prove --json --no-cache --workers 1 --timeout 5`: `prove` (`outcome.kind`),
`prove_detail`, `prove_exit` (graded), `encodable` (no when the encoder refuses the model),
`unchecked`, `failing_kinds` and `failing` (the obligations that fail before inference: what a
certificate would close), `cti` (the triage of each failure: `reachable`, `unreachable`, or `none`
where the JSON carries no triage, as for well-definedness failures). `candidate` is a failed proof
whose failures triage does not all find reachable. For every failed proof, `explicit`,
`explicit_name`, `trace` and `distinct` are explicit `spock check` (every corpus model binds every
constant, so the check is exact).

NV0 (`l1-build.md` §4), emulated as the spikes did: `nv0_case` and `nv0` from the encoder's own
`init` scripts (a stand-in solver prints them, z3 answers the case's query); `nv0_syntactic` is
the rule `init_trivially_nonempty` evaluated on the IR (`holds` or why not). The rule must never
say `holds` where the query says `fails`.

List V: `temporal` (properties, refinements excluded), `goals` (each one's shape as the ranking
lowering reads it, `/k` for `k` binders), `goal_state`, `fairness`, `fair_rule_a` (every fairness
condition is `next` or an action `next` binds, with no binders: rule A; VC 5 itself runs only on a
model with rankings), `refines`, `rankings` and `agree` (from the proof, where the model has
rankings), `in_v`.

## The class of a lifted constant: the IR test

`corpus.py lift` takes the IR of the model at two values of the constant. A constant is
process-count when a range type whose bound depends on it (directly or through a computed
constant) is the key type of a map or a set, or the domain of a binder (`Domain::Type`); it is
data-parametric otherwise. A binder over a set expression computed from the constant
(`any x in 0..=c`, `all i in 1..=c`) is not a range type and does not count; `why` notes it. This
is `l1-build.md` §8 exit 8's test; the spikes' class was a syntactic first pass.

## Reproduce

```sh
S=spock/target/release/spock
python3 ci/infer/corpus.py table $S spock/specs ci/infer/corpus.tsv --jobs 4
python3 ci/infer/corpus.py lift  $S spock/specs /tmp/lift ci/infer/U.tsv --jobs 4
python3 ci/infer/lists.py $S ci/infer --baseline ci/infer/sf_baseline --spike ci/infer/l0_rerun/H.jsonl ci/infer/l0_rerun/E.jsonl
python3 ci/infer/engine_hot.py spock/crates/spock_engine/src > ci/infer/engine_hot.txt
python3 ci/infer/repin.py dc4667b HEAD PLAN/l1-build.md PLAN/plan.md PLAN/liveness-and-lean.md > ci/infer/repin.tsv
```

`corpus.py` needs `z3` on `PATH` and takes about 15 minutes per subcommand on 4 cores. The
learner spike is not in the repository; `l0_rerun/README` says how it was run.
