# Differential testing to Diffo's standard

Scope: what [Diffo](https://github.com/pae-labs/Diffo) (pae-labs, MIT, commit `3a06876`;
He, Zhao and Chen, "Diffo: Differential Auditing of Formalizations of Code", arXiv 2612.15219)
asks of a differential test, how this repository's differential tests measure up, and the first
target that runs on Diffo itself (`ci/diffo`, workflow `diffo`).

## What Diffo is

Diffo tests an executable Lean model against the program it describes. For a pair of a
function `f` of the original and a Lean definition `m`, it checks the differential property
`obs_f(x) ≈ obs_m(x)` on generated inputs, where `≈` is an explicit comparison policy and an
outcome is a value, a declared error, or a refusal of the input. Neither side is an oracle.
A run without a discrepancy is evidence, not equivalence, unless the domain was exhausted.

The engine (Rust, `diffo-core`) is fixed and language-agnostic: each side is a long-running
worker speaking tagged JSON lines (integers as decimal strings, one encoding per value, so
equality of values is equality of encodings). Everything specific to a project is a target
directory: `diffo.toml` (both sides pinned to full commit hashes, units), `compare.toml`
(exact by default; each declared error per unit), an original-side driver, a Lean adapter and
a generator. The standard Diffo sets, beyond "run both and compare":

| Rule | What it requires |
|---|---|
| D1 Four cells | Acceptance is compared, not filtered: original accepts/Lean rejects and the reverse are discrepancies; both-reject is agreement; precondition and budget exclusions are counted apart, never as agreement |
| D2 Incidents | A crash, hang, malformed answer or undeclared error is an incident: no verdict, never a pass |
| D3 Explicit policy | Exact comparison unless a stated, per-unit deviation says otherwise |
| D4 Harness qualification | Codec round trip; determinism (same input, reversed order, fresh process); upstream examples cited from the original's own tests; real targets (drivers call the unmodified `f`/`m`); share of inputs actually compared; planted errors in the Lean side must be reported |
| D5 Domain | Restrictions declared with their source (`checked`, `documented`, `budget`) and checked; the generator is written from the original alone |
| D6 Inputs | Boundary values first, then seed-reproducible random draws with size-uniform distributions; exhaustive when small |
| D7 Reduction | One shrunk witness per finding class (verdict, outcome kinds, position) |
| D8 Explanation | Reproduce each discrepancy without the harness, decide which side is wrong, and name which of five reasons let the proofs miss it (no theorem; theorem false of the original; proof about another copy; theorem leaves the input out; theorem too weak) |

## Audit of this repository's differential tests (main `3921fb5`)

| Test | Pair | Met | Gaps against Diffo |
|---|---|---|---|
| `elabdiff.py diff` (pipeline) | Lean `elabModel` vs spock's IR, pointwise on states | D2 (crash, timeout fail), D7 n/a, D4 planted errors (`mutants`, expected kills) | D1: models `elabModel` rejects (census) and models the diff answers `rejected` pass silently, with no floor on the accepted share; D4: no determinism check; D8: no record of which theorem a mismatch contradicts |
| `walkdiff.py` (spockir) | engine walks vs Lean `SpockIR` evaluator | D1 floors (`--min-agree`, `--min-models`), D2, D4 planted errors (`--mutants`, `--seeded`) | Only the machine-code backend: no diff of the VM against Lean; `limit`/`unsupported` answers and the models walks refuse are inconclusive without a floor of their own; no determinism check |
| `symdiff.py` (spockir) | symmetric engine walks vs Lean orbit evaluator | floors, planted errors | as walkdiff |
| `rewrite_fuzz.py` (spock fork) | spock vs spock after a meaning-preserving rewrite (metamorphic) | D2, determinism (`FLAKY` re-run), refusals counted (`REFUSED`) | Not Lean-vs-original, so Diffo's engine does not apply; runs only in the spock fork's CI (`spock/.github/` is inert here); no reduction of a finding; no planted-error check of its own sensitivity |
| Spock vs TLC campaign (model-checker-hardening `spock.yml`) | Spock vs TLC through FuzzTLA | D3 (known-defect signatures as declared deviations), pinned commits | Disagreements are reported, not failed on; translator refusals and timeouts drop out with no floor; no planted-error check of the translator and aggregator; not Lean, so the engine does not apply |
| 180 TLC verdict pairs (thread "Run independent oracles in CI") | spock vs recorded TLC answers | in progress | Count refusals and timeouts per cell with a floor; a stale expected answer must fail |
| spock-vs-Lean verdict diff (thread "Diff spock's verdicts against Lean in CI") | `spock check` vs `pipeline verdict` | in progress | Same as elabdiff: count Lean refusals as a cell with a floor, both backends, determinism, planted errors on the Lean side |

The common gaps: (1) refusals by the Lean side are not counted as a cell with a floor;
(2) no test diffs the VM against Lean; (3) no determinism check in fresh processes; (4) no
step records why the proofs missed a discrepancy.

## The `ops` target (implemented)

`ci/diffo/ops` runs on Diffo itself. Units: spock's `+ - * / % < <=` and unary `-` on `Int`.

- Original: `driver.py` writes a one-step model whose state holds the operands, so nothing
  folds at compile time, runs `spock check --json`, and reads the result from the trace. Both
  backends run: machine code, and the VM (`SPOCK_VM=1`).
- Lean: `formal/SpockIR/DiffoOps.lean` evaluates the unmodified `SpockIR.eval` on the
  expression with the operands as locals.
- Generator: the ends of `i64`, zero and its neighbours, `±2^31`, `±2^32`, `±2^62` and their
  neighbours (all pairs first), then bit-length-uniform random operands. One documented
  restriction, `i64` operands, cited to RFD0001.
- Policy: exact; errors are `Overflow` and `DivisionByZero`, named by each driver.
- Qualification (`diffo check-adapter`, every run): codec round trip through spock's state,
  determinism over three passes and a fresh process, two examples cited from spock's engine
  tests, and 11 planted errors in `SpockIR/Eval.lean` (`planted-errors.json`, all must be
  detected). `diffo check-restrictions` finds the cited quote.
- Gate (`gate.py`): every input compared on both sides, no incident or omission, every
  verdict `agree` except the findings in `known.txt`, each of which must still reproduce.

### Finding: `i64::MIN % -1`

Diffo's first run reduced one discrepancy in `rem`, on both backends: spock reports an
integer overflow on `-9223372036854775808 % -1`; the Lean evaluator answers `0`. TypedTLA's
`checked64` mode, which the verdict theorems use, also answers `0` (`Int.tmod` then a range
check), and RFD0001 makes only an out-of-range result an overflow. spock is wrong:
`rt.rs` `arith` uses `checked_rem`, which is `None` for `MIN % -1` although the result is in
range. Fixed in PR 93 (spock gives 0 on every backend); `known.txt` is empty again.
Explanation (D8): no theorem covers the Rust engine; the proofs are about the Lean
evaluator, which is right. Effect: a model reaching this operation gets `error` from spock and
`ok` from the Lean pipeline. Commits: vrai `3921fb5` (spock and Lean both from this tree).

## Not yet done

- Diffo targets for the evaluator's other built-ins (sets, maps, sequences, `slice`,
  `rangeSet`), which need tagged encodings of collections.
- The audit's gaps in the other tests, for the threads that own them.
- A `check_q` that evaluates a theorem's condition per input (Diffo's part 2); today every
  input answers `unchecked`.
