# Experimental lowering fixtures for F0020 and #249

The historical translation inventory has **six models and eight action pairs**
where the spike comparison matches and the proved comparison rejects. The
eight pairs comprise five `init` and three `next` actions. Both parts fail
in each keyed-log model. In the full inventory of 264 models, 188 pass the
proved check, 68 are refused by the proved lift and eight lift and fail the
proved comparison. The two other comparison failures are the structural
`next` differences in `bosco/four` and `sliding_puzzles/klotski`.

The integration base is `4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa`.
Review #24 examined `ca95ba67fe783e51610bedd2f2626a9914153cfb`.
The read-only inventory is `e6ce6c7faeff014f02c2628b48d97bfe4528c58a`.
The inventory's verified Lean artifacts were built from
`8fa28feb63178f2a4ad68dd500343afe10a7ba20`. The Lean diff from that revision
to the integration base is limited to `Surface/Main.lean` and the two
Surface contract modules `Contracts.lean` and `ContractEnumeration.lean`.
The lowering pipeline imports none of those modules. The Rust exporters
build from the integration base and their selected outputs match the
corrected inventory capture byte for byte.

## Failing pairs and reductions

[pairs.jsonl](pairs.jsonl) gives the full actions from the real model inputs
in the lowering printer's syntax. Each row has the proved lift (`left`),
the translator (`right`) and the spike lift (`spikeLifted`). The last
two columns below identify the originating alias and the observed candidates
in the [minimized typed fixture and its control](Fixtures.lean).

| Model and part | Alias in the translated action and the corresponding lifted use | Fixture candidates → control candidates |
|---|---|---|
| `init_order/m:init` | `let init.b = init.__l996` before returning the `left` field. The lift returns `0.l1` directly. | `[(0, false)]` → `[(1, false)]` |
| `keyed_log/mem:init` | `let init.h = init.__l998` after constructing an empty sequence. The lift uses `0.l0` in the map body. | `[{0 ↦ []}]` → `[{0 ↦ [1]}]` |
| `keyed_log/mem:next` | Under choice of `next.k`, `let State::write.k = next.k` supplies the branch's key. Its lifted counterpart is the left alias `let 1.p1 = 0.l1`. | `[1]` → `[2]` |
| `keyed_log/tail:init` | The same `init.h` alias around the integer constructor. The lift uses `0.l0` in the map body. | `[{0 ↦ 0}]` → `[{0 ↦ 1}]` |
| `keyed_log/tail:next` | The same `State::write.k` alias under the key choice. The write branch also has `let State::write.h = State::write.__l989`. | `[1]` → `[2]` |
| `two_counters/m:init` | `let init.left = init.__l998` after the first constructor. The lift returns `0.l0` directly. | `[(0, false)]` → `[(1, false)]` |
| `bcast_byz/no_bcast:init` | `let init_no_bcast.s = init_no_bcast.__l998` before the universal guard and the return. The lift uses `0.l0` directly in both. | `[0]` → `[]` |
| `bcast_folklore/four:next` | The chain `State::receive.p = State::step.p = next.p` under process choice aligns with the left aliases rooted at `0.l1`. Another right alias is `State::step.s` for the state returned by receive. | `[(0, 0)]` → `[(0, 1)]` |

The init-order and two-counter reductions project the first returned
field, replace the rest of the state by `false`, and keep the alias to
the constructor. The keyed init reductions project the history map,
shrink its domain to one key, and keep the use of `init.h` under the map
binder. For keyed next, keep the process of choosing a key and the write
branch's use of `State::write.k`. Replace the state read and update with
the value `key + 1`. In Byzantine broadcast init, specialize the
universal guard to one process and replace the status lookup and return
with a scalar. The guard body and return both still use the state alias.
In folklore next, shrink the process and message choices to singletons
and project the receive branch. Keep the action alias of the selected
process and the subset guard's expression alias over the selected
messages. The process alias occurs in the universal guard's domain and
in the returned pair. Each resulting pair is a closed action in
`elabCfg`. The original next comparisons supply `self` as a defined
variable.

For each original pair, `partA` accepts the actual spike lift and also
accepts the proved-lift pair. `aeqA` rejects the raw pair. The historical
`Spike.renA` probe accepts all eight when applied to the right or both
sides, and leaves all eight rejected when applied only to the left.
It combines binder renaming with action and expression alias elimination.

The new probe compares the original left action against two versions of
the full right action. Both freshen data binders to avoid capture. The
alpha-only version preserves the original right action up to
`Tr.alphaEqA`. The second also substitutes away action lets whose
right-hand side is a variable in scope. It retains every expression
let and performs no folding. For all eight original pairs, the
alpha-only comparison still rejects and the action-alias-only
comparison accepts. In folklore next, the typed count of subset guards
with the expression alias stays at one. The same separation holds in the
reduced fixtures. These observations isolate a shared rule for both init
constructor aliases and next action parameter or intermediate aliases.

Each reduced pair gives `spike=true`, `proved=false` and identical candidate
lists with error bit false in `evalActionM`. Each nearby control gives
`spike=false`, `proved=false` and the different candidates shown, with error
bit false. The extra undefined-alias boundary case compares `ret 0` with
`let unused = missing; ret 0` in the empty environment. The spike accepts
and the proved comparator rejects. The evaluator produces `([0], false)`
and `([], true)`, respectively.

## First theorem

Prove sound elimination of a **right-hand action alias of a defined
variable**. For a capture-avoiding variable substitution `a[x ↦ z]` and
`ρ z = some v`, show for every `Cfg` that
`evalActionM c ρ (let x = z; a) = evalActionM c ρ (a[x ↦ z])`.
The equality must include the ordered candidate list and error bit.
A relational implementation can use the same law with a right-alias
environment entry that respects shadowing. Begin with action-position
aliases because the research probe flips eight of eight original comparisons on
that rule. How many a proved implementation can accept depends on its
scoping and definedness premises.

[AEq.lean](../../formal/Pipeline/Pipeline/Lowering/AEq.lean) already proves
the left case through `Agree.left` and the alias branch of `aeqA_sound`.
`Agree.both` handles paired binders, `oneOf_congr` passes body equality
through a choice, and `ceq_sound` discharges existing equal closed
domains and literals. [SymEval.lean](../../formal/Pipeline/Pipeline/SymEval.lean)
has `evalActionM_letAct`, which exposes the source lookup and environment
extension. [FreeVars.lean](../../formal/Pipeline/Pipeline/FreeVars.lean)
provides `Action.ind`, `agree_extend`, `evalAction_congr` and `eval_congr`
for the free-variable argument under binders. The new work is a
capture-avoiding substitution lemma or the corresponding right-side
agreement lemma. A blanket import of the spike's renaming would fail the
undefined-source control.

[F0020](../../docs/F0020-lowering-validation.md) proves
`checkLowering_sound` given a passing proved check and `IRSafe`.
This lane exercises binaries and reduced evaluator cases. It adds no
theorem and establishes neither safety for these six models nor the general
semantic preservation goal in [#249](https://github.com/vrai-lang/vrai/issues/249).

## Hosted regeneration

Run [Experimental lowering fixtures](../../.github/workflows/lowering-fixtures.yml)
on GitHub. It also runs on lane and main pushes touching the fixture code or
data, corrected inventory, shared build actions, Pipeline toolchain, CLI entry
point, translator context and expressions, or lowering modules. Each job starts without Lake products and runs the
full Pipeline build, including `Pipeline.Proofs.Big`, the axiom audit, generated
proof checks and executable. The `experimental-fresh` recipe uses that build's
Lake environment. Both jobs rebuild the Rust exporters and 153 source graphs
from the integration base above. [inputs.json](inputs.json) pins the SHA-256
of the manifest of both exporter streams and all 264 IR files.

- `pinned` reproduces the historical comparisons with Lean 4.36. It checks the
  regenerated `expected.json` as typed JSON, allowing only the three duration
  fields to vary, and `pairs.jsonl` byte for byte.
- `current` runs the branch's Pipeline on the same bytes. Since `23ea2065`,
  the proved whole-model comparison must accept exactly the six additional
  alias models (194 passes). The [rerun](https://github.com/vrai-lang/vrai/actions/runs/49933894901)
  caught changed translator names. [fresh.py](fresh.py) updates the
  expected right-hand terms for lexical temporary slots (#361), hygienic
  lets, subset variables, call receivers and map choices (#440), and
  resolved trait names. For `sliding_puzzles/klotski`, both routes still report a
  structural difference in `next`. Each nested tuple now has its own slot.
  The first difference moves to the projection for `v5`, so the current
  profile pins the two shifted diagnostic windows.
  The observations still have to match byte for byte, including
  the original lifts, raw `aeqA` probes, and every use of each binder.
  Reduced fixtures and controls must stay identical. The artifact calls this inventory
  `current.json` to keep it separate from the historical baseline.

Both sweeps check model identities, exits and both routes against the
[corrected inventory](../translation-gaps/inventory.jsonl), including refusal
reasons and ordered differences. See the `lowering-pinned` and
`lowering-current` artifacts for tool hashes, measured timings, census and
per-model evidence. The nightly Pipeline workflow separately covers the
moving corpus.

### Pinned evidence for [#285](https://github.com/vrai-lang/vrai/issues/285)

The [pinned job](https://github.com/vrai-lang/vrai/actions/runs/49919180939/job/153852910209)
at driver `0bbe3374e5e37ff74749330fdb7a106407f88b35` built
`4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa` on Linux x86-64. Build, audit
(533 listed results and 53 non-vacuity theorems), generation checks and
sweep exited 0. All 264 models matched their historical dispositions.
The exploratory route returned 233 matches (exit 0), seven differences
(exit 1) and 24 lift refusals (exit 3). The proved route returned 188 passes,
68 lift refusals and eight comparison failures. The separate current job
in that first run exposed the Lean 4.37 `Expr` ambiguity in the fixture
driver. The [rerun](https://github.com/vrai-lang/vrai/actions/runs/49933894901)
at `146a9bb5cc3f9b887901811c80e9bf4408cd4bce` uses explicit `TypedTLA.Expr`
annotations and checks the full export manifest against the first run.

The pinned job recorded these binary hashes.

| Tool | SHA-256 |
|---|---|
| `lean` | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| `pipeline` | `f6abef984c8cc2333b2b0ac2ecd6f3e7af09c19680278a1d86dd482533dfc81f` |
| `rustc` | `d3a664c970a9fd8361b64194861bebc1ae37b9054e5ee3400dc1c9e691797eea` |
| `cargo` | `828980723df339d62434390e9fb8ef8831036583343ae2316b7ab5646b5c1953` |
| `ast_dump` | `1783e76a6791666c11df8a4fca48dc55fd05738f4b174fd2220382343507a39c` |
| `ir_dump` | `283617ff3c9a104eb977b5829bfbe4bb59745403be8eae82819acdfe6073ec79` |

## Historical cached replay

Run the directory-local `prepare D` and then `experimental-replay D CACHE`
recipes. Use a fresh private directory `D` under `/private/tmp`. `CACHE` is
the verified inventory checkout's `formal` directory, in this run
`/private/tmp/gapfix.0yGAC4ej/base/formal`. The first recipe archives the
implementation base and uses `cargo +1.97` with `D/target`. The second
verifies and reads the cached Lean artifacts, then runs the real
`pipeline lowercheck`, the extractor, and the reduced fixtures.
`prepare` and replay both require the pinned inventory commit in the
repository's Git object store.
`LOWERING_LEAN` may point to the pinned executable in another copy of the
same Lean toolchain. The recipes set `GIT_NO_REPLACE_OBJECTS=1` and
`PYTHONOPTIMIZE=2`. The replay matches every comparison and fixture row
against [expected.json](expected.json) and every extracted action against
[pairs.jsonl](pairs.jsonl). It checks the full row sequence, exact keys and
typed values at every depth, including both routes' exact diagnostic text.
The three `@elapsed-ms` entries in each comparison require nonnegative
integers and preserve the measured durations in the report. The shared
JSON decoder rejects duplicate keys before it constructs any object.
The replay matches the actual CLI arguments to the requested entry, model,
graph file and IR file before accepting a result. When replay succeeds,
`D/whole-models.jsonl` binds each verdict to that argument list and the
SHA-256 digests of the graph file, selected graph row and IR file.

[inputs.json](inputs.json) records SHA-256 digests for the inventory, each
graph line and IR file, the Lean and pipeline binaries, their checked Lean
runtime libraries and the Lean cache manifest. The cache manifest consists
of sorted paths relative to `formal`, with each compiled module or library's
SHA-256. The recipes log SHA-256 and versions for the invoked tools and local
Rust exporters. Replay compares the regenerated `D/pairs.jsonl` to the
checked-in extraction and records the fixture rows in `D/fixtures.jsonl`.
The replay validates and UTF-8 encodes all three JSONL outputs in memory
before staging any of them. Each report is written to a temporary file
in its destination directory and renamed atomically. The whole-model
report is published last.

## Local evidence

`D` was `/private/tmp/lowering-six-r1.qMNQ9eXd`. Tool versions were Python
3.14.7, just 1.50.0, Git 2.54.0, Cargo and rustc 1.97.1, and Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, arm64 Darwin). Logs record
executable SHA-256 digests. Git revision identifiers use Git SHA-1.

| Recipe | Expected exit | Log under `D` |
|---|---:|---|
| `just prepare D`, fresh Rust target | 0 | `prepare.log` |
| `just experimental-replay D CACHE`, clean run from the committed review fix | 0 | `green.log` |
| `just experimental-replay D/red-parts-zero CACHE parts-zero` | 1 | `red-parts-zero.log` |
| `just experimental-replay D/red-swap-model CACHE swap-model` | 1 | `red-swap-model.log` |
| `just experimental-replay D/red-probe-alpha-only CACHE probe-alpha-only` | 1 | `red-probe-alpha-only.log` |
| `just experimental-replay D/red-probe-drop-expression CACHE probe-drop-expression` | 1 | `red-probe-drop-expression.log` |
| `just experimental-replay D/red-fixture CACHE fixture` | 1 | `red-fixture.log` |

Each red recipe runs in `D/red-checkout`, a detached Git checkout of
`4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa`. That base has no copy of the
recipe, so the red checkout has an overlay of the proposed research
files. Each seed uses a separate copy of the pinned generated inputs
under `D`. Both whole-model seeds execute the real CLI. `parts-zero`
replaces just the decoded part count for `init_order/m`. `swap-model`
directs its whole-model call to the pinned `two_counters/m` entry and IR.
The two probe seeds run the same extractor with alias elimination disabled
for `init_order/m:init`, or with the older combined transform in
`bcast_folklore/four:next`. The fixture seed uses the inequivalent action
as the positive, the left action as the control and a defined literal
instead of the undefined variable in the boundary test.

### Review #26

The round 2 base is `a852c66d020ce642dfb983aa6b00dc496a55d72c`. Its detached
checkout adds only the seed injections for the baseline runs. All seeds
execute the real `init_order/m` comparison before mutating its decoded
response.

| Seed | Mutation |
|---|---|
| `diffs-object` | Set the empty spike array to `{}`. |
| `diffs-string` | Set the empty spike array to `""`. |
| `diff-item` | Replace the first proved difference object with `[]`. |
| `proved-refused` | Add `proved.refused: "init"` beside the proved differences. |

For the round 2 logs, `D` is `/private/tmp/lowering-six-r2.ciUeQa7m`.
The baseline runs use `just experimental-replay D/base-SEED CACHE SEED`,
and the repaired runs use `just experimental-replay D/head-SEED CACHE SEED`.
The clean command at the committed head is
`just experimental-replay D/clean CACHE`. These runs reuse the pinned
exports from round 1.

### Review #28

The round 3 base is `5de0e6a924d33470bcd66af20df6f4419b17df06`. The base
checkout overlays only seed injections. The `reply-lift`,
`reply-rejected` and `reply-unknown` seeds add a single top-level field
to the real `init_order/m` response. Other seeds exercise the proved
object, a difference object, the timing fields and a duplicate
`proved` key that would hide a refusal.

For these runs `D` is `/private/tmp/lowering-six-r3.XdUk0YQp`. Run
`just experimental-replay D/base-SEED CACHE SEED` on the seeded base and
`just experimental-replay D/head-SEED CACHE SEED` on the fix.
The clean run at the committed head uses
`just experimental-replay D/clean CACHE`. All three use pinned exports.

### Review #31

The round 4 base is `57d6d81c739a47b4d8a8bdc594c0301d339a2e21`.
The `diagnostic-surrogate` seed changes only the first spike diagnostic
of the real `bosco/four` exit-1 response to a lone surrogate. The
`publish-first-row` seed fails the whole-model write after writing the
first serialized row. The seeded base writes to the final path. The
repaired writer stages the row in a sibling temporary file and cleans
it up on failure.

Logs and the exact-base seed patch are under
`D=/private/tmp/lowering-six-r4.c5Rru0MO`. Run
`just experimental-replay D/base-SEED CACHE SEED` in the detached base
checkout with the seed patch, and
`just experimental-replay D/head-SEED CACHE SEED` at the committed fix.
The clean command at the fix is `just experimental-replay D/clean CACHE`.
These runs reuse the pinned exports and Lean artifacts.

### Review #33

The round 5 base is `81ef3c7f70d29db9dba7aac0e3069656fc9f1198`. The
`fixture-duplicate-key` seed replaces the first `"spike":true` in the
real Lean fixture output with `"spike":false,"spike":true`.
The seeded base published nine fixtures and eight whole-model rows.
The fixed replay rejects the duplicate during decoding, before report
staging.

Logs and the exact-base seed patch are under
`D=/private/tmp/lowering-six-r5.LBbQ5Djx`. The detached base runs
`just experimental-replay D/red CACHE fixture-duplicate-key`. The fix
runs `just experimental-replay D/head-duplicate CACHE fixture-duplicate-key`
and `just experimental-replay D/clean CACHE`. These use pinned exports and
Lean artifacts.

`just experimental-mutations` exercises the shared decoder and inventory
matcher. It first accepts a clean stream for each group. It then rejects
1,523 mutants of 25 expected rows, including missing or repeated rows,
missing, unknown or repeated keys, wrong types, changed values, flipped flags, and swapped
`init` and `next` enum values. The duration mutations use negative integers
and wrong types because valid durations vary across runs.

[PR #290](https://github.com/vrai-lang/vrai/pull/290) records the independent
review of the historical replay after rounds #24, #26, #28, #31 and #33.
