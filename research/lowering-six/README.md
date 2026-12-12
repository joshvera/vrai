# Experimental lowering fixtures for F0020 and #249

The corrected translation inventory has **six models and eight action pairs**
where the spike comparison matches and the proved comparison rejects. The
eight pairs comprise five `init` and three `next` actions. Both parts fail
in each keyed-log model. In the full inventory of 264 models, 188 pass the
proved check, 68 are refused by the proved lift and eight lift and fail the
proved comparison. The two other comparison failures are the structural
`next` differences in `bosco/four` and `sliding_puzzles/klotski`.

The implementation base is `64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab`.
The read-only inventory is `e6ce6c7faeff014f02c2628b48d97bfe4528c58a`.
The inventory's verified Lean artifacts were built from
`8fa28feb63178f2a4ad68dd500343afe10a7ba20`. The Lean diff from that revision
to the implementation base is limited to the Surface contracts executable
and its contracts module. Neither is imported by the lowering pipeline.
The lowering comparison sources also match the authoring worktree's starting
head, `4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa`. The Rust exporters build
from the exact implementation base and their selected outputs match the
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
| `keyed_log/mem:init` | `let init.h = init.__l998` after constructing an empty sequence. The lift uses `0.l0` in the map body. | `[([], false)]` → `[([1], false)]` |
| `keyed_log/mem:next` | Under choice of `next.k`, `let State::write.k = next.k` supplies the branch's key. Its lifted counterpart is the left alias `let 1.p1 = 0.l1`. | `[1]` → `[2]` |
| `keyed_log/tail:init` | The same `init.h` alias around the integer constructor. The lift uses `0.l0` in the map body. | `[(0, false)]` → `[(1, false)]` |
| `keyed_log/tail:next` | The same `State::write.k` alias under the key choice. The write branch also has `let State::write.h = State::write.__l989`. | `[1]` → `[2]` |
| `two_counters/m:init` | `let init.left = init.__l998` after the first constructor. The lift returns `0.l0` directly. | `[(0, false)]` → `[(1, false)]` |
| `bcast_byz/no_bcast:init` | `let init_no_bcast.s = init_no_bcast.__l998` before the universal guard and the return. The lift uses `0.l0` directly in both. | `[0]` → `[]` |
| `bcast_folklore/four:next` | The chain `State::receive.p = State::step.p = next.p` under process choice aligns with the left aliases rooted at `0.l1`. Another right alias is `State::step.s` for the state returned by receive. | `[(0, 0)]` → `[(0, 1)]` |

The reductions keep the alias and a use under its original kind of binder.
The constructor cases project one field. The keyed next cases share a
singleton choice and one write branch. The Byzantine broadcast init keeps
the guard and return while reducing the state to an integer. The folklore
broadcast next keeps a singleton process choice and one use of the receive
parameter. The reduced pairs are closed actions in `elabCfg`; the original
next comparisons supply `self` as a defined variable.

For each original pair, `partA` accepts the actual spike lift and also
accepts the proved-lift pair. `aeqA` rejects the raw pair. Applying only
`Spike.renA` on the right makes `aeqA` accept in all eight cases. Applying it
only on the left leaves all eight rejections. `renA` performs binder
renaming and variable-alias elimination, including in expressions. This
probe never runs the spike's folding pass. The table marks a right-hand
action alias in each original, and the reductions isolate that form.
For example, both full folklore guards also contain an expression alias in
the subset predicate. The reduction needs only the action alias under the
process choice.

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
aliases and use the original eight pairs to measure the reach of that rule.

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
semantic preservation goal in [#249](https://github.com/joshvera/vrai/issues/249).

## Reproduce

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
same Lean toolchain. Both recipes set `GIT_NO_REPLACE_OBJECTS=1` and
`PYTHONOPTIMIZE=2`. The fixture gate checks boolean types, unique IDs and
coverage of all eight extracted parts.

[inputs.json](inputs.json) records SHA-256 digests for the inventory, each
graph line and IR file, the Lean and pipeline binaries, their checked Lean
runtime libraries and the Lean cache manifest. The cache manifest consists
of sorted paths relative to `formal`, with each compiled module or library's
SHA-256. The recipes log SHA-256 and versions for the invoked tools and local
Rust exporters. Replay compares the regenerated `D/pairs.jsonl` to the
checked-in extraction and records the fixture rows in `D/fixtures.jsonl`.

## Local evidence

`D` was `/private/tmp/lowering-six.4X7KQCDR`. Tool versions were Python
3.14.7, just 1.50.0, Git 2.54.0, Cargo and rustc 1.97.1, and Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, arm64 Darwin). The logs record
the executable SHA-256 digests. The Git revision identifiers use Git SHA-1.

| Recipe | Exit | Log under `D` |
|---|---:|---|
| `just prepare D`, fresh Rust target | 0 | `prepare.log` |
| `just experimental-replay D CACHE`, fresh exports | 0 | `green.log` |
| `just experimental-replay D/red-input CACHE`, fixture seeds | 1 | `red-final.log` |
| `just experimental-replay D/route-red-input CACHE`, whole-model seed | 1 | `route-red.log` |

The two red checkouts were separate Git checkouts at the exact
implementation base. The base has no recipe of its own. The fixture seed
ran the replay implementation with each inequivalent control in the
positive comparison, the left action in each control comparison, and a
defined literal in the undefined-alias boundary test. The actual Lean
comparison and evaluator produced the failed fields recorded below. The
whole-model seed supplied the pinned `bosco/four` graph entry and IR to
the real CLI where the recipe expected `bcast_folklore/four`.

Selected output from the fresh and seeded runs follows.

```text
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 6m 16s
pinned exports graphs=7 ir=8
just prepare exit=0
inventory models=264 proved=188 refusals=68 compared=8 normalisation_models=6 structural_models=2 init=5 next=3
pipeline examples/effects/keyed_log.spock mem exit=0 spike=true proved=false parts=init,next
pipeline specs/bcast_folklore.spock four exit=0 spike=true proved=false parts=next
pipeline specs/bosco.spock four exit=1 spike=false proved=false parts=next
pipeline specs/sliding_puzzles.spock klotski exit=1 spike=false proved=false parts=next
fixture {"controlProved": false, "controlSpike": false, "id": "init_order/m:init", "proved": false, "rightRenamed": true, "spike": true, "witness": true}
fixtures=8 inequivalent_controls=8 undefined_alias_controls=1 optimize=2
just experimental-replay exit=0
fixture {"controlProved": true, "controlSpike": true, "id": "init_order/m:init", "proved": false, "rightRenamed": false, "spike": false, "witness": false}
fixture {"id": "undefined_alias", "proved": false, "spike": false, "witness": false}
seeded just experimental-replay exit=1
specs/bcast_folklore.spock four pipeline exit: observed 1, expected 0
substituted whole-model just experimental-replay exit=1
```

## Shortcuts

- The Lean build slot was reserved for contracts-all-proof. This replay
  used SHA-256-pinned Lean artifacts and freshly built Rust exporters. It
  leaves the rebuild from the lane head, full proof build, axiom audit and
  fresh 264-model sweep unrun. A serialized Lean build and corpus run would
  verify those paths. The inventory reconciliation accounts for all 264
  rows and the local CLI replay covers the eight diagnosed models.
- Independent Sol review against the [review guide](../../docs/review/review-guide.md)
  is pending. GitHub DNS and the shared Git index were unavailable. The
  bundle is rooted at the exact implementation base for the reviewer.
