# Effect binding after #101

Codex · fx-capture · `codex/fx-capture` · origin/main
`d5b41c046f5762341f79e4e1f9d84e6c4c6ffb32` (#196). Research handoff for
`effects70` and `fx-source`. Paths below are relative to the repository,
with Rust references under `spock/crates/spock_types/` and Lean under `formal/`.

## What failed

[PR #101](https://github.com/joshvera/vrai/pull/101) reports that beside
trait Net, handler Bag and carrier State, spelling the T in `Cell<T> { v: T }`
as Net, Bag or State caused false Rust refusals about interface position,
a handler or a carrier respectively. It also reports Lean substituting Bag
for the bound Net. These are historical reports. No old binary was run here.

`git rev-parse 0e1b1d6^` identifies parent `ce766f5`. At that revision
`src/effects/traits.rs:27-34` goes straight to a textual map and
`Surface/Surface/Effects.lean:206-220` applies the model binding after lift.
The fix in `0e1b1d6` freshens colliding parameters within their own item
before substitution. A source identifier cannot spell the internal `Net'`.
See `docs/F0014-effects-and-certificates.md:100-102`, `src/effects/traits.rs:18-34`
and `src/effects/hygiene.rs:21-45,64-115`. The current Lean mirror protects
both lift and resolution of already lifted input
(`Surface/Surface/Effects.lean:218-244,308-323`).

## Regression matrix

All cells are **expectations from source inspection**, pending binary runs.
Each positive row compares its own base.spock to as_NAME.spock. The three
local renames share one base. Rust means loading model m with bound constants.
Lean means Surface.Check.checkModel on the parser tree, independent of discipline.
A candidate transfer still needs a driver proof.

| Case and bound rename | Rust | Lean source | Emitted IR discipline | Handler transfer |
|---|---|---|---|---|
| local Cell T → Net, Bag, State | accept all | accept all | expect marked send and WT + committed with reads | candidate |
| imported Cell T → Net beside wire::Net | accept | outside, reject any wire::Net | no op marks on main, layout fails | unavailable via this IR |
| generic trait Net T → Bag in send argument | accept at `Net<Bool>` | outside, reject `any Net<Bool>` | no op marks on main, layout fails | unavailable via this IR |
| keyed Cell T → Net beside `Map<Key, any Net>` | accept | accept | expect marked send at k and same-key update, WT + committed with reads | keyed candidate |
| local/captured.spock, bound use replaced by Bag | must reject handler field | expect rejection at Bool vs Bag | no accepted Rust IR | none |
| local/free.spock, free Net in `Cell<T>` | must reject second carrier | expect rejection after substitution at Bool vs Bag | no accepted Rust IR | none |

The negative witnesses separate two faults. In captured.spock the binder
still says Net but the field now says Bag. In free.spock changing just the
binder to Net would capture a free name and hide the error. R16 must decline
that edit. In contrast, local/as_Net.spock is a valid rename of local/base.spock.
Both instantiate v at Bool, initialize it to true and send true to a Bag
initially holding false. The keyed step changes key 0 and leaves key 1 false.
A parser error or a missing module is never a successful negative test.

## Acceptance criteria for the two workstreams

* **effects70** — Compare the entire lowered Program per pair at a stable
  input path, zeroing only span lo/hi as in `tests/hygiene.rs:70-109`.
  Preserve the free pin, receiver, field, op argument and result, and key.
  Check the two negative diagnostics against `src/effects/mod.rs:436-455`.
  Imported and generic traits bypass local lift. See `tests/traits.rs:410-454`,
  `tests/generics.rs:187-226`, `src/lower/generics.rs:388-405` and
  `src/lower.rs:263-281`. [#70](https://github.com/joshvera/vrai/pull/70)
  proposes marking them too. On that branch require both twins to expose
  the same resolved send and pass discipline. Equal missing marks fail that target.
* **fx-source** — Compare resolved bound occurrences as well as verdicts.
  Only the real interface becomes Bag. Keep wire::Net qualified, and
  instantiate the generic send argument at Bool even when called Bag.
  Lean now handles generic structs (`Surface/Surface/Check/Model.lean:164-191`)
  but rejects residual any-trait types (`Surface/Surface/Check/Expr.lean:283-292`).
  The mirror omits Rust's prechecks (`Surface/Surface/Effects.lean:17-21`).
  A type mismatch alone cannot establish hygiene. Check the resolved field too.
* **Both** — Inspect layout and each action. Missing marks yield
  `no interface operations` before translation. Layout can exit zero without
  strict mode. Bridge status is separate (`Discipline/Discipline/Translate.lean:306-325`,
  `Discipline/Main.lean:7-19,51-77`). For `ir_driver_commitR` check program
  agreement, OpsPair, carrier extraction, IR safety, HSim, totality, no loops,
  related initial states and the run prefix (`Discipline/Discipline/BridgeDriver.lean:77-88`).
  Independent keyed handlers can lift a single-instance simulation pointwise
  (`Composed/Composed/EffectKeyed.lean:96-103,276-288`). A shared driver
  needs its own simulation. No fixture supplies one.

## Focused evidence and replay

From the receiver root, `git rev-parse HEAD origin/main` after fetch matched
the SHA above. `(cd spock/redteam && python3 -B -m unittest engine.test_rewrite_fuzz -k test_alpha)`
passed 3 tests. The following produced 13 files (10 positive entries, two
negatives and one module), six exact edits and one refused capturing edit.

    d=$(mktemp -d)
    python3 -B docs/research/effect-binding/cases.py "$d/cases"

This exercises the edit helper at `spock/redteam/rewrite.py:1227-1250`.
For a focused binary replay with existing executables, run `ast_dump ENTRY`
and feed its JSONL to `surface why FILE`. Inspect lowered.m separately.
Run `ir_dump OUT ENTRY` into an existing empty directory and require one
export per accepted entry before `discipline --strict OUT/*.json`.
Keep wire.spock beside the imported entry. See `examples/ast_dump.rs:1-13`,
`Surface/Main.lean:69-78` and `tools/spock/ir_dump.rs:33-59`.

## Shortcuts

No Cargo, Lean or built checkers were available. Rust, Surface, discipline,
bridge and transfer were not executed. The binary replay above would test
the predictions and catch syntax or lowering differences. No full builds,
corpus reruns or issue changes. Josh retains decisions on unvalidated
`refuted` wording, automatic claim reuse, C9's model and guarantee,
relational syntax and any new proof family.
