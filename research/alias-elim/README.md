# Experimental right-hand action aliases (#249)

[Alias.evalActionM_alias](../../formal/Pipeline/Pipeline/Lowering/Alias.lean#L195)
proves, for every configuration, environment, variable pair, value and action,

    ρ z = some v →
    evalActionM c ρ (.letAct x (.var z) a) = evalActionM c ρ (substA x z a)

This is equality of the entire ordered list, including duplicates, and the
error bit. `agreeUnder` relates the two extended environments on a body's
free variables. Substitution overrides a shadowed name and picks a fresh
binder if keeping the original would capture another free variable's image.
It leaves recursive function names alone. `eval_congr` and `evalAction_congr`
let the renaming proofs use just that agreement.

`eliminate` normalizes action bodies inside out. A successful binding or
choice supplies a defined variable for the body. A source outside that set
stays in place even if unused. `aeqRight_sound` composes this result with
`aeqA_sound`, which already handles paired binders with `Agree.both`.
This keeps the existing single-target relation intact.

[Spike.partA_alias_sound](../../formal/Pipeline/Pipeline/Lowering/Compare.lean#L242)
connects the experimental action result to evaluation, assuming every name
in the supplied scope is defined. `Spike.compareModel` defaults to the old
spike. Its optional experimental flag selects the new raw action comparison
with no defined names for init and only `self` for next. It bypasses the
spike's unproved normalization for those actions. The original experiment left `modelEq` unchanged. The
[Spock 0.18 repair](../../docs/F0020-lowering-validation.md) now uses this proved
comparison for actions in `modelEq` and also handles leading pure lets.

This law transfers no verdict. [F0020](../../docs/F0020-lowering-validation.md)
still requires both a successful `checkLowering` and `IRSafe` for
`checkLowering_sound`. There is no theorem here about the spike's lift.

## Inputs

The branch started at local `origin/main` **e593b3eb35455d76275dad2cd604b33ec5e6a864**.
Main subsequently added only the roadmap in `ee94f371f70268a3602b3efdc0ec319ab429ec07`.
Git identifiers are SHA-1. Reads used `GIT_NO_REPLACE_OBJECTS=1`.
All file and executable digests below and in the manifests use SHA-256.

| Git input | File | SHA-256 |
|---|---|---|
| `04f996acad58113bcc504f811577e02c52410013` | proof-fragment.md | `95e3651e23a567963d3ba93d3ba117c559479fe2ef61e2aefa49b04a59a6db10` |
| `5de0e6a924d33470bcd66af20df6f4419b17df06` | lowering-six/Fixtures.lean | `773c3fa991c642e7d1966315ac54315798d64083b9cbcc30cbd25e0e8730841b` |
| `ca95ba67fe783e51610bedd2f2626a9914153cfb` | roadmap's earlier Fixtures.lean | `823ff6092051f503690bfabc9e4b6d4081ddeeddca6089f52931772ebb1b0879` |

The remote-tracking lowering-six ref was absent. The local branch advanced
to `57d6d81c739a47b4d8a8bdc594c0301d339a2e21` with identical Lean fixtures.
The original replay embedded the exact block from `structure Fixture`
up to but excluding `def renamed` from the newer set, SHA-256
`bf435d711032b7143a6aaab8d8c7c6c68f01c0f1cdf3c0cf1ffa3fd0fcc1f78f`.
The earlier block, SHA-256
`9af1cc634e886a982fb1c52f3ef679e6d78a6572eac328a441808b2557f9e7fb`,
was also run in the same harness. Neither run reads printed actions.

## Reproduce

Run these recipes in `research/alias-elim`. [Replay.lean](Replay.lean)
constructs both fixture sets from committed typed inputs. The earlier
snapshot uses pairs for the keyed initializers, a direct equality guard
and a single process choice. The newer one keeps the map, quantified
guard and nested message choice. Neither requires another branch, generated
Lean source or files from a prior run.

| Recipe | Expected result |
|---|---|
| `just experimental-replay` | Build the comparison, audit the theorems, check model routing and run the newer reductions |
| `just experimental-early` | Check model routing and run the earlier reductions |
| `just baseline` | Check the original comparator on the newer reductions |
| `just baseline-early` | Check the original comparator on the earlier reductions |
| `just missing-flag` | Require usage exit 64 from the runner without a mode |
| `just lowering-check` | Build the existing F0020 check |

The baselines call the unchanged `aeqA` from this checkout. They require
eight original rejections and eight rejected controls, so observing the
known gap now makes the baseline recipes succeed. The experimental runs
require all eight matches and reject every changed result. Both modes
check the exact ID list, typed candidates and error bits. A missing flag
has a distinct status so an elaboration failure cannot satisfy the test.

## Round 1 evidence

Base SHA-1 `40d3c9a28e88fc53aff8fa07450413b2dd2499d6`. The new test feeds
a one-field `SpockIR.Program` and a `Pipeline.Surface.Meaning` through
`Spike.compareModel`. Both IR actions lift to `ret 0`. The other side reads
an unused alias of `self` before returning zero. The test checks the typed
part names and booleans, including deadlock, and evaluates the actions.
Only next defines `self`. A second next action reads `missing` to catch
a fallback to the permissive spike. The unflagged spike's acceptance of
the undefined alias records existing behavior. It provides no safety guarantee.

Logs are under `/private/tmp/alias-elim-r1.jID6EXUu`. Each seed ran in
a separate detached checkout of the round 1 base with local Lake products.
Lake rebuilt the changed comparison. The production files in the lane
stayed unchanged.

| Check with `just experimental-replay` | Exit | Log |
|---|---:|---|
| Old replay with init scope changed to `["self"]` | 0 (missed the fault) | old-mutant.log |
| New replay with that same change | 1 | init-red.log |
| Empty next scope | 1 | next-red.log |
| Default `partA` switched to the experimental comparison | 1 | part-default-red.log |
| Both defaults enabled and next scope empty | 1 | modes-red.log |
| Correct scopes and defaults | 0 | experimental-replay.log |

Selected output with the incorrect init scope (exit 1)

```text
model default=[(init, true), (next, true), (deadlock, true)] experimental=[(init, true), (next, true), (deadlock, true)] missing=[(init, true), (next, false), (deadlock, true)]
fixtures=8 passed=false
```

Selected output with the original production code (exit 0)

```text
audited=99
model default=[(init, true), (next, true), (deadlock, true)] experimental=[(init, false), (next, true), (deadlock, true)] missing=[(init, false), (next, false), (deadlock, true)]
default spike undefined=true
fixtures=8 passed=true
```

All six recipes ran locally. Each log is named after its recipe with a
`.log` suffix. The two experimental runs each accepted five init and
three next reductions and rejected eight controls. Both baselines saw
zero matches and rejected all controls. The no-mode invocation exited 64.
The targeted comparison and lowering builds reported 685 and 767 Lake
jobs respectively, including cached dependencies.

```text
experimental-replay exit=0
baseline exit=0
baseline-early exit=0
experimental-early exit=0
missing-flag exit=0
lowering-check exit=0
```

With only the new recipes applied to the old runner, `baseline`,
`baseline-early` and `experimental-early` each exited 1 on unsupported
arguments. `missing-flag` also exited 1 because the old runner used 1
for a usage error. These are interface checks, separate from the model
mutation results. See the corresponding `old-*.log` files.

The run used Lean 4.36.0, Lake 5.0.0-src+611c117 and just 1.50.0.
All 62 entries in [tools.sha256](tools.sha256) verified. The run directory
contains `hash-check.log`, `source.sha256` and the seed diffs. Git reads
disabled replacement objects and Python ran with optimization level 2.

## Original implementation evidence

[Historical commands, exits and logs](original-run.txt) record the original
runs in `/private/tmp/alias-elim.gL1buKOs` (D), including the temporary
inputs that the committed recipes now replace.

D/base and D/seed were separate detached checkouts at the exact starting
commit. The base runners import only AEq and Surface.Limits, use the base
`aeqA` directly and omit the diagnostic spike print. All eight positive
comparisons failed with the intended evaluator witnesses on both snapshots.
The seeded checkout used the lane sources and locally built dependencies.
In the actual recipe's `main`, it exchanged the two comparison inputs for
each pair, falsely supplied `missing` as defined, returned inner `z` instead
of `x`, and shortened the left branch list. D/capture-seed.diff records
the mutations. The unchanged assertions caught them.

Selected base output (exit 1)

```text
init_order/m:init original=false match=false changed=false witness=true
undefined match=false left=([TypedTLA.Val.int 0], false) right=([], true)
capture one=false captured=false safe=false result=([TypedTLA.Val.int 0], false)
expression=false rebound=false chain=false
any match=false result=([TypedTLA.Val.int 0, TypedTLA.Val.int 1, TypedTLA.Val.int 0], true)
fixtures=8 passed=false
```

Selected seeded output (exit 1)

```text
init_order/m:init original=false match=false changed=true witness=true
undefined match=true left=([TypedTLA.Val.int 0], false) right=([], true)
capture one=false captured=true safe=false result=([TypedTLA.Val.int 1], false)
any match=false result=([TypedTLA.Val.int 0, TypedTLA.Val.int 1, TypedTLA.Val.int 0], true)
fixtures=8 passed=false
```

Observed lane output (exit 0). Both snapshots accepted five init and three
next matches, rejected all eight changes and rejected both boundary cases.
The default spike diagnostic shows why the experimental path needs raw input.

```text
'Pipeline.Lowering.Alias.agreeUnder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeline.Lowering.Alias.eval_renameE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeline.Lowering.Alias.eval_renameA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeline.Lowering.Alias.evalActionM_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeline.Lowering.Alias.eval_eliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeline.Lowering.Alias.aeqRight_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pipeline.Lowering.Spike.partA_alias_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
audited=99
init_order/m:init original=false match=true changed=false witness=true
keyed_log/mem:init original=false match=true changed=false witness=true
keyed_log/mem:next original=false match=true changed=false witness=true
keyed_log/tail:init original=false match=true changed=false witness=true
keyed_log/tail:next original=false match=true changed=false witness=true
two_counters/m:init original=false match=true changed=false witness=true
bcast_byz/no_bcast:init original=false match=true changed=false witness=true
bcast_folklore/four:next original=false match=true changed=false witness=true
default spike undefined=true
undefined match=false left=([TypedTLA.Val.int 0], false) right=([], true)
capture one=false captured=false safe=true result=([TypedTLA.Val.int 0], false)
expression=true rebound=true chain=true
any match=true result=([TypedTLA.Val.int 0, TypedTLA.Val.int 1, TypedTLA.Val.int 0], true)
fixtures=8 passed=true
```

[Audit.lean](Audit.lean) checked the seven named theorems and generated
theorems against Lean's three standard axioms. The executable observations
above exercise the implementation separately from the kernel proofs.

[Tool SHA-256 values](tools.sha256) include the elan launchers and actual
Lean toolchain. D/versions.log, D/tools.sha256 and D/source.sha256 record
versions, absolute tool paths and the checked sources. D/base-build.sha256,
D/seed-build.sha256 and D/build.sha256 record the compiled Lean modules
and libraries. The replay uses Lean's runner, with no pipeline executable.

```text
git version 2.54.0 (Apple Git-157)
just 1.50.0
elan 4.2.3 (b6cec7e10 2026-06-08)
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
clang version 23.1.1 (https://github.com/llvm/llvm-project 6dfe1677ab8dffbc6ec13d53a1e0215d75147689)
```

## Shortcuts

The local build covered the affected modules and the existing lowering
check. The full Pipeline proof build, global audit, whole-model pairs,
corpus, differential tests and CI were unrun. GitHub DNS failed for the
remote lookup and issue and PR reads. The shared index denied its lock,
so the commit was prepared in a private checkout. The first Astra High
review accepted the theorem and requested the two replay fixes covered
above. Review of the fixes remains pending.
