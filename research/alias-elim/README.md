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
spike's unproved normalization for those actions. The ordinary CLI and
`modelEq` are unchanged.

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
[Replay.lean](Replay.lean) embeds the exact block from `structure Fixture`
up to but excluding `def renamed` from the newer set, SHA-256
`bf435d711032b7143a6aaab8d8c7c6c68f01c0f1cdf3c0cf1ffa3fd0fcc1f78f`.
The earlier block, SHA-256
`9af1cc634e886a982fb1c52f3ef679e6d78a6572eac328a441808b2557f9e7fb`,
was also run in the same harness. Neither run reads printed actions.

## Local runs

Run `just experimental-replay` in this directory. The recipe builds the
comparison, audits axioms and runs the typed comparisons in `elabCfg`.
It requires exactly the eight expected IDs and checks each evaluator result
against its typed candidates and flag. All semantic checks are Lean.
`PYTHONOPTIMIZE=2` was set for the run and input preparation.

Logs are under `/private/tmp/alias-elim.gL1buKOs` (D). Lake commands ran
in the corresponding checkout's `formal/Pipeline`. Both the base and lane
started without Lake build products. Job counts include dependency jobs.

| Checkout | Executed command | Exit | Log in D |
|---|---|---:|---|
| D/base | `lake build Pipeline.Lowering.AEq Pipeline.Surface.Limits Pipeline.SymEval` | 0 (92 jobs) | base-build.log |
| D/base | `lake env lean --run ../../Baseline.lean --experimental-alias-elim` | 1 | Baseline.log |
| D/base | `lake env lean --run ../../BaselineEarly.lean --experimental-alias-elim` | 1 | BaselineEarly.log |
| Lane | `lake build Pipeline.Lowering.Lift Pipeline.Lowering.AEq Pipeline.SymEval` | 0 (671 jobs) | head-deps.log |
| Lane | `just experimental-replay` | 0 (685 jobs) | first.log |
| D/seed | `just experimental-replay` | 1 | capture-seed.log |
| Lane | `just experimental-replay` | 0 | green.log |
| Lane | `lake env lean --run /private/tmp/alias-elim.gL1buKOs/Early.lean --experimental-alias-elim` | 0 | early-green.log |
| Lane | `lake env lean --run ../../research/alias-elim/Replay.lean` | 1 (flag required) | no-flag.log |
| Lane | `lake build Pipeline.Lowering.Check` | 0 (767 jobs) | check.log |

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
so the commit was prepared in a private checkout. Independent Astra High
review against the Lean items in the review guide remains pending.
