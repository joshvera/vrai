# Why the experimental Veil inventory stopped

[Run 49492483368](https://github.com/joshvera/vrai/actions/runs/49492483368)
stopped because the parent theorem names differed from the 63 required names.
The best supported explanation is two generated equations. The exact missing
or extra names in that run remain unknown.

## What survives

The [failure summary](https://github.com/joshvera/vrai/actions/runs/49492483368/artifacts/16856860215)
records successful compiler, source-only parent build and matrix commands,
then an inventory refusal. Its SHA-256 is
`0e9f15fda9b80dccab42e240ba387e6a5c298cdedce9b8207eabd5a02a3e3656`
for the JSON member. The [original parser](https://github.com/joshvera/vrai/blob/4f8e28acef403f5315d91b584de621e70ebc727f/ci/experimental/veil-v2/gate.py#L94-L142)
already checked the footer, row format, duplicates and allowed axioms.
The [inventory marker](https://github.com/joshvera/vrai/blob/4f8e28acef403f5315d91b584de621e70ebc727f/ci/experimental/veil-v2/hosted.py#L21-L34)
also covers a complete absence of dependencies. The recorded matrix matches
41 nonempty axiom lists, ruling that out on the same bytes. The failure path
publishes no rows. The original build log is absent from the artifact.

## Independent reproduction

An [earlier Gate job](https://github.com/joshvera/vrai/actions/runs/49039533270/job/150842470925)
replayed the cached Veil module with the same adapter source, manifest and
local package sources. The experimental parent patch adds a separate
`VeilSafety` module outside the adapter's imports. The earlier build used
ordinary Lake and its log digest differs from the failed source-only run.

The historical parser rejects that earlier build for exactly
`InteropVeil.ofTrans.eq_def` and `InteropVeil.toTrans.eq_def`. The later
[cold comparison](https://github.com/joshvera/vrai/actions/runs/49574450484)
independently checked both equation types and all 63 required roots.

| Counterfactual on the earlier build | Historical parser | Matrix digest |
| --- | --- | --- |
| Unchanged, 65 rows | Two extra | Matches |
| Remove either equation, two cases | One extra | Matches |
| Remove both equations | Accepts all 63 | Matches |
| Also remove one axiom-free required theorem | One missing | Matches |
| Remove that required theorem and only one equation | One missing, one extra | Matches |

The matrix counts nonempty axiom lists. Both equations are axiom-free, so
the digest cannot distinguish even the accepted control from the refusal.
Only the original build bytes matching the recorded SHA-256 would let us
rerun that exact decision. Keep the strict check unchanged.

## Why these equations appear

The [inverse proofs](../../../formal/Interop/Veil/InteropVeil.lean#L113-L123)
pass both recursive functions to `simp only`. Lean 4.35
[requests equation lemmas](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Meta/Tactic/Simp/SimpTheorems.lean#L559-L569)
and [uses the unfolding theorem](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Elab/PreDefinition/Eqns.lean#L26-L45)
for structural recursion. Lean [creates a theorem declaration](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Elab/PreDefinition/Structural/Eqns.lean#L164-L187).
The [namespace audit](../../../formal/Interop/Veil/InteropVeil.lean#L489-L507)
includes every theorem except internal details. Lean's
[name filter](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Data/Name.lean#L147-L160)
hides numbered equations such as `eq_1` but leaves `eq_def` visible.

## Replay

Use the `replay` recipe in this directory with the original Git history
available. It reads the earlier Gate job via GitHub CLI or takes an absolute
path to the unmodified job download after log expiry. It checks the job,
build and historical input hashes, runs the pinned matrix and parser in
temporary storage and prints only fixed findings. It normalizes BSD count
padding to GNU width for the matrix digest. No Lean build or receipt is produced.
