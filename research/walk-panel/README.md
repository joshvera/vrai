# Experimental walk panel preflight (#200)

These recipes implement steps 1 and 2 of [walk-panel.md](../../docs/research/walk-panel.md).
From this directory, give each recipe the arguments `--experimental`, the
absolute path to a local testbed repository, and the full commit
`3c672a881c9f5ded920aeb90b56f5dba8e2634f0`, in that order.
They use just, uv, local Python 3.10+, Git and patch. Each run registers
a detached worktree in a disposable shared clone. Only the clone reads
objects from the testbed.

1. `walk-panel-inventory` writes `out/inventory.json` with pinned input hashes,
   counts, the ordered ID digest and each viable mutation's decoded diff hash.
2. `walk-panel-patches` requires that manifest to match a fresh inventory.
   It writes `out/patches.json` with the manifest hash, tool version,
   diagnostics and per-ID before, diff and after hashes. Each patch gets
   a fresh copy. Rejections, unchanged files and duplicate outputs within
   a target block acceptance while retaining the other results.
3. `walk-panel-test` exercises edited inputs and failure cases with real patch
   in temporary storage. It leaves both reports alone.

Each stage replaces its own local report, including on validation failure.
Use successful runs with matching manifest hashes. Archive both reports
together before rerunning. All hashes are SHA-256.

At Vrai base `2820aa0996ee7efcf5306a0b59ce1c318b0d0927` (PR 219),
Apple patch 2.0-12u11 changed 32 paxos, 16 two_phase and 28 kvs inputs
independently. All 76 outputs were distinct within their targets.

## Shortcuts

No additional deferrals. [Issue #200](https://github.com/vrai-lang/vrai/issues/200)
still covers controls, builds, policy selection and campaigns. Patch success
alone establishes neither buildability nor behavioral differences.
