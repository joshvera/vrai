# Experimental finite cover for #273

The F0020 safety claim here concerns the IR observed in run 49519565277,
attempt 1, job 152455163776, artifact 16868163448, at
`905320967aaaeb434a348598536c4e64826cf59f`. The requested invariant is
`State::no_lost_update` on `one_proc`. The imported `rules::right_count`
tests equality. The independent candidate contains Read, Write and Done.

## Composition

[Proof.lean](Proof.lean) imports [Certificate273.Bridge](../../Certificate273/Bridge.lean)
and its [IRClosure](../../Certificate273/IRClosure.lean) dependency from
this checkout. In
`Pipeline.Lowering.NativeCover`, `sound` supplies the four premises of
`Certificate273.cover_sound` for any accepted context and state list.

* Cert checks the admitted graph, including structural equality at targets.
* Each assumption must evaluate to true.
* Raw initialization must succeed with an admitted start.
* Each listed state must pass type and invariant checks. Raw expansion
  must succeed, respect deadlock checking and admit every successor.

This checker conservatively rejects exclusions and step properties.
The layout fixes one process, three program counters and signed 64-bit
integer fields. A closed superset is allowed. The reported search counts
and verdict supply no proof premises. The failed-init and failed-next
guards demonstrate why closure alone would be insufficient.

`verify_sound` loads the selected program and connects the explicit search
profile, model, deadlock flag and sole invariant at slot zero to that same
context. `invocation_safe` instantiates it for the observed settings, IR and
cover. It proves successful loading, inclusion of every IR-reachable state
and `IRSafe`. The profile checks VM execution with one worker, no cache,
GPU, progress, COI, POR or distinct-state limits, and total actions [0].

## Reproducing the binding

Use the recipes in [the invocation justfile](../../../ci/experimental/invocation/justfile).
The host directory must contain independently collected `run.json`
(attempt 1), `job.json`, `job.log`, `artifact.json` and `artifact.zip`.
Keep those records private. Both private replay and CI check the same source pins.

1. `test-cover` takes the host directory and exercises substitutions,
   including a changed setting in both the input and original observation.
2. `stage-cover` takes that directory and a fresh output path. It verifies
   host and archive pins, replays the observer on the verified bytes,
   checks the plan and candidate, and matches the IR, values and settings
   to the three Lean literals. It stages the pinned proof and both bridge
   sources. This step runs no Lean code.
3. `cover-gate` checks the committed inputs without private records. The
   [Invocation cover workflow](../../../.github/workflows/invocation-cover.yml)
   runs on execution-binding pushes and through Gate for relevant changes.
   It builds Pipeline dependencies, then compiles `Certificate273.IRClosure`,
   `Certificate273.Bridge` and `experimental.invocation.Proof` into a fresh
   directory. Lean checks the 33 guards. The audit requires all 35 axiom
   reports (9 bridge, 26 invocation) in order with the expected dependencies.
   Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
   The hosted log records the checked commit, modules and axiom lines.
   The private replay remains a separate check of the archived evidence.

## Trust boundary

`sameInput` checks the decoded IR by re-encoding it and compares the
decoded cover and serialized settings with the Lean terms. File and span
annotations are outside the Lean program. This guard and the external
byte comparisons connect the evidence to the kernel theorem. The theorem
does not authenticate host records, prove parser or compiler correctness,
or establish which binary ran. Those connections rely on independent
retrieval, SHA-256, the observer and the reviewed experimental build.
There is no release, issuance, liveness or arbitrary-source guarantee.

| Input | SHA-256 |
| --- | --- |
| Run manifest | `0a5a872b0bd352ef703ff2966efd0649aab8ae98fcfc488d45ce8a477cfd42b4` |
| Baseline request | `8cdb5550e9db2fb2f27b3793c4b38c83ed09709b2581c8f7bfc1bfba17a384a1` |
| Execution plan | `7918a20f7b6586f090c8c62643ab5a6ed0449ab2ce3405ba14f8d24412ff5e8c` |
| Observed settings and source (input.json) | `2e36587cf6d8f42834ee908fbf82058b31066c3b846ddd74df7e59287c80e6b6` |
| IR | `37141740b560793787cbcc70a2e2ec33c60de4c0b39840dd229d2088fa4b2db4` |
| Independent candidate.json | `4e59f3ab0d7d8123d85c5d18906315b9f782b946035f458a209f5426cc971233` |
