# Experimental finite cover for invocation 273

This checkpoint applies the F0020 IR safety verdict to the single-process
counter from run 49519565277, attempt 1, artifact 16868163448, at
`905320967aaaeb434a348598536c4e64826cf59f`.

## What Lean checks

In `Pipeline.Lowering.NativeCover`, `reached` uses the existing Cert closure
theorems to put each IR-reachable state in the supplied list and establish
its node checks. `sound_with` adds the admissibility and initialization
checks needed for `IRSafe`. The failed-initializer guard demonstrates why
`safeOK` alone is insufficient. The checker accepts arbitrary list and
link inputs within a restricted layout (one process, three program
counters, signed 64-bit integer fields, plain invariants).

`load_capture` loads the literal program. `accepted` checks the proposed
read, write and done states against the IR evaluator. `captured_safe`
uses `sound` to prove reachability inclusion and IR safety. The candidate
was supplied independently of the run's result. Neither the number of
reported states nor the result is a proof premise. Extra safe states may
be accepted, so inclusion does not assert that every listed state occurs.

## Correspondence boundary

The baseline request in `ci/experimental/invocation/request.json` selects
`one_proc` and `State::no_lost_update`. In the captured IR, invariant 0
calls `rules::right_count` and deadlock checking is disabled. The executable
`sameInput` guard compares the decoded IR via re-encoding and compares the
decoded values with the literal list. File and span annotations are outside
the Lean program. The kernel theorem concerns that literal context.

The following SHA-256 pins identify external evidence. The host records,
source resolution, VM backend, one worker, disabled cache and GPU, binary
identity and association with the reported outcome remain external to the
theorem. No claim about another invocation or release follows.

| Input | SHA-256 |
| --- | --- |
| Run manifest | `0a5a872b0bd352ef703ff2966efd0649aab8ae98fcfc488d45ce8a477cfd42b4` |
| Baseline request | `8cdb5550e9db2fb2f27b3793c4b38c83ed09709b2581c8f7bfc1bfba17a384a1` |
| Execution plan | `7918a20f7b6586f090c8c62643ab5a6ed0449ab2ce3405ba14f8d24412ff5e8c` |
| Observed settings and source (input.json) | `2e36587cf6d8f42834ee908fbf82058b31066c3b846ddd74df7e59287c80e6b6` |
| IR | `37141740b560793787cbcc70a2e2ec33c60de4c0b39840dd229d2088fa4b2db4` |
| Independent candidate.json | `4e59f3ab0d7d8123d85c5d18906315b9f782b946035f458a209f5426cc971233` |
