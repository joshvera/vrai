# Pipeline: verified verdicts on Typed TLA models

A model is a Typed TLA term (`Model`: assumptions, init action, next action over `self`,
invariants, deadlock flag). `Safe M` says, in Typed TLA's semantics (`eval`, `evalAction`,
`Reachable`): the assumptions hold, an initial state exists, nothing reachable errs, every
invariant holds on every reachable state, and (if `deadlock`) every reachable state has a successor.

Trusted: Lean's kernel, Typed TLA's semantics, and the hand translations (`TokenRing.lean`,
`Paxos.lean`, `LostUpdate.lean`) of `spock/specs/*.spock`. Nothing else.

- `Rep.lean`: `rep_sound`, the one safety theorem, over a representation relation. The identity
  instance is used now; IR lowering and symmetry are later instances (plan F0018).
- `Check.lean`: `checkTree M t`, a closure check of a state tree; `checkTree_sound : … → Safe M`.
  Needs no search-tree invariant.
- `Verify.lean`: the search runs inside the term, so there is no certificate. `verifyK` (structural
  BFS) is for `decide +kernel`; `verifyN` (`Std.TreeSet`) is for `native_decide`.
- `Replay.lean`: refutations. `refuteB_sound : refuteB M fuel = true → ¬ Safe M` (invariant
  violation, error or deadlock on a replayed trace).
- `Live.lean`: liveness under `WF(next)`, on `TypedTLA.Temporal`. `Stab M P` is `◇□P`, `LeadsTo M P Q`
  is `P ~> Q`. `stab_rep` and `leadsTo_rep` are the generic theorems; `stab_sound : checkStab M P t rk
  = true → Safe M ∧ Stab M P` and `leadsTo_sound : checkLeads M P Q t u rk = true → Safe M ∧ LeadsTo M
  P Q` hold for any trees and any rank. `verifyStabK`/`verifyStabN` and `verifyLeadsK`/`verifyLeadsN`
  compute the trees and the rank in the term. Sound only: completeness is not proved, so a
  rejection means nothing.
- `Search.lean`: untrusted search, used by `verifyN` and `scripts/counts.lean`.

| Theorem | Model | States | Checked by | Time |
|---|---|---|---|---|
| `tokenRing33`, `tokenRing44` | token ring 3x3, 4x4 | 27, 256 | kernel | 57 s for `Proofs/Kernel` (45 s before the liveness proofs; 4 shared CPUs) |
| `tokenRingStab33` (`◇□unique_token`), `tokenRingLeads33` (`c[0] = c[2] ~> c[0] ≠ c[2]`) | token ring 3x3 | 27 | kernel | |
| `paxosOne` | Paxos one_acceptor | 25 | kernel | |
| `lostUpdateOne`, `lostUpdateTwo` (refuted) | lost update | 3, violation at depth 5 | kernel | |
| `tokenRing55`, `tokenRing66` | token ring 5x5, 6x6 | 3,125, 46,656 | `native_decide` | 27 s for `Proofs/Native` (5 s without `tokenRingStab66`) |
| `tokenRingStab55`, `tokenRingStab66` (`◇□unique_token`; 6x6 is spock's `six` with its property `stab`) | token ring 5x5, 6x6 | 3,125, 46,656 | `native_decide` | |
| `paxosThree` | Paxos three_acceptors | 3,921 | `native_decide` | |
| `paxosThreeBallots` (`Proofs/Big`, not in default build) | Paxos three_ballots | 185,369 | `native_decide` | 1m7s |

Negative tests in `Proofs/Kernel`: a token ring where node 0 may create a token at any time is safe
but its `◇□unique_token` is rejected; `◇□(c[0] = 0)` and `unique_token ~> ¬unique_token` are rejected.

`native_decide` trusts the Lean compiler and adds one axiom per theorem
(`<thm>._native.native_decide.ax_1_1`). `scripts/axioms.lean` fails on any other axiom.
`precompileModules = true` makes the compiled verdicts run natively, not interpreted.

`lake env lean --run scripts/counts.lean` checks that the hand translations produce `spock check`'s
distinct and generated counts. Matching counts are weak evidence: they missed 9 of 13 invariant mutants.

Plan: `docs/F0018-verified-pipeline-plan.md`.
