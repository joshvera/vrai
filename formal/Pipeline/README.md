# Pipeline: verified verdicts on Typed TLA models

A model is a Typed TLA term (`Model`: init action, next action over `self`, invariants). `checkTree M t`
is a closure check of a state set `t` (an untrusted search tree); `checkTree_sound` turns a pass into
`Safe M`: an initial state exists, nothing reachable errs, and every invariant holds on every reachable
state, all in Typed TLA's semantics (`eval`, `evalAction`, `Reachable`). The search (`Search.lean`), the
emitter (`Emit.lean`, `scripts/gen.lean`) and the hand translations are untrusted; the theorems in
`Pipeline/Proofs` are checked by the kernel (`decide +kernel`).

Models: `TokenRing.lean` (`spock/specs/token_ring.spock`), `Paxos.lean` (`spock/specs/paxos.spock`).
Distinct states and generated transitions equal `spock check`'s: token ring 3x3 27/72, 4x4 256/896,
5x5 3125/13750; Paxos one_acceptor 25/82, three_acceptors 3921/23467.

Regenerate state trees: `lake env lean scripts/gen.lean`. Plan: /mnt/project-files/research/vrai-pipeline.
