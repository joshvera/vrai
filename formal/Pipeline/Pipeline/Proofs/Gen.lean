import Pipeline.Proofs.Gen.Ewd998Small.Safe
import Pipeline.Proofs.Gen.Ewd998Four.Safe
import Pipeline.Proofs.Gen.Ewd998Five.Safe
import Pipeline.Proofs.Gen.Ewd998Six.Safe

/-! F0017 M2b: the proofs `scripts/proofcert_shallow.lean` writes, that `small`, `four`, `five`
and `six` of `specs/ewd998.spock` (3 to 6 nodes) are safe under their constraints, by their
`inductive` invariants. Outside the default build: `lake build Pipeline.Proofs.Gen`, which
`Pipeline.Proofs.Big` imports. -/
