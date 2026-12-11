import Pipeline.Proofs.Gen.Ewd998Small.Safe
import Pipeline.Proofs.Gen.Ewd998Four.Safe
import Pipeline.Proofs.Gen.Ewd998Five.Safe
import Pipeline.Proofs.Gen.Ewd998Six.Safe
import Pipeline.Proofs.Gen.Ewd998Four.Leads
import Pipeline.Proofs.Gen.Ewd998Five.Leads
import Pipeline.Proofs.Gen.Ewd998Six.Leads
import Pipeline.Proofs.Gen.Ewd998Four.Ref
import Pipeline.Proofs.Gen.Ewd998Five.Ref
import Pipeline.Proofs.Gen.Ewd998Six.Ref

/-! F0017 M2b: the proofs `scripts/proofcert_shallow.lean` writes, that `small`, `four`, `five`
and `six` of `specs/ewd998.spock` (3 to 6 nodes) are safe under their constraints, by their
`inductive` invariants, and that `four`, `five` and `six` have their property `liveness` and
refine `async_termination_detection::main` under their constraints and fairness, by the
rankings they name. Outside the default build: `lake build Pipeline.Proofs.Gen`, which
`Pipeline.Proofs.Big` imports. -/
