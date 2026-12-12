import Pipeline.Proofs.Gen.Ewd998Small.Safe
import Pipeline.Proofs.Gen.Ewd998Four.Safe
import Pipeline.Proofs.Gen.Ewd998Five.Safe
import Pipeline.Proofs.Gen.Ewd998Six.Safe
import Pipeline.Proofs.Gen.Ewd998Four.Leads
import Pipeline.Proofs.Gen.Ewd998Five.Leads
import Pipeline.Proofs.Gen.Ewd998Six.Leads
import Pipeline.Proofs.Gen.Ewd998Four.Ref
import Pipeline.Proofs.CertFour
import Pipeline.Proofs.Gen.Ewd998Five.Ref
import Pipeline.Proofs.Gen.Ewd998Six.Ref
import Pipeline.Proofs.Gen.LockHsTwoProcs.Ref0
import Pipeline.Proofs.Gen.LockHsTwoProcs.Ref1

/-! F0017 M2b: the proofs `scripts/proofcert_shallow.lean` writes, that `small`, `four`, `five`
and `six` of `specs/ewd998.spock` (3 to 6 nodes) are safe under their constraints, by their
`inductive` invariants, and that `four`, `five` and `six` have their property `liveness` and
refine `async_termination_detection::main` under their constraints and fairness, by the
rankings they name; and that `two_procs` of `specs/lock_hs.spock` is safe, has no deadlock and
refines both `lock::main` and `peterson::main` (its refinements 0 and 1), by its `inductive`
invariant. Outside the default build: `lake build Pipeline.Proofs.Gen`, which
`Pipeline.Proofs.Big` imports. -/
