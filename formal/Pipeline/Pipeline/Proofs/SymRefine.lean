import Pipeline.IR.RefineSymVerify
import Pipeline.Proofs.SymLive

/-!
# Refinement on orbit representatives, in the kernel

`verifyRefineSym S = true`, closed by `decide +kernel`, for hand-written models with weak
fairness, and what the check rejects. Axioms: Lean's three. The corpus refinements under a
symmetry are in `Proofs/ElabRefineSym.lean`.
-/

namespace Pipeline.Proofs

open TypedTLA
open Pipeline.IR

/-- A flag that is set once, under weak fairness of setting it. -/
def flagSpec : Model where
  deadlock := false
  init := .ret (.boolLit false)
  next := .req (.not (.var "self")) (.ret (.boolLit true))
  invs := []
  fairness := [⟨false, .req (.not (.var "self")) (.ret (.boolLit true))⟩]

/-- **Lost update refines the flag** under the mapping "every process is done", with weak
fairness of `next` on the model's side when `fair`. -/
def lostFlag (n : Nat) (fair : Bool := true) : SymRefine where
  model := { LostUpdate.model n true with
    invs := []
    fairness := if fair then [⟨false, LostUpdate.next n true⟩] else [] }
  spec := flagSpec
  map := allDone
  consts := [("Proc", LostUpdate.procLit n)]
  sym := [(0, n)]

theorem lostFlag3_ir : verifyRefineSym (lostFlag 3) (fuel := 100) = true := by decide +kernel

/-- **Three processes, on representatives** (22 of 84 states): safety, machine closure and the
refinement, with the spec's weak fairness discharged by the model's. -/
theorem lostFlag3 :
    ClosedRefines (lostFlag 3).sm.closed (lostFlag 3).sa.closed (lostFlag 3).f :=
  verifyRefineSym_sound lostFlag3_ir

example : refineRepCount (lostFlag 3) (fuel := 100) = 22 ∧
    refineRepCount (lostFlag 3) [[]] (fuel := 100) = 84 := by decide +kernel

/-- The check on all the states (the identity as the only hint) agrees. -/
example : verifyRefineSym (lostFlag 2) [[]] (fuel := 100) = true ∧
    verifyRefineSym (lostFlag 2) (fuel := 100) = true := by decide +kernel

/-! ### Broken refinements are rejected -/

/-- **Without the model's fairness the refinement fails**: nothing forces the flag. The safety
part alone passes. -/
theorem lostFlagUnfair_rejected :
    verifyRefineSym (lostFlag 2 false) (fuel := 100) = false ∧
    verifyIRSym (lostFlag 2 false).sm (fuel := 100) = true := by
  decide +kernel

/-- **A wrong mapping is rejected**: "`x == 0`" is `true` initially, and the flag is not. -/
theorem lostFlagWrongMap_rejected :
    verifyRefineSym { lostFlag 2 with
      map := .eq (LostUpdate.x LostUpdate.self) (.intLit 0) } (fuel := 100) = false := by
  decide +kernel

/-- **A spec without the step is rejected**: the flag may not be set. -/
theorem lostFlagNoStep_rejected :
    verifyRefineSym { lostFlag 2 with
      spec := { flagSpec with next := .req (.boolLit false) (.ret (.var "self")), fairness := [] } }
      (fuel := 100) = false := by
  decide +kernel

/-! ### Steps `s → π s` under fairness

The token of `pass` with a flag: `(holder, done)`. The token moves between interchangeable
holders, a self-loop of the quotient at each of its two nodes, and `finish` sets the flag. -/

/-- `finish`: set the flag. -/
def finish : Action := .req (.not (.snd (.var "self"))) (.ret (.pair (.fst (.var "self")) (.boolLit true)))

/-- The token and the flag, refining the flag alone, with the fairness conditions `fair`. -/
def passFlag (fair : List Fair) : SymRefine where
  model := {
    deadlock := false
    init := .oneOf "p" (.var "Proc") (.ret (.pair (.var "p") (.boolLit false)))
    next := .any [
      .oneOf "q" (.var "Proc")
        (.req (.not (.eq (.var "q") (.fst (.var "self"))))
          (.ret (.pair (.var "q") (.snd (.var "self"))))),
      finish]
    invs := []
    fairness := fair }
  spec := flagSpec
  map := .snd (.var "self")
  consts := [("Proc", LostUpdate.procLit 3)]
  sym := [(0, 3)]

/-- **A cycle `s → π s` that a fair action leaves is accepted**: under weak fairness of
`finish`, the class of the unfinished node is tagged with it, and moving the token neither
raises the rank nor is a step of `finish`. Two representatives of six states. -/
theorem passFlag_fair : verifyRefineSym (passFlag [⟨false, finish⟩]) (fuel := 100) = true ∧
    refineRepCount (passFlag [⟨false, finish⟩]) (fuel := 100) = 2 := by
  decide +kernel

/-- **A cycle `s → π s` that fairness does not leave is rejected**: with weak fairness of the
whole `next`, moving the token forever is fair, and the flag is never set. A step of `next`
must leave the class it tags, and the step to a renaming of the node does not. -/
theorem passFlagCycle_rejected :
    verifyRefineSym (passFlag [⟨false, (passFlag []).model.next⟩]) (fuel := 100) = false ∧
    verifyIRSym (passFlag [⟨false, (passFlag []).model.next⟩]).sm (fuel := 100) = true := by
  decide +kernel

end Pipeline.Proofs

#print axioms Pipeline.IR.checkRefineSym_sound
#print axioms Pipeline.IR.verifyRefineSym_sound
#print axioms Pipeline.Proofs.lostFlag3
#print axioms Pipeline.Proofs.passFlagCycle_rejected
