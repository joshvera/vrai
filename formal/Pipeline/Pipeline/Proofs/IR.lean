import Pipeline.IR.Check
import Pipeline.Replay
import Pipeline.TokenRing
import Pipeline.Paxos
import Pipeline.LostUpdate

/-!
# Verdicts through the IR, in the kernel

Each `…_ir` is `verifyIR M = true`: lower, search and check in one term, closed by
`decide +kernel`. `verifyIR_sound` turns it into `Safe M`, a statement about the Typed TLA
model. Axioms: Lean's three.

The examples after each say that `verifyIR` and `verifyK` (the Typed TLA route) agree on the
model, and the last section has the negative tests.
-/

namespace Pipeline.Proofs

open TypedTLA
open Pipeline.IR

/-! ### Token ring 3×3, Paxos `one_acceptor`, lost update -/

theorem tokenRing33_ir : verifyIR (TokenRing.model 3 3) 32 100 = true := by decide +kernel

/-- **Token ring 3×3 through the IR** (27 states). -/
theorem tokenRing33IR : Safe (TokenRing.model 3 3) := verifyIR_sound tokenRing33_ir

example : verifyIR (TokenRing.model 3 3) 32 100 = verifyK (TokenRing.model 3 3) 100 := by
  rw [tokenRing33_ir]; decide +kernel

theorem paxosOne_ir : verifyIR (Paxos.model Paxos.oneAcceptor) 32 100 = true := by
  decide +kernel

/-- **Paxos `one_acceptor` through the IR** (25 states). -/
theorem paxosOneIR : Safe (Paxos.model Paxos.oneAcceptor) := verifyIR_sound paxosOne_ir

example : verifyIR (Paxos.model Paxos.oneAcceptor) 32 100 =
    verifyK (Paxos.model Paxos.oneAcceptor) 100 := by
  rw [paxosOne_ir]; decide +kernel

theorem lostUpdateOne_ir : verifyIR (LostUpdate.model 1) 32 100 = true := by decide +kernel

/-- **Lost update, one process, through the IR** (3 states). -/
theorem lostUpdateOneIR : Safe (LostUpdate.model 1) := verifyIR_sound lostUpdateOne_ir

example : verifyIR (LostUpdate.model 1) 32 100 = verifyK (LostUpdate.model 1) 100 := by
  rw [lostUpdateOne_ir]; decide +kernel

/-- Lost update, two processes: the invariant is violated, and both routes reject. -/
theorem lostUpdateTwo_ir : verifyIR (LostUpdate.model 2) 32 100 = false := by decide +kernel

example : verifyIR (LostUpdate.model 2) 32 100 = verifyK (LostUpdate.model 2) 100 := by
  rw [lostUpdateTwo_ir]; decide +kernel

/-! ### Negative tests -/

/-- A step that asks whether `0` is in the state, which is a map: Typed TLA's `mem` errs on a
value that is not a set. -/
def memOnMap : Model :=
  { TokenRing.model 3 3 with
    next := .req (.mem (.intLit 0) (.var "self")) (.ret (.var "self")), invs := [] }

/-- The Typed TLA run errs: the model is not safe. -/
theorem memOnMap_unsafe : ¬ Safe memOnMap := refuteB_sound (fuel := 100) (by decide +kernel)

/-- **A model whose Typed TLA run errs is rejected by `verifyIR`**: the strict lowering of `mem`
(`subset (set [x]) c`) errs on the map too. -/
theorem memOnMap_rejected : verifyIR memOnMap 32 100 = false := by decide +kernel

/-- A step that takes the length of a set: Typed TLA's `seqLen` errs on a value that is not a
sequence. -/
def lenOfSet : Model :=
  { TokenRing.model 3 3 with
    next := .req (.eq (.seqLen (.rangeSet (.intLit 0) (.intLit 2))) (.intLit 3))
      (.ret (.var "self")), invs := [] }

theorem lenOfSet_unsafe : ¬ Safe lenOfSet := refuteB_sound (fuel := 100) (by decide +kernel)

/-- Rejected by the `guardSeq` in the lowering of `seqLen`; the IR's `len` alone answers 3. -/
theorem lenOfSet_rejected : verifyIR lenOfSet 32 100 = false := by decide +kernel

/-- A model with an unbound variable is not lowered. -/
example : (lowerModel { TokenRing.model 3 3 with invs := [.var "nobody"] } 32).isSome = false := by
  decide +kernel

/-- A model with a constructor outside the lowering (a bit vector) is not lowered. -/
example : (lowerModel { TokenRing.model 3 3 with
    invs := [.bvNot (.boolLit true)] } 32).isSome = false := by
  decide +kernel

/-- `mapOf` and `choose` in an invariant: the map `x ↦ x + 1` over `0..2` sends the least
element above 0 to 2. -/
def mapOfChoose : Model :=
  { TokenRing.model 3 3 with
    invs := [.eq (.mapIdx (.mapOf "x" (.rangeSet (.intLit 0) (.intLit 2))
        (.add (.var "x") (.intLit 1)))
      (.choose "y" (.rangeSet (.intLit 0) (.intLit 2)) (.lt (.intLit 0) (.var "y"))))
      (.intLit 2)] }

theorem mapOfChoose_ir : verifyIR mapOfChoose 32 100 = true := by decide +kernel

/-- A `choose` with no witness errs in Typed TLA, and `verifyIR` rejects it. -/
theorem chooseEmpty_rejected : verifyIR { TokenRing.model 3 3 with
    invs := [.eq (.choose "y" .setEmpty (.boolLit true)) (.intLit 0)] } 32 100 = false := by
  decide +kernel

/-- A frame too small for the model's binders rejects it. -/
example : verifyIR (TokenRing.model 3 3) 2 100 = false := by decide +kernel

/-- **Why `mem` is lowered strictly.** The IR's own `mem` answers `false` for `0 ∈ {}` when `{}`
is the empty map, and Typed TLA errs: lowering `mem` to it is not a simulation. With that
lowering, `sim_mem` has no proof, and `verifyIR` would accept `memOnMap`. -/
theorem mem_nonstrict_unsound (N : Nat) :
    ¬ SimE {} [] [] N [] (.mem (.intLit 0) .mapEmpty)
      (mk (.binary .mem (mk (.int 0)) (mk (.map [])))) := by
  intro h
  have ir : ∀ (c : SpockIR.Ctx) (env : SpockIR.Env),
      SpockIR.evalF 2 c 0 env (mk (.binary .mem (mk (.int 0)) (mk (.map [])))) =
        .ok (.bool false) := by
    intro c env
    rw [SpockIR.evalF, SpockIR.evalF, SpockIR.evalF]
    · rfl
    all_goals simp
  obtain ⟨v, hv, -, -⟩ := h 2 (ctxOf (program 0 (conj []) .stop .stop (conj []) false)) 0
    .empty (fun _ => none) (SpockIR.Env.new N) (.bool false)
    (Rel.ofEnv (EnvRel.empty N) tableIn_nil (Or.inl rfl)) (ir _ _)
  cases hv

end Pipeline.Proofs

#print axioms Pipeline.IR.verifyIR_sound
#print axioms Pipeline.Proofs.tokenRing33IR
#print axioms Pipeline.Proofs.paxosOneIR
#print axioms Pipeline.Proofs.memOnMap_rejected
#print axioms Pipeline.Proofs.mem_nonstrict_unsound
