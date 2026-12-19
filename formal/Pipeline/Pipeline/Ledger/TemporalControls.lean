import Pipeline.Ledger.TemporalCheck

/-! Breaking controls for each obligation. Each example is checked by the kernel. -/

namespace Pipeline.Ledger.Temporal.Controls
open TypedTLA

private def chain : System Nat :=
  ⟨[0], fun | 0 => [1] | 1 => [1, 2] | _ => []⟩

private def atState (p s : Nat) := decide (s = p)

/-- Both paths to 2 must count. The second one lost its signature. Even a
cover that omits exactly that product node cannot justify the formula. -/
theorem merged_histories :
    let signed : Request Nat := .past 2 (.once 1)
    let bypass := { chain with next := fun s => if s = 0 then [1, 2] else chain.next s }
    let good := [(0, false), (1, true), (2, true)]
    signed.verify atState chain good = true ∧
    signed.verify atState bypass good = false ∧
    signed.verify atState bypass ((2, false) :: good) = false := by decide

/-- A later true observation does not undo an earlier false one. -/
theorem historical :
    let r : Request (Nat → Bool) := .past (atState 2) (.historically (fun s => s != 1))
    r.verify id chain [(0, true), (1, false), (2, false)] = false ∧
    r.verify id ⟨[0], fun _ => [2]⟩ [(0, true), (2, true)] = true := by decide

/-- A witness at zero suffices only while the left operand keeps holding.
At the witness itself the left operand need not hold. -/
theorem interrupted :
    let good : Request (Nat → Bool) := .past (atState 2) (.since (fun s => s != 0) (atState 0))
    let bad : Request (Nat → Bool) := .past (atState 2) (.since (atState 2) (atState 0))
    good.verify id chain [(0, true), (1, true), (2, true)] = true ∧
    bad.verify id chain [(0, true), (1, false), (2, false)] = false := by decide

/-- Stuttering at 1 retains the test on 0. Moving to 2 reads 1. -/
theorem previous :
    let c := [(0, false), (1, true), (2, false)]
    (Request.past 1 (.prevDistinct 0)).verify atState chain c = true ∧
    (Request.past 2 (.prevDistinct 0)).verify atState chain c = false ∧
    (Request.past 0 (.prevDistinct 0)).verify atState chain c = false := by decide

/-- A self-loop spends no change. A second bad route or a non-goal
dead end prevents universal discharge. Check triggers beyond init. -/
theorem response :
    let c := [(0, false), (1, false), (2, false)]
    (Request.deadline 2 0 2).verify atState chain c = true ∧
    (Request.deadline 1 0 2).verify atState chain c = false ∧
    (Request.deadline 0 1 2).verify atState chain c = false ∧
    (Request.deadline 0 2 2).verify atState chain c = true ∧
    (Request.deadline 2 2 0).verify atState chain c = false ∧
    (Request.deadline 2 0 2).verify atState
      ⟨[0], fun s => if s = 0 then [1, 2] else []⟩ c = false := by decide

private def loopModel : Model :=
  { init := .ret (.boolLit true), next := .ret (.var "self"), invs := [] }

private def broken : Expr := .eq (.div (.intLit 1) (.intLit 0)) (.intLit 1)

/-- Even a false guard must not mask an undefined monitor input. An empty
initial list and a faulting next also cannot pass. -/
theorem undefined :
    let c := [(Val.bool true, false)]
    let ok : Request Expr := .past (.boolLit false) (.once (.boolLit false))
    check loopModel id ok c = true ∧
    check loopModel id (.past (.boolLit false) (.once broken)) c = false ∧
    check loopModel id (.deadline 1 broken (.boolLit true)) c = false ∧
    check { loopModel with init := .any [] } id ok c = false ∧
    check { loopModel with next := .ret broken } id ok c = false := by decide

end Pipeline.Ledger.Temporal.Controls
