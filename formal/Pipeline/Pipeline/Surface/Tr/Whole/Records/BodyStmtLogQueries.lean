import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogTactic

/-! F0019, #440. Resolution history for checker queries. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

set_option maxHeartbeats 1800000

theorem Safe.unit : Safe (Check.unit) := by unfold Check.unit; check_log

theorem Safe.notePat a b : Safe (Check.notePat a b) := by unfold Check.notePat; check_log

theorem Safe.q a : Safe (Check.q a) := by unfold Check.q; check_log

theorem Safe.scopedPath a : Safe (Check.scopedPath a) := by unfold Check.scopedPath; check_log

theorem Safe.qualify a : Safe (Check.qualify a) := by unfold Check.qualify; check_log

theorem Safe.defOf a : Safe (Check.defOf a) := by unfold Check.defOf; check_log

theorem Safe.showTy (t : Check.Ty) : Safe (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals check_log

theorem Safe.showQ a : Safe (Check.showQ a) := by unfold Check.showQ; check_log

theorem Safe.scalarType? a : Safe (Check.scalarType? a) := by unfold Check.scalarType?; check_log

theorem Safe.bvWant a b c : Safe (Check.bvWant a b c) := by unfold Check.bvWant; check_log

theorem Safe.structFields a : Safe (Check.structFields a) := by unfold Check.structFields; check_log

theorem Safe.variantCtors a : Safe (Check.variantCtors a) := by unfold Check.variantCtors; check_log

theorem Safe.defName? a : Safe (Check.defName? a) := by unfold Check.defName?; check_log

theorem Safe.expectTy a b c : Safe (Check.expectTy a b c) := by unfold Check.expectTy; check_log

theorem Safe.bind a b c : Safe (Check.bind a b c) := by unfold Check.bind; check_log

theorem Safe.lookup a : Safe (Check.lookup a) := by unfold Check.lookup; check_log

theorem Safe.enter : Safe (Check.enter) := by unfold Check.enter; check_log

theorem Safe.leave : Safe (Check.leave) := by unfold Check.leave; check_log

theorem Safe.addRef a : Safe (Check.addRef a) := by unfold Check.addRef; check_log

theorem Safe.addStep a : Safe (Check.addStep a) := by unfold Check.addStep; check_log

theorem Safe.text (d : Nat) (e : Expr) : Safe (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; check_log; done)
          | (simp only [Check.boundText.text]; check_log)

theorem Safe.boundText a b : Safe (Check.boundText a b) := by unfold Check.boundText; check_log

theorem Safe.scope {α : Type} {f : M α} {locked r} (h : From locked r f) :
    From locked r (Check.scope f) := by unfold Check.scope; check_log

theorem Safe.collect {f : M Unit} {locked r} (h : From locked r f) :
    From locked r (Check.collect f) := by unfold Check.collect; check_log

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Safe (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> check_log

theorem Safe.finite a : Safe (Check.finite a) := by unfold Check.finite; check_log

theorem Safe.methodKey a b c : Safe (Check.methodKey a b c) := by unfold Check.methodKey; check_log

theorem Safe.structPattern a b c d e f : Safe (Check.structPattern a b c d e f) := by unfold Check.structPattern; check_log

theorem Safe.heads a : Safe (Check.heads a) := by unfold Check.heads; check_log

theorem Safe.uncoveredAt (n : Nat) ts rows : Safe (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> check_log

theorem Safe.uncovered xs ys : Safe (Check.uncovered xs ys) := by unfold Check.uncovered; check_log

theorem Safe.missing a b : Safe (Check.missing a b) := by unfold Check.missing; check_log

theorem Safe.exhaustive a b c : Safe (Check.exhaustive a b c) := by unfold Check.exhaustive; check_log

theorem Safe.usedCtor a : Safe (Check.usedCtor a) := by unfold Check.usedCtor; check_log

theorem Safe.usedCtorPath a : Safe (Check.usedCtorPath a) := by unfold Check.usedCtorPath; check_log

theorem Safe.needsContextAt (n : Nat) e : Safe (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> check_log

theorem Safe.needsContext a : Safe (Check.needsContext a) := by unfold Check.needsContext; check_log

theorem Safe.positional a : Safe (Check.positional a) := by unfold Check.positional; check_log

theorem Safe.derivedField a b : Safe (Check.derivedField a b) := by unfold Check.derivedField; check_log

theorem Safe.expectedV a b c : Safe (Check.expectedV a b c) := by unfold Check.expectedV; check_log

theorem Safe.pairCheckedV a b c : Safe (Check.pairCheckedV a b c) := by unfold Check.pairCheckedV; check_log


theorem resultRun {locked s t a b v}
    (run : (Check.resultTy a b).run s = .ok (v,t)) :
    Progress locked s t ∧ t.monoTypes.lookup ("$Result",[a,b]) = some v := by
  unfold Check.resultTy at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact ⟨.refl _,by assumption⟩
  · rename_i miss
    obtain ⟨_,m,left,run⟩ := bindRun run
    obtain ⟨_,z,right,run⟩ := bindRun run
    have kept := ((Safe.showTy a) locked s (.refl s) left).trans
      ((Safe.showTy b) locked m (.refl m) right)
    cases run
    exact kept.insert (k := ("$Result",[a,b])) (by
      cases h : s.monoTypes.lookup ("$Result",[a,b]) with
      | none => rfl
      | some x => exact (miss x h).elim)
      rfl (by apply sameFields <;> rfl)

theorem Safe.resultTy a b : Safe (Check.resultTy a b) := by
  intro locked r s pre v t run
  exact pre.trans (resultRun run).1

theorem Safe.discard {α : Type} {f : M α} {locked r} (h : From locked r f) :
    From locked r (discard f) := seq h (fun _ => ret)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
