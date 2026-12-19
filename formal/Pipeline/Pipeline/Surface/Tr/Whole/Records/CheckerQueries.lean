import Pipeline.Surface.Tr.Whole.Records.CheckerTactic

/-! Checker queries, recording writes and scoped calls. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

set_option maxHeartbeats 1500000

theorem Safe.unit : Safe (Check.unit) := by
  unfold Check.unit
  checker_effect

theorem Safe.noteRes a b : Safe (Check.noteRes a b) := by
  intro lock r s pre v t run
  cases v
  apply pre.trans
  have frame := ResFrame.note run
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | solve | cases run
    <;> exact ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,
      .same rfl rfl,id,(fun _ => .same rfl rfl rfl rfl rfl rfl rfl),.same rfl rfl,frame,rfl,.same rfl,.same rfl rfl,.same rfl rfl rfl,fun _ => .same rfl⟩

theorem Safe.notePat a b : Safe (Check.notePat a b) := by
  intro lock r s pre v t run
  cases v
  apply pre.trans
  have frame := BodyQuant.PatternTrail.note run
  simp only [Check.notePat,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | solve | cases run
    <;> exact ⟨.same rfl rfl rfl (fun _ => ⟨rfl,rfl⟩) rfl rfl rfl rfl,rfl,
      .same rfl rfl,id,(fun _ => .same rfl rfl rfl rfl rfl rfl rfl),.same rfl rfl,.same rfl rfl rfl,rfl,.same rfl,.same rfl rfl,frame,fun _ => .same rfl⟩

theorem Safe.q a : Safe (Check.q a) := by
  unfold Check.q
  checker_effect

theorem Safe.scopedPath a : Safe (Check.scopedPath a) := by
  unfold Check.scopedPath
  checker_effect

theorem Safe.qualify a : Safe (Check.qualify a) := by
  unfold Check.qualify
  checker_effect

theorem Safe.defOf a : Safe (Check.defOf a) := by
  unfold Check.defOf
  checker_effect

theorem Safe.showTy (t : Check.Ty) : Safe (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy]
  all_goals checker_effect

theorem Safe.showQ a : Safe (Check.showQ a) := by
  unfold Check.showQ
  checker_effect

theorem Safe.scalarType? a : Safe (Check.scalarType? a) := by
  unfold Check.scalarType?
  checker_effect

theorem Safe.bvWant a b c : Safe (Check.bvWant a b c) := by
  unfold Check.bvWant
  checker_effect

theorem Safe.structFields a : Safe (Check.structFields a) := by
  unfold Check.structFields
  checker_effect

theorem Safe.variantCtors a : Safe (Check.variantCtors a) := by
  unfold Check.variantCtors
  checker_effect

theorem Safe.defName? a : Safe (Check.defName? a) := by
  unfold Check.defName?
  checker_effect

theorem Safe.expectTy a b c : Safe (Check.expectTy a b c) := by
  unfold Check.expectTy
  checker_effect

theorem Safe.bind a b c : Safe (Check.bind a b c) := by
  unfold Check.bind
  checker_effect

theorem Safe.lookup a : Safe (Check.lookup a) := by
  unfold Check.lookup
  checker_effect

theorem Safe.enter : Safe (Check.enter) := by
  unfold Check.enter
  checker_effect

theorem Safe.leave : Safe (Check.leave) := by
  unfold Check.leave
  checker_effect

theorem Safe.addRef a : Safe (Check.addRef a) := by
  unfold Check.addRef
  checker_effect

theorem Safe.addStep a : Safe (Check.addStep a) := by
  unfold Check.addStep
  checker_effect

theorem Safe.text (d : Nat) (e : Expr) : Safe (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct <;>
    first | (rw [Check.boundText.text]; checker_effect; done)
          | (simp only [Check.boundText.text]; checker_effect)

theorem Safe.boundText a b : Safe (Check.boundText a b) := by
  unfold Check.boundText
  checker_effect

theorem Safe.scope {α : Type} {f : M α} {b r} (h : From b r f) :
    From b r (Check.scope f) := by
  unfold Check.scope
  checker_effect

theorem Safe.withBody {α : Type} {x} {f : M α} {b r} (h : From b r f) :
    From b r (Check.withBody x f) := by
  unfold Check.withBody
  checker_effect

theorem Safe.withSelfTy {α : Type} {x} {f : M α} {b r} (h : From b r f) :
    From b r (Check.withSelfTy x f) := by
  unfold Check.withSelfTy
  checker_effect

theorem Safe.withSubst {α : Type} {x} {f : M α} {b r} (h : From b r f) :
    From b r (Check.withSubst x f) := by
  unfold Check.withSubst
  checker_effect

theorem underDeclaration {α : Type} {u sub} {f : M α} {b r}
    (h : From b {r with cur := u} f) : From b r (Check.inDeclaration u sub f) := by
  unfold Check.inDeclaration
  apply read
  intro s pre
  apply seq
  · checker_effect
  intro _
  apply seq
  · apply attempt
    · apply underUnit
      apply Safe.withSubst
      apply Safe.withSelfTy
      apply Safe.withBody
      exact h
    · checker_effect
  · checker_effect

theorem Safe.inDeclaration {α : Type} {u sub} {f : M α} {b r} (h : ∀ z : St, z.cur = u → From b z f) :
    From b r (Check.inDeclaration u sub f) := by
  unfold Check.inDeclaration
  checker_effect

theorem Safe.collect {f : M Unit} {b r} (h : From b r f) :
    From b r (Check.collect f) := by
  unfold Check.collect
  checker_effect

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Safe (Check.finite.go t xs n) := by
  induction n generalizing t xs <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> checker_effect

theorem Safe.finite a : Safe (Check.finite a) := by
  unfold Check.finite
  checker_effect

theorem Safe.methodKey a b c : Safe (Check.methodKey a b c) := by
  unfold Check.methodKey
  checker_effect

theorem Safe.structPattern a b c d e f : Safe (Check.structPattern a b c d e f) := by
  unfold Check.structPattern
  checker_effect

theorem Safe.heads a : Safe (Check.heads a) := by
  unfold Check.heads
  checker_effect

theorem Safe.uncoveredAt (n : Nat) ts rows : Safe (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> checker_effect

theorem Safe.uncovered xs ys : Safe (Check.uncovered xs ys) := by
  unfold Check.uncovered
  checker_effect

theorem Safe.missing a b : Safe (Check.missing a b) := by
  unfold Check.missing
  checker_effect

theorem Safe.exhaustive a b c : Safe (Check.exhaustive a b c) := by
  unfold Check.exhaustive
  checker_effect

theorem Safe.usedCtor a : Safe (Check.usedCtor a) := by
  unfold Check.usedCtor
  checker_effect

theorem Safe.usedCtorPath a : Safe (Check.usedCtorPath a) := by
  unfold Check.usedCtorPath
  checker_effect

theorem Safe.needsContextAt (n : Nat) e : Safe (Check.needsContextAt n e) := by
  induction n generalizing e <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> checker_effect

theorem Safe.needsContext a : Safe (Check.needsContext a) := by
  unfold Check.needsContext
  checker_effect

theorem Safe.positional a : Safe (Check.positional a) := by
  unfold Check.positional
  checker_effect

theorem Safe.derivedField a b : Safe (Check.derivedField a b) := by
  unfold Check.derivedField
  checker_effect

theorem Safe.expectedV a b c : Safe (Check.expectedV a b c) := by
  unfold Check.expectedV
  checker_effect

theorem Safe.pairCheckedV a b c : Safe (Check.pairCheckedV a b c) := by
  unfold Check.pairCheckedV
  checker_effect

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
