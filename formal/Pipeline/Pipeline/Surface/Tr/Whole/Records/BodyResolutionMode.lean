import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue

/-! F0019, #440. The resolution owner at a path write agrees with the
owner of its post-expectedV type slot, even through lazy constants. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (M St Res V)
open BodyHistory BodyHistory.Pass

namespace PathVisit
def owner (a : St) := (a.within,a.inMono || a.synthetic)
def Preserves {α} (f : M α) := ∀ {s v t}, f.run s = .ok (v,t) → owner t = owner s

variable {d : Nat} {s z : St} {sp : Span} {v : V}

theorem resOwner {r} (h : (Check.noteRes sp r).run s = .ok ((),z)) :
    owner z = owner s := by
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at h
  repeat' first | split at h | solve | cases h; rfl

theorem inDecl {α} {u sub} {f : M α} : Preserves (Check.inDeclaration u sub f) := by
  intro b x t run
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,_⟩,_,last⟩ := bindResult run
  cases last
  rfl

theorem constOwner {key} : Preserves (Check.constTyAt d key sp) := by
  intro b x t run
  cases d with
  | zero => rw [Check.constTyAt] at run; contradiction
  | succ d =>
    rw [Check.constTyAt.eq_def] at run
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · cases run; rfl
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · obtain ⟨_,_,bad,_⟩ := bindRun run; contradiction
    rw [StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · rw [StateT.run_bind,StateT.run_modify,pure_bind] at run
      obtain ⟨_,_,hit,rest⟩ := bindRun run
      cases rest
      have same := inDecl hit
      exact same
    contradiction

set_option maxHeartbeats 1500000
theorem innerOwner {e w a}
    (body : (Check.exprBodyAt d e w).run s = .ok (v,a))
    (run : (Check.exprInnerAt (d+1) e w).run s = .ok (v,z)) : owner z = owner a := by
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  cases mono : a.inMono <;> cases syn : a.synthetic <;> cases active : a.record
  all_goals repeat' first
    | simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        pure_bind, Check.unit,mono,syn,active,Bool.not_false,Bool.not_true,Bool.true_or,
        Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    | split at run
    | cases run
  all_goals simp [owner,mono,syn]

theorem expectedOwner {e w y} (run : (Check.expectedV e v w).run s = .ok (y,z)) :
    owner z = owner s := by
  have compatible := (BodyExpr.expectedResult run).1
  cases w with
  | none => cases run; rfl
  | some t =>
    have ok := compatible t rfl
    simp only [Check.expectedV,Check.expectTy,ok,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run; rfl
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      repeat' first | split at final | cases final
    all_goals rfl

theorem returns {α} (x : α) : Preserves (pure x) := by
  intro s v t h
  cases h
  rfl

theorem afterConst {α} {k : Check.Ty → M α} {key} (next : ∀ ty, Preserves (k ty)) :
    Preserves (Check.constTyAt d key sp >>= k) := by
  intro b x z run
  obtain ⟨t,_,first,last⟩ := bindRun run
  exact (next t last).trans (constOwner first)

end PathVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
