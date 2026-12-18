import Pipeline.Surface.Tr.Whole.Records.CheckerEndpointTypes

/-! F0019, #440. A successful check preserves occupied expression
slots even in the presence of conflicts. For a clean final read,
it also preserves each observed type up to literal narrowing and each
uncontested resolution at its original owner and span. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St V)
variable {κ : Type}

/-- A type slot can be narrowed after its first write. Preserve the
address in its own table, without identifying pre- and post-coercion
types or treating an ordinary entry as a specialized one. -/
def occupied (s : St) : Option String → Pass.NameSite → Prop
  | none, p => s.tyAt.get? p ≠ none
  | some key, p => s.monoTy.get? (key,p) ≠ none

def KeepsSlots (s : St) (later : Option String → Pass.NameSite → Prop) : Prop :=
  ∀ o p, occupied s o p → later o p

namespace KeepsSlots

variable {s t : St}

theorem refl (s : St) : KeepsSlots s (occupied s) := fun _ _ => id

theorem ofTables
    (plain : ∀ p, s.tyAt.get? p ≠ none → t.tyAt.get? p ≠ none)
    (mono : ∀ p, s.monoTy.get? p ≠ none → t.monoTy.get? p ≠ none) :
    KeepsSlots s (occupied t) := by
  intro o p
  cases o with
  | none => exact plain p
  | some key => exact mono (key,p)

variable [BEq κ] [Hashable κ] [LawfulBEq κ] (xs : Std.HashMap κ Check.Ty) (k : κ) (x : Check.Ty)

theorem insert : ∀ p, xs.get? p ≠ none → (xs.insert k x).get? p ≠ none := by
  intro p
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert]
  split <;> simp

theorem insertIfNew : ∀ p, xs.get? p ≠ none → (xs.insertIfNew k x).get? p ≠ none := by
  intro p
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew]
  split <;> simp

end KeepsSlots

theorem keepSame {κ : Type} [BEq κ] [Hashable κ] {xs : Std.HashMap κ Check.Ty} :
    ∀ p, xs.get? p ≠ none → xs.get? p ≠ none := fun _ => id

structure TypeTrail (s t : St) : Prop where
  occupied : KeepsSlots s (Index.occupied t)
  types : PreservesTypes (cells s) (cells t)
  resolutions : Pass.ResFrame s t

namespace TypeTrail
variable {s m t : St} {e : Expr} {d : Nat} {w : Option Check.Ty} {r v : V}

theorem refl (s : St) : TypeTrail s s := ⟨.refl s,.refl _,.refl _⟩

theorem trans (h : TypeTrail s m) (j : TypeTrail m t) : TypeTrail s t :=
  ⟨fun o p hit => j.occupied o p (h.occupied o p hit),h.types.trans j.types,h.resolutions.trans j.resolutions⟩

private theorem ofWrite (types : PreservesTypes (cells s) (cells t))
    (rest : KeepsSlots s (Index.occupied t) ∧ Pass.ResFrame s t) : TypeTrail s t :=
  ⟨rest.1,types,rest.2⟩

set_option maxHeartbeats 1600000 in
theorem inner {b} (body : (Check.exprBodyAt d e w).run b = .ok (r,s))
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (r,t)) : TypeTrail s t := by
  apply ofWrite (PreservesTypes.inner body run)
  rw [Check.exprInnerAt,StateT.run_bind,body,okBind] at run
  clear body
  repeat' first
    | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
        pure_bind,Check.unit] at run
    | split at run
    | cases run
  all_goals refine ⟨?_,Pass.ResFrame.same rfl rfl rfl⟩
  all_goals apply KeepsSlots.ofTables <;> first | exact keepSame | exact KeepsSlots.insert _ _ _

set_option maxHeartbeats 1600000 in
theorem expected (run : (Check.expectedV e r w).run s = .ok (v,t)) : TypeTrail s t := by
  apply ofWrite (PreservesTypes.expected run)
  cases w with
  | none => cases run; exact ⟨.refl _,.refl _⟩
  | some ty =>
    have ok := (BodyExpr.expectedResult run).1 ty rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals refine ⟨?_,Pass.ResFrame.same rfl rfl rfl⟩
    all_goals apply KeepsSlots.ofTables <;> first | exact keepSame | exact KeepsSlots.insert _ _ _

end TypeTrail
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
