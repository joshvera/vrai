import Pipeline.Surface.Tr.Calls.Helpers
import Pipeline.Surface.Tr.SumsEven.Terms

/-! Bind the argument outside the function and the formal inside it.
The domain and body share the original recording state. -/

namespace Pipeline.Surface.Tr.SumsEven
open _root_.Surface TypedTLA RangeState

variable {p : Inputs} {st : Check.St}

open Fragment.Calls

-- Keep the unused fuel symbolic while reducing the parameter and block steps.
private theorem applicationAt (h : Tables p st) (k : Nat) :
    tr (k+13) .empty outer (caller st) call = .ok ⟨.bool,p.applied⟩ := by
  have a : Tables p (caller st).st := h
  have site : Resolved (caller st) (path "even" ⟨590,594⟩) ⟨590,601⟩ "even" p.helper 0 [.int] .bool :=
    ⟨h.noWant _ rfl _,a.lookup rfl h.callee,h.helper,rfl,rfl,h.signature,rfl,rfl⟩
  have tail : bindParams (k+9) .empty inner (caller st) (helperCx st) [] [] [] [] p.helper.body =
      .ok ⟨.bool,p.body⟩ := by
    unfold Inputs.helper bindParams trBlock
    exact h.helperBody (k := k)
  exact invoke (k := k+10) (args := [.mk none double]) site ⟨590,594⟩
    (bindNext (k := k+7) (a := .int) (slots := []) (own := enter (caller st) "even" 0)
      (x := ident "x" ⟨348,349⟩) (ty := ty "Int" ⟨351,354⟩) (sp := ⟨348,354⟩)
      (v := arg) (h.argument (k := k+2)) tail)

theorem Tables.application (h : Tables p st) :
    tr 993 .empty outer (caller st) call = .ok ⟨.bool,p.applied⟩ :=
  applicationAt h 980

theorem Tables.quantified (h : Tables p st) :
    tr 998 .empty RangeState.Closed (root st "t1") allEven = .ok ⟨.bool,p.universal⟩ := by
  have pat : (root st "t1").patTyRec (root st "t1").unit ⟨571,572⟩ = some .int := by
    simp only [Cx.patTyRec,root,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_of_isEmpty h.monoPat]
    exact h.pat
  have dom : binderDom 996 .empty RangeState.Closed (root st "t1") ⟨571,572⟩ (.in_ interval) =
      .ok (⟨.set .int,p.domain⟩,.int,false) := by
    unfold binderDom
    simp only [pat,h.rangeTerm]; rfl
  have q : trQuant 997 .empty RangeState.Closed (root st "t1") true [binder] [] call =
      .ok p.universal := by
    rw [trQuant.eq_def]
    simp only [binder,_root_.Surface.Pattern.sp,dom]
    change (do
      let b ← trQuant 996 .empty outer (caller st) true [] [] call
      pure (Tm.forallIn "t1.x" p.domain b)) = _
    rw [trQuant.eq_def]
    simp only [block h.application]; rfl
  unfold allEven
  rw [tr.eq_def]
  simp only [h.noWant (root st "t1") rfl,q]
  rfl

end Pipeline.Surface.Tr.SumsEven
