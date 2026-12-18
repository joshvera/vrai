import Pipeline.Surface.Tr.Whole.Records.BodyReplayPredicate

/-! F0019, #440. Pair successful visits by binder occurrence, not by
checker depth or inferred destination. Range bounds keep their own
declaration context. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open BodyLimits (ScanCx Problem)
open Conditions (Part)
variable {c : ScanCx} {root : Expr} {p : Part} {child leaf : Child}
  {k j : Nat} {err : Problem}

/-- A quantified block contributes the let inputs and tail reached
inside its own scope on each pass. -/
theorem Replayed.binderPart (twice : Replayed c root) (hit : BinderVisit.CheckedPart root p) :
    match p with
    | .expr e => Replayed c e
    | .block t => ReplayedBlock c t := by
  obtain ⟨_,_,_,_,_,_,_,_,one,two,g,g',reg⟩ := twice
  obtain ⟨_,_,_,first,body,_⟩ := checkedBody one
  obtain ⟨_,_,_,second,body',_⟩ := checkedBody two
  obtain ⟨_,_,_,_,_,left,early,dest,_⟩ := hit reg.priorValid g body
  obtain ⟨_,_,_,_,_,right,late,dest',_⟩ := hit reg.valid g' body'
  cases p <;> exact reg.contents (left.contents early dest (.refl _) first body)
    (right.contents late dest' (.refl _) second body')

theorem Replayed.binderPath {g m} (twice : Replayed c root)
    (hc : Check.checkModel g m true = .ok c.st)
    (route : Requirements.BinderChild c root child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    (∃ i fuel e, i ≤ k ∧ Replayed c e ∧ ChildPath i (.job c fuel (.value e)) j leaf) ∨
      ∃ key u e adj fuel, c.st.boundExprs.get? key = some (e,u,adj) ∧
        ChildPath k (.job (endpoint c key u) fuel (.value e)) j leaf := by
  cases route with
  | value hit => exact .inl ⟨_,_,_,Nat.le_refl _,twice.binderPart hit,path⟩
  | item hit member =>
    have domain : Replayed c _ := twice.binderPart hit
    exact .inl ⟨_,_,_,Nat.le_refl _,domain.child (CheckedPiece.item .seq member),path⟩
  | expected hit =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact .inl ⟨_,_,_,Nat.le_refl _,twice.binderPart hit,tail⟩
  | block hit =>
    obtain ⟨_,_,_,lt,sub,tail⟩ := ReplayedBlock.descend (twice.binderPart hit) hc path gap
    exact .inl ⟨_,_,_,Nat.le_of_lt lt,sub,tail⟩
  | bound stored => exact .inr ⟨_,_,_,_,_,stored,path⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
