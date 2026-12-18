import Pipeline.Surface.Tr.Whole.Records.BodyStmtTagTable

/-! F0019, #440. Preserve constructor name uniqueness through defineTypes.
The field and alias elaborators can allocate nested types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
open _root_.Surface
open _root_.Surface.Check (M)
open BodyExpr.Lexical (Keeps seq ret)

theorem Safe.inUnit {α : Type} {i} {f : M α} (inside : Keeps Valid f) :
    Keeps Valid (Check.inUnit i f) := by
  intro s pre a t run
  obtain ⟨u,body,rfl⟩ := BodyHistory.Pass.inUnitEffect run
  exact inside (s := {s with cur := i}) (t := u) pre body

theorem Safe.unit : Keeps Valid Check.unit := by
  intro s pre a t run
  cases run
  exact pre

theorem Safe.q {name} : Keeps Valid (Check.q name) := by
  intro s pre a t run
  cases run
  exact pre

open Lean Elab Tactic in
elab "tag_effect" : tactic => do
  let g ← getMainGoal
  BodyExpr.Lexical.preserveProof ((``Valid).getPrefix ++ `Safe) (fun goal => goal.assumption) g
  replaceMainGoal []

theorem Safe.fields {ds} (ty : ∀ te, Keeps Valid (Check.ty te)) :
    Keeps Valid (Check.fields ds) := by
  unfold Check.fields
  tag_effect

set_option maxHeartbeats 1200000 in
theorem defineTypes (ty : ∀ te, Keeps Valid (Check.ty te))
    (named : ∀ n, Keeps Valid (Check.namedType n)) : Keeps Valid Check.defineTypes := by
  unfold Check.defineTypes
  apply BodyExpr.Lexical.read
  intro s pre
  refine seq (BodyExpr.Lexical.loop ?_) (fun _ => ret)
  intro u _
  refine seq (Safe.inUnit ?_) (fun _ => ret)
  apply seq Safe.unit
  intro file
  refine seq (BodyExpr.Lexical.loop ?_) (fun _ => ret)
  intro item _
  cases item <;> try exact ret
  case struct x =>
    apply BodyExpr.Lexical.read
    intro st _
    apply seq Safe.q
    intro key
    split
    · rename_i id _
      apply seq (Safe.fields ty)
      intro fields
      apply seq
      · intro st before v t run
        cases run
        exact before.replace (i := id) (kind := .struct fields) trivial rfl
      intro _
      tag_effect
    · exact ret
  case type x =>
    dsimp only
    split
    · exact ret
    split
    · rename_i ds _
      apply BodyExpr.Lexical.read
      intro st _
      apply seq Safe.q
      intro key
      split
      · rename_i id _
        rw [← bind_assoc]
        refine seq (install id ?_ (direct x.name id ds)) (fun _ => ret)
        tag_effect
      · exact ret
    · tag_effect
    · exact ret

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs.Tags
