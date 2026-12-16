import Pipeline.Surface.Tr.Preservation.SelectorControl
import Pipeline.Surface.Tr.Preservation.PureDecl
import Pipeline.Surface.Tr.Preservation.SelectedForest
import Pipeline.Surface.Tr.Preservation.ForestStep

/-! # Experimental #249, selection on relocated declarations and forests -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
open LexicalGuard LexicalGuard.Returns
open ReceiverSafety.Flat.Recursive.ChoiceOutcomes

/-- At the same relocated sites, the initializer changes the verdict.
Both translations are checked at the alternate entry and model. -/
theorem placement :
    let g := fun c => extended.atDecl stretched ⟨93,238⟩ ⟨140,237⟩ near c 1 4 other
    (∃ t, accept (g (-1)) other.key = .ok t ∧ Pipeline.SafeC t.model.M) ∧
    (∃ t, accept (g 0) other.key = .ok t ∧ ¬ Pipeline.SafeC t.model.M) := by
  intro g
  obtain ⟨⟨s,v⟩,⟨u,w⟩,_⟩ := valid_decls other
  let d := {BlockAt.Outer.standard with selection := other}
  obtain ⟨t,a,_,_,_,_,_,_,_,safe⟩ := safe_file (r := extended) (p := near) (d := d)
    (o := 42) (h := .standard) (m := stretched) (u := ⟨93,238⟩) (z := ⟨140,237⟩) v
  obtain ⟨t',b,_,_,_,_,bad⟩ := unsafe_file (r := extended) (p := near) (d := d)
    (o := 42) (h := .standard) (m := stretched) (u := ⟨93,238⟩) (z := ⟨140,237⟩) w
  obtain ⟨_,_,_,_,_,_,_,left,_⟩ := a.accepted
  obtain ⟨_,_,_,_,_,_,_,right,_⟩ := b.accepted
  exact ⟨⟨t,left,safe⟩,⟨t',right,bad⟩⟩

/-- A wrong singleton label list is still rejected under the new key. -/
theorem selected_labels :
    let g := graphAt other [] (choice liftSteps)
    SelectedForest g other.key (fun n => gate n 1 1 [n+2] ++ [7,7]) 7 19 ∧
      ¬ SelectedForest g other.key (fun _ => [7]) 3 9 := by
  obtain ⟨_,yes,_,no⟩ := selected_control other
  exact ⟨yes,no⟩

/-- Ordered duplicates survive a masked child and a guard error. The
error bit distinguishes the two on the same accepted model. -/
theorem forest_budget :
    let g := graphAt other [] (choice liftSteps)
    bounded g "demo" = none ∧ ∃ t, accept g other.key = .ok t ∧
      t.model.M.evA (targetEnv (SpockIR.i64max-1)) t.model.M.next = ([.int 7,.int 7],false) ∧
      t.model.M.evA (targetEnv SpockIR.i64max) t.model.M.next = ([.int 7,.int 7],true) := by
  intro g
  obtain ⟨_,_,t,_,_,ok,_,stable⟩ := forestJointControl other
  obtain ⟨_,_,_,masked,failed,same⟩ := stable 19 (by decide)
  exact ⟨by decide +kernel,t,ok,(same _).symm.trans masked,(same _).symm.trans failed⟩

/-- The receiver conjunction uses the supplied lookup table only. -/
theorem forest_pair :
    ForestStep.Matches other ForestStep.positive 1 ([0,2,0].map (row "n"),false) ∧
    ForestStep.Matches other ForestStep.failing 1 ([0,0].map (row "n"),true) ∧
    ForestStep.Matches other ForestStep.failing 2 ([0,0].map (row "n"),false) :=
  ⟨(ForestStep.receiver_control other).2.1, ForestStep.error_control other⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
