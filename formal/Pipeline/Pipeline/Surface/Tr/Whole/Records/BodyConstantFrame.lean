import Pipeline.Surface.Tr.Whole.Records.CheckerTables

/-! F0019, #440. Constants are installed once before type definitions.
A path can use the same row after header checking, both pending queues,
and the model pass. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Pass

namespace ConstantRows

variable {g : Graph} {m : String} {st : St}

theorem checked (hc : Check.checkModel g m true = .ok st) : Assigned st := by
  obtain ⟨w⟩ := checkedHistory hc
  obtain ⟨p⟩ := phases w
  have setup := p.setup
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at setup
  unfold declarations at setup
  obtain ⟨_,a,types,h⟩ := bindRun setup
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨_,c,givens,h⟩ := bindRun h
  obtain ⟨_,z,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,h⟩ := bindRun h
  obtain ⟨_,j,specs,finish⟩ := bindRun h
  have before : Assigned a := by
    unfold Assigned
    rw [(Safe.declareTypes _ (.refl _) types).constants]
    simp [BodyEntry.recordingStart]
  have pre := (Safe.checkGivens.progress givens).trans (Safe.defineTypes _ (.refl _) defs)
  have post : Progress true e p.declared :=
    ((Safe.declareDerived.progress derived).trans (Safe.declareSpecs.progress specs)).trans
      (Safe.defineConsts.progress finish)
  unfold Assigned
  rw [(intervals p).total.constants,((declare calls).after post).constants,pre.constants]
  exact declared before consts

theorem value {k} (hc : Check.checkModel g m true = .ok st)
    (found : st.consts.contains k = true) :
    ∃ row x, st.consts.get? k = some row ∧ row.value = some x := by
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?] at found
  obtain ⟨row,hit⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp (checked hc k row hit)
  exact ⟨_,_,hit,read⟩

end ConstantRows

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
