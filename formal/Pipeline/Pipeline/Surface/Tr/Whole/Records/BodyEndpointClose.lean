import Pipeline.Surface.Tr.Whole.Records.BodyEndpointBlock

/-! F0019, #440. A flattened conditional stamps the result type at
each nested conditional after all branch visits. Preserve prior slots
through these writes, including the specialized insert-if-new case. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Conditions
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory
open BodyHistory.Index (extent TypeTrail)
variable {b a z : St} {sites : Array Span}

private theorem loopTrail {α β : Type} {xs : List α} {init result : β}
    {step : α → β → M (ForInStep β)}
    (run : (forIn xs init step).run b = .ok (result,z))
    (keep : ∀ x acc s out t, (step x acc).run s = .ok (out,t) → TypeTrail s t) :
    TypeTrail b z := by
  induction xs generalizing b init with
  | nil => rw [List.forIn_nil] at run; cases run; exact .refl _
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,_,head,rest⟩ := bindRun run
    have first := keep _ _ _ _ _ head
    cases v with
    | done => cases rest; exact first
    | yield => exact first.trans (ih rest)

set_option maxHeartbeats 1200000 in
theorem Closing.trail (finish : Closing sites b z) : TypeTrail b z := by
  obtain ⟨first,vs,last,out,run⟩ := finish
  unfold close at run
  cases first <;> dsimp only at run
  all_goals
    obtain ⟨ty,_,join,post⟩ := bindRun run
    refine (loopTrail join ?_).trans ?_
    · intro x acc s out t step
      split at step <;> cases step <;> exact .refl _
    obtain ⟨_,_,start,done⟩ := bindRun post
    cases start
    split at done
    · obtain ⟨_,_,writes,last⟩ := bindRun done
      cases last
      rw [← Array.forIn_toList] at writes
      apply loopTrail writes
      intro sp acc s out t step
      obtain ⟨_,_,read,rest⟩ := bindRun step
      cases read
      repeat' first
        | split at rest
        | simp only [StateT.run_bind,StateT.run_set,StateT.run_pure,pure_bind] at rest
        | cases rest
      all_goals first
        | exact .refl _
        | exact ⟨Index.KeepsSlots.ofTables (Index.KeepsSlots.insert _ _ _) Index.keepSame,
            Index.PreservesTypes.plain (sp := sp) (t := ty) (.inl rfl) rfl rfl rfl rfl,
            Pass.ResFrame.same rfl rfl rfl⟩
        | rename_i k _
          exact ⟨Index.KeepsSlots.ofTables Index.keepSame (Index.KeepsSlots.insertIfNew _ _ _),
            Index.PreservesTypes.chain (sp := sp) (site := .expression) (owner := some k)
              (t := ty) (p := (k,s.cur,sp.lo,sp.hi)) (value := ty) rfl rfl rfl rfl,
            Pass.ResFrame.same rfl rfl rfl⟩
    · cases done; exact .refl _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.Conditions
