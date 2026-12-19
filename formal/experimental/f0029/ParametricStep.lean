import ParametricBase
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

-- A forbidden pair either survives from the previous state or uses
-- the written index. Instantiate universal guards at both endpoints.
macro "preserve_pair " old:ident ok:ident : tactic => `(tactic| (
  intro i j conflict
  obtain ⟨hi,hj⟩ := conflict
  unfold write at hi hj
  split at hi <;> split at hj
  all_goals first
  | exact $old i j ⟨hi,hj⟩
  | solve | simp at hi
  | solve | simp at hj
  | (have gi := ($ok).2 i
     have gj := ($ok).2 j
     simp_all)
  | skip))

run_cmd do
  let (code,count) ← Lean.ofExcept (generate checked true)
  Lean.logInfo m!"{count} quantified preservation obligations"
  for line in code.take count do
    Lean.logInfo line
    Columns.elaborate [line]
  Columns.elaborate (code.drop count)

theorem everySize (n : Nat) (pos : 0 < n) :
    ∃ c : Checked (graphAt n) request.2, c.source.size = n ∧ Exact c ∧ Result c := by
  obtain ⟨preserve,localSafe⟩ := step n pos
  exact ⟨instanceAtSize n pos,instanceSize n pos,exactAt n pos,
    conclude _ (selectedAt n) (base n pos) preserve localSafe⟩

-- Give the actual predicate on the represented table at each reachable
-- state. Reachability agrees for the checked core and the raw source.
theorem holds (n : Nat) (pos : 0 < n) {v : Val}
    (reach : Reachable (instanceAtSize n pos).source.starts (instanceAtSize n pos).source.follows v) :
    ∃ m f, v = .map m ∧ Table m f ∧ @invariant n f := by
  have a : assertion (instanceAtSize n pos) (represented n) v := by
    induction reach with
    | init hi =>
      have ok := (base n pos).1
      simp only [startsOK,Bool.and_eq_true,List.all_eq_true] at ok
      exact ⟨(base n pos).2 _ hi,ok.2 _ hi⟩
    | step _ move prev =>
      rcases move with h | rfl
      · exact (step n pos).1 _ prev _ h
      · exact prev
  obtain ⟨⟨m,f,rfl,t⟩,obs⟩ := a
  exact ⟨m,f,rfl,t,(reads n pos m f t).mp obs⟩

theorem singleton : Result (instanceAtSize 1 (by decide)) := by
  obtain ⟨c,_,_,h⟩ := everySize 1 (by decide)
  rwa [Option.some.inj ((admitted 1 (by decide)).symm.trans h.checked)]

-- Recover the selected input itself, including its actual checker output.
theorem anchor : Result checked := by
  have ex : ∃ c : Checked (graphAt header.labels.length) request.2, Result c := by
    obtain ⟨c,_,_,h⟩ := everySize header.labels.length (by decide +kernel)
    exact ⟨c,h⟩
  rw [original] at ex
  obtain ⟨c,h⟩ := ex
  rwa [Option.some.inj ((produce_complete checked).symm.trans h.checked)]

#print axioms everySize
#print axioms holds
#print axioms singleton
#print axioms anchor
run_cmd audit ``everySize
run_cmd audit ``holds
run_cmd audit ``singleton
run_cmd audit ``anchor
end F0029.Induction.Run
