import ParametricWitness
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem writesValid (m : Entries) (f : Fin width → Val) (t : Table m f)
    (ws : Updates) (valid : ∀ w ∈ ws, w.1 < width) :
    represented width (.map (ws.foldl applyWrite m)) := by
  induction ws generalizing m f with
  | nil => exact ⟨m,f,rfl,t⟩
  | cons w ws ih =>
    apply ih _ _ (t.store ⟨w.1,valid w List.mem_cons_self⟩ (tag w.2))
    exact fun a h => valid a (List.mem_cons_of_mem _ h)

theorem failed :
    Initialization target (represented width) ∧
    failsAt target 0 (.map before) (.map after) = true ∧
    ¬ Preservation target (represented width) := by
  have bad : failsAt target 0 (.map before) (.map after) = true := by decide +kernel
  have pre : represented width (.map before) :=
    writesValid _ _ (initialTable _ _) prefixWrites (by decide +kernel)
  exact ⟨base _ _,bad,(counterexample target bad).2.2.2 _ pre⟩

theorem replay :
    target.Violation history 0 ∧ replayErr target.model history = false ∧
    history[0]? = some (.map after) ∧ history[1]? = some (.map before) := by
  exact ⟨target.violation (by decide +kernel) (by decide +kernel),by decide +kernel,
    by decide +kernel,by decide +kernel⟩

#eval (width,history.length,target.source.frame.header.invs[0]?.map Frame.Ref.key)
#print axioms failed
#print axioms replay
run_cmd audit ``failed
run_cmd audit ``replay
end F0029.Induction.Run
