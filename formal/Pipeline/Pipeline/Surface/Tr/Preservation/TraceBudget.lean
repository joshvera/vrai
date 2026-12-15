import Pipeline.Surface.Tr.Preservation.BodyBudget
import Pipeline.Surface.Tr.Preservation.BudgetConsumers

/-! # Experimental F0019, sufficient budgets from the recorded step

The checker trace supplies one Body at the actual depth and fuel. The
budget argument works for every such trace, including local bindings.
For guarded choices below, only the source shape and validity are inputs.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface TypedTLA
open ReceiverSafety.Flat.Recursive

/-- One accepted target and one pair of least Body indices. For a given
translation fuel, the translated action is shared by all source depths. -/
def BudgetAgreement (req : InputFile) (ss : List SStmt) (e : SExpr) (ps : TypeWrites) (xs : LocalWrites)
    (src : Source) (t : TFull) : Prop :=
  Corresponds (name := req.key) (graphAt req ss e) src ps t ∧
  ∃ last id D K, Front.run (graphAt req ss e) req.key = .ok last ∧ last.stateTy = some (.def_ id) ∧
    Recorded id last ps ∧ Dispatch last ∧ Mixed.Names (Capture.stepCx last) xs ∧
    Layout src.layout id (Capture.stepCx last) "n" ∧ Retains src last t ∧
    D ≤ 16 ∧ K ≤ 1000 ∧
    (∀ d k, Body id "n" (Capture.stepCx last) Γ d k ss e ↔ D ≤ d ∧ K ≤ k) ∧
    (∀ d k, D ≤ d → K ≤ k → Preserves src.layout d k Γ (Capture.stepCx last) "n" ss e) ∧
    ∀ k, K ≤ k → ∃ a : Step, blockTr Γ (Capture.stepCx last) k ss e = .ok a ∧
      ∀ n : Int, evalActionM elabCfg (targetEnv n) a.a = t.model.M.evA (targetEnv n) t.model.M.next ∧
        ∀ d, D ≤ d →
          execute src.layout d (receiver "n" n) ss e = successors src (row "n" n) ∧
          Same "n" (execute src.layout d (receiver "n" n) ss e)
            (evalActionM elabCfg (targetEnv n) a.a)

theorem Trace.allBudgets {req : InputFile} {ss e ps xs} {src : Source} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) : ∃ t, BudgetAgreement req ss e ps xs src t := by
  obtain ⟨last,id,front,state,layout,reads,_,_,_,disp,locals,_⟩ := trace.front v
  obtain ⟨t,c⟩ := trace.accepted v
  refine ⟨t,c,?_⟩
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,_,retained⟩ := c
  have ident : other = last := Except.ok.inj (run.symm.trans front)
  subst other
  have sel := Witness.select_methods (i := implementation ss e) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have base := trace.form reads.1 disp locals
  obtain ⟨D,K,cost⟩ := base.budgets
  obtain ⟨depth,fuel⟩ := (cost 16 1000).mp base
  have forms := fun d k hd hk => ((cost d k).mpr ⟨hd,hk⟩).preserves l
  refine ⟨last,id,D,K,front,state,reads,disp,locals,l,kept,depth,fuel,cost,forms,?_⟩
  intro k hk
  obtain ⟨a,hit,atK⟩ := forms 16 k depth hk
  refine ⟨a,hit,?_⟩
  intro n
  have env := RelatedEnv.start "n" n last
  have fixed := atK env
  rw [← selected_execute (ss := ss) (e := e) v n] at fixed
  refine ⟨NestedExample.Budget.uniqueTarget fixed (retained n),?_⟩
  intro d hd
  obtain ⟨b,tr,atD⟩ := forms d k hd hk
  have eq : b = a := Except.ok.inj (tr.symm.trans hit)
  subst b
  exact ⟨FlatBudget.uniqueSource (atD env) fixed,atD env⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
