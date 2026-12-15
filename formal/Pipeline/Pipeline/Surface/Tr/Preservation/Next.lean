import Pipeline.Surface.Tr.Preservation.Actions
import Pipeline.Surface.Tr.FragmentComplete

/-!
# Experimental #249, the selected step

Use #248's independent request selection in the withMethods family.
The checker still owes the recorded types for guarded bodies. Retains
is #248's syntactic model assembly result, with no evaluation premise.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation
open _root_.Surface TypedTLA

variable {i : ImplItem} {src : Source} {st : Check.St} {id : Nat}
  {ss : List SStmt} {e : SExpr} {sp : Span}

theorem selected_block (v : Valid (Witness.withMethods i) "demo" src)
    (params : src.next.decl.params = []) (body : src.next.decl.body = .mk ss e sp)
    (no : st.effects = []) :
    stepActOf st .int src.next.resolved Γ true = blockTr Γ (Capture.stepCx st) 1000 ss e := by
  have role := (Witness.select_methods v).roles.next
  have checked : Cx.checkedState
      {st, unit := 0, key := "S::step", fn := "step", stack := ["step"]} src.next.decl =
        .ok (Capture.stepCx st) := by
    simp only [Cx.checkedState, no, List.isEmpty_nil, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Cx.bindState, params]
    cases src.next.decl.selfParam <;> rfl
  unfold stepActOf stepIn Binding.resolved
  rw [role.path]
  change (do
    let cx ← Cx.checkedState
      {st, unit := 0, key := "S::step", fn := src.next.decl.name.text,
       stack := [src.next.decl.name.text]} src.next.decl
    let .mk stmts tail _ := src.next.decl.body
    blockTr Γ cx 1000 stmts tail) = _
  rw [role.label, checked, body]
  rfl

theorem selected_step (v : Valid (Witness.withMethods i) "demo" src)
    (params : src.next.decl.params = []) (body : src.next.decl.body = .mk ss e sp)
    (layout : Witness.Action.Layout id (Capture.stepCx st))
    (form : Body id "n" (Capture.stepCx st) Γ 16 1000 ss e) :
    ∃ a, stepActOf st .int src.next.resolved Γ true = .ok a ∧ ∀ n,
      Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) a.a) := by
  have sel := Witness.select_methods v
  have role := sel.roles.next
  have l : Layout src.layout id (Capture.stepCx st) "n" := by
    refine ⟨sel.fields, ⟨layout.plain, ?_⟩, rfl⟩
    rw [sel.state]
    exact layout.slot
  obtain ⟨a, built, agree⟩ := form.preserves l
  refine ⟨a, ?_, fun n => ?_⟩
  · rw [selected_block (st := st) v params body layout.plain.effects]
    exact built
  · simp only [successors, run, role.path, entry, params, body]
    exact agree (RelatedEnv.start "n" n st)

/-- The same ordered observation on the assembled model whenever #248
has retained these requests in that checker state. -/
theorem retained_next {t : TFull} (v : Valid (Witness.withMethods i) "demo" src)
    (params : src.next.decl.params = []) (body : src.next.decl.body = .mk ss e sp)
    (layout : Witness.Action.Layout id (Capture.stepCx st))
    (form : Body id "n" (Capture.stepCx st) Γ 16 1000 ss e)
    (kept : Retains src st t) (ty : t.model.S = .int) (n : Int) :
    Same "n" (successors src (row "n" n)) (t.model.M.evA (targetEnv n) t.model.M.next) := by
  obtain ⟨a, built, eq⟩ := selected_step v params body layout form
  obtain ⟨_, b, _, _, _, next, _, _, model, _⟩ := kept
  rw [model]
  change Same _ _ (evalActionM elabCfg (targetEnv n) b.a)
  clear model
  generalize t.model.S = S at ty b next
  subst S
  obtain rfl := Except.ok.inj (next.symm.trans built)
  exact eq n

end Pipeline.Surface.Tr.Fragment.Preservation
