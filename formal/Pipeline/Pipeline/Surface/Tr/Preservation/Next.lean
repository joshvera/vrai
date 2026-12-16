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

namespace Cases
open Witness (ident withMethods)

/-- Keep the declaration spans fixed while varying the model token and
the source path. Validity and acceptance remain separate obligations. -/
structure InputFile where
  entry : String
  key : String
  nonempty : entry.isEmpty = false
  word : identifier key = true
  width : key.utf8ByteSize = 4
  shortName : short key = true

def InputFile.demo : InputFile := ⟨"capture.spock","demo",rfl,rfl,rfl,rfl⟩

private def modelAt (key : String) := { Witness.model with name := ident key 372 }

def sourceAt (req : InputFile) (i : ImplItem) : SourceFile :=
  let f := Witness.fileOf i
  { f with path := req.entry, ast := ⟨f.ast.items.map fun
      | .model _ => .model (modelAt req.key)
      | item => item⟩ }

def methodsAt (req : InputFile) (i : ImplItem) : Graph :=
  ⟨req.entry, ".", [req.key], [(req.key,none)], [sourceAt req i]⟩

private theorem model_wf (req : InputFile) (i : ImplItem) :
    wellFormed (methodsAt req i) = wellFormed (withMethods i) := by
  simp only [wellFormed,methodsAt,sourceAt,Witness.fileOf,withMethods,List.getElem_cons_zero,
    List.map_cons,List.map_nil,req.nonempty,beq_self_eq_true]
  -- The only changed item is the final model. Its first child is the name.
  congr 8
  conv => lhs; whnf; pattern _ :: _; arg 1; whnf
  simp only [modelAt, ident, req.word, req.width]
  rfl

theorem read_methods_at (req : InputFile) (i : ImplItem) :
    read (methodsAt req i) req.key = read (withMethods i) "demo" := by
  have same (fs) : requests fs Witness.spec (modelAt req.key) = requests fs Witness.spec Witness.model := by
    unfold requests
    simp only [modelAt,ident,req.shortName]
    rfl
  simp only [read,methodsAt,sourceAt,Witness.fileOf,withMethods,List.getElem_cons_zero,List.map_cons,
    List.map_nil,List.filterMap_cons,List.filterMap_nil,List.flatMap_cons,List.flatMap_nil]
  simp only [same,show (modelAt req.key).name.text = req.key from rfl,beq_self_eq_true,
    List.mapM_cons,List.mapM_nil]
  rfl

/-- The reader selects the same source even when the method sites move.
This does not transport a checker run. -/
theorem bounded_methods (req : InputFile) (i : ImplItem) :
    bounded (methodsAt req i) req.key = bounded (withMethods i) "demo" := by
  simp only [bounded,read_methods_at,model_wf]

theorem method_template {req i src} (v : Valid (methodsAt req i) req.key src) :
    Valid (withMethods i) "demo" src := by
  rwa [← bounded_iff, bounded_methods, bounded_iff] at v

end Cases

open Cases
variable {req : InputFile} {i : ImplItem} {src : Source} {st : Check.St} {id : Nat}
  {ss : List SStmt} {e : SExpr} {sp : Span}

theorem selected_block (v : Valid (methodsAt req i) req.key src)
    (params : src.next.decl.params = []) (body : src.next.decl.body = .mk ss e sp)
    (no : st.effects = []) :
    stepActOf st .int src.next.resolved Γ true = blockTr Γ (Capture.stepCx st) 1000 ss e := by
  have role := (Witness.select_methods (method_template v)).roles.next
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

theorem selected_step (v : Valid (methodsAt req i) req.key src)
    (params : src.next.decl.params = []) (body : src.next.decl.body = .mk ss e sp)
    (layout : Witness.Action.Layout id (Capture.stepCx st))
    (form : Body id "n" (Capture.stepCx st) Γ 16 1000 ss e) :
    ∃ a, stepActOf st .int src.next.resolved Γ true = .ok a ∧ ∀ n,
      Same "n" (successors src (row "n" n)) (evalActionM elabCfg (targetEnv n) a.a) := by
  have sel := Witness.select_methods (method_template v)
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
theorem retained_next {t : TFull} (v : Valid (methodsAt req i) req.key src)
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
