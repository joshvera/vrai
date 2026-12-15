import Pipeline.Surface.Tr.Preservation.Witness
import Pipeline.Surface.Tr.Preservation.Readings

/-!
# Experimental #249, guarded steps on the accepted model

Thread the initializer, step and predicate passes, then let #248 finish
the request writes and select the actual declarations. The final result
compares raw next outcomes, before constraints or error expansion.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface Inventory
open Capture (start allowed safe stepCx)
open Witness (fileOf select_methods)

variable {ss : List SStmt} {e : SExpr} {ps : TypeWrites} {xs : LocalWrites} {src : Source}

private theorem initial_form : Extended (start "val") :=
  .inl ⟨.literal Capture.init rfl (sp := ⟨70,84⟩) rfl⟩

private theorem predicates : ∀ h ∈ [allowed,safe], Extended h := by
  refine List.forall_mem_cons.mpr ⟨?_,List.forall_mem_singleton.mpr ?_⟩
  · exact .inl ⟨.visit (.predicate rfl (outer := ⟨263,271⟩) (nest := .lit true ⟨265,269⟩) rfl)⟩
  · exact .inr ⟨Capture.comparison,⟨298,312⟩,rfl⟩

private theorem order {req : InputFile} (ss : List SStmt) (e : SExpr) :
    (sourceAt req (implementation ss e)).ast.items.flatMap headers =
      [start "val",stepHeader ss e,allowed,safe] := rfl

private theorem step_translation {req : InputFile} (t : Trace ss e ps xs) {id last}
    (v : Valid (graphAt req ss e) req.key src) (reads : Recorded id last ps) (dispatch : Dispatch last)
    (locals : Mixed.Names (stepCx last) xs)
    (layout : Witness.Action.Layout id (stepCx last)) :
    Translated (stepHeader ss e) id last := by
  refine ⟨?_,fun fn => by cases fn⟩
  intro next shape
  obtain rfl := shape.receiver rfl
  have decl := next_decl v
  have path := (select_methods (i := implementation ss e) (template v)).roles.next.path
  obtain ⟨a,step,_⟩ := selected_step (i := implementation ss e) (ss := ss) (e := e)
    (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl) (by rw [decl]) layout (t.form reads.1 dispatch locals)
  rw [Binding.resolved,decl,path] at step
  exact ⟨a,step⟩

/-- The state ID is supplied by the declaration pass. Even the reads
of the initializer have to survive both arms and all four requests. -/
theorem Trace.front {req : InputFile} (t : Trace ss e ps xs) (v : Valid (graphAt req ss e) req.key src) :
    ∃ last id, Front.run (graphAt req ss e) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Witness.Action.Layout id (stepCx last) ∧
      Recorded id last ps ∧ Terms src id last ∧
      stateOf last = .ok (.def_ id, .int) ∧ accept (graphAt req ss e) req.key = trFull last ∧
      Dispatch last ∧ Mixed.Names (stepCx last) xs ∧ ∃ paths entries, Result src paths id entries last := by
  have sel := select_methods (i := implementation ss e) (template v)
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,p⟩ := prepare v
  have eq : f = sourceAt req (implementation ss e) := List.singleton_inj.mp p.file.symm
  subst f
  have ready := recording_start v p.file p.start
  have scalar := p.scalar "n" sel.fields
  rw [order] at ready
  obtain ⟨mid,first,atStep,_,unitI,keepI,init⟩ := initial_form.advance ready scalar []
  have before := keepI 0 (Nat.zero_le _)
  obtain ⟨step,tail,ordinary,unitN,keepN,read⟩ :=
    t.advance atStep (scalar.transfer before.toStable) sel.state sel.fields []
  have through := before.trans (keepN 0 (Nat.zero_le _))
  obtain ⟨checked,rest,cur,mode,unitP,frame,sites⟩ :=
    extended_loop tail (scalar.transfer through.toStable) ordinary predicates []
  have bodies : Check.defineCallables.run st = .ok ([],checked) := by
    rw [p.start.traversal,order,first,step,rest]
  have keep := through.trans (frame 0 (fun _ _ => Nat.zero_le _))
  have run := p.finish v bodies keep.toStable cur mode
  let last := paths.lowered id checked
  have finalScalar := scalar.transfer run.stable
  have layout : Witness.Action.Layout id (stepCx last) := by
    have slot := finalScalar.slot sel.fields
    rw [sel.state] at slot
    exact ⟨run.plain,slot⟩
  have unit : last.typeUnits[id]? = some 0 := by
    have units : last.typeUnits = st.typeUnits := by
      simp only [last, Paths.lowered, Paths.withState, Paths.actions, Paths.write, Capture.resolve,
        unitP,unitN,unitI]
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot sel.fields)
    rw [units,declaration_units v p.file p.models p.decl,Array.getElem?_replicate,ite_eq_left lt]
  have ordered := (List.pairwise_cons.mp ready.ordered).1
  have earlier := (List.pairwise_cons.mp atStep.ordered).1
  have stepMem : stepHeader ss e ∈ (sourceAt req (implementation ss e)).ast.items.flatMap headers := by
    rw [order]; exact .tail _ (.head _)
  obtain ⟨saved,locals,noBV⟩ := read last (body_at stepMem (frame _ earlier) run.lower.stable run.lower.reads)
  have dispatch := noBV run.plain finalScalar
  have all : Translations (sourceAt req (implementation ss e)) id last := by
    intro h mem
    have atSite {u : Check.St} (prior : Earlier h.2.span.hi u checked) :=
      body_at mem prior run.lower.stable run.lower.reads
    rw [order] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨sep,later⟩ := List.forall_mem_cons.mp ordered
      have prior := (keepN _ sep).trans (frame _ later)
      exact init last (atSite prior) run.plain finalScalar
    rcases List.mem_cons.mp mem with rfl | mem
    · exact step_translation t v saved dispatch locals layout
    obtain ⟨_,prior,site⟩ := sites _ mem
    exact site last (atSite prior) run.plain finalScalar
  exact ⟨last,id,run.front,run.lower.result.state,layout,saved,
    run.selected_terms finalScalar unit all, run.state_of finalScalar, run.acceptEq,
    dispatch,locals,paths,_,run.lower.result⟩

/-- Only raw next-action behavior is compared here. Retains also
identifies the selected predicates and settings syntactically. -/
def Corresponds (g : Graph) (src : Source) (ps : TypeWrites) (t : TFull)
    (name : String := "demo") : Prop :=
  ∃ last id, Front.run g name = .ok last ∧ last.stateTy = some (.def_ id) ∧
    Witness.Action.Layout id (stepCx last) ∧ Recorded id last ps ∧
    trFull last = .ok t ∧ accept g name = .ok t ∧
    t.model.M.Typed t.model.S ∧ Retains src last t ∧ t.model.S = .int ∧
    ∀ n, Same "n" (successors src (row "n" n)) (t.model.M.evA (targetEnv n) t.model.M.next)

theorem Trace.accepted {req : InputFile} (trace : Trace ss e ps xs) (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t := by
  obtain ⟨last,id,front,state,layout,reads,terms,ty,acceptEq,dispatch,locals,_,_,requests⟩ := trace.front v
  obtain ⟨t,full,typed,kept⟩ := requests.retention_iff.mpr terms
  have names : t.invNames = [src.invariant.decl.name.text] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := kept
    exact names
  have int := (Prod.mk.inj (Except.ok.inj ((requests.full_layout full names).1.symm.trans ty))).2
  have decl := next_decl v
  exact ⟨t,last,id,front,state,layout,reads,full,acceptEq.trans full,typed,kept,int,
    retained_next (i := implementation ss e) (ss := ss) (e := e) (sp := ⟨112,233⟩)
      (template v) (by rw [decl]; rfl) (by rw [decl]) layout (trace.form reads.1 dispatch locals) kept int⟩

theorem strict_accepted {req : InputFile} (v : Valid (guardedFor req strict) req.key src) :
    ∃ t, Corresponds (name := req.key) (guardedFor req strict) src strictWrites t := strict_trace.accepted v

theorem mixed_accepted {req : InputFile} (v : Valid (graphAt req [] mixed) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] mixed) src mixedWrites t := mixed_trace.accepted v

theorem Corresponds.outcome {key : String} {g t n ns err} (c : Corresponds (name := key) g src ps t)
    (source : successors src (row "n" n) = (List.map (row "n") ns,err)) :
    t.model.M.evA (targetEnv n) t.model.M.next = (ns.map TypedTLA.Val.int,err) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
  obtain ⟨xs,rows,values,errors⟩ := agree n
  rw [source] at rows errors
  have eq : ns = xs := (List.map_inj_right (f := row "n") (by simp [row])).mp rows
  exact Prod.ext (eq.symm ▸ values) errors.symm

/-- The actual accepted model disables the boundary, permits the
neighbor and differs from the non-strict action on the boundary. -/
theorem strict_control (req : InputFile) :
    ∃ src t, Valid (guardedFor req strict) req.key src ∧ Corresponds (name := req.key) (guardedFor req strict) src strictWrites t ∧
      t.model.M.evA (targetEnv (-1)) t.model.M.next = ([.int 1],false) ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([],false) ∧
      TypedTLA.evalActionM elabCfg (targetEnv 0) nonStrict.a = ([.int 1],false) := by
  obtain ⟨⟨src,v,atZero⟩,other,w,below⟩ := strict_boundary
  obtain rfl := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr w))
  have v := reselect req v
  obtain ⟨t,c⟩ := strict_accepted v
  exact ⟨src,t,v,c,c.outcome (ns := [1]) below,c.outcome (ns := []) atZero,rfl⟩

/-- The first arm's candidate remains in the raw list alongside the
second arm's error. The source expansion cannot explore it. -/
theorem mixed_control (req : InputFile) :
    ∃ src t, Valid (graphAt req [] mixed) req.key src ∧ Corresponds (name := req.key) (graphAt req [] mixed) src mixedWrites t ∧
      expansion (successors src (row "n" 0)) = none ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 1],true) := by
  obtain ⟨src,v,raw⟩ := mixed_error
  have v := reselect req v
  obtain ⟨t,c⟩ := mixed_accepted v
  exact ⟨src,t,v,c,by rw [raw]; rfl,c.outcome (ns := [1]) raw⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
