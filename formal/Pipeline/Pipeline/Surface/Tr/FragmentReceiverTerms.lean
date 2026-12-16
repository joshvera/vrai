import Pipeline.Surface.Tr.FragmentReceiverPass
import Pipeline.Surface.Tr.FragmentComplete

/-! # Experimental F0019 / #248, mixed receiver guards at the final model state -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverGuards
open _root_.Surface _root_.Surface.Check Mixed Variant Inventory TypedChain LocalTail
open CompareGuards (atFuel)
open LocalGuards (Recorded)

variable {g : Graph} {m : String} {src : Source} {f : SourceFile} {h : Header}

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ Annotated.cost ss ≤ 256 ∧
    Plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp ∧ budget ss ≤ 772 ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Guarded.Prior h ∨ Form h) :
    Advance src.layout h (fun id mid =>
      After h (Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) := by
  intro id st hs ready scalar basis ds
  by_cases old : Guarded.Prior h
  · obtain ⟨mid,loop,tail,mode,units,keep,tables,read,saved⟩ :=
      Annotated.advance v hf layout mem (.inl old) ready scalar basis ds
    exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
      ⟨(read last body unchanged).1,fun miss => (miss old).elim⟩),saved⟩
  obtain ⟨act,ss,sp,outer,shape,forms⟩ := form.resolve_left old
  obtain ⟨pos,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨has,limit,w,plan⟩ := derive pos sig input (Sequential.budgets v hf _ mem) shape forms
  obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ :=
    plan.advance limit has act shape ready scalar basis ds
  exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (old yes).elim,fun _ => ⟨ss,sp,outer,w,shape,act,has,limit,plan,read last body unchanged⟩⟩),
    fun miss => (miss (.inr (fun earlier => old (.inl (.inl earlier))))).elim⟩

/-- Use the final scope from the actual callable loop, including any
later predicate bodies, for both the selected action and its recordings. -/
theorem complete (v : Valid g m src) (cases : Coverage g) :
    ∃ st t, Front.run g m = .ok st ∧ trFull st = .ok t ∧ accept g m = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retains src st t ∧ t.model.S = .int ∧ NamedLt.Plain st ∧ PlainScope st ∧
      ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h st := by
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply CompareGuards.fields_of v
    intro file hf h mem
    rcases cases file (by rw [hf]; simp) h mem with old | ⟨_,_,_,_,shape,forms⟩
    · exact .inl old
    exact .inr (derive ((header_ranges v.2.1 hf).1 h mem)
      ((signature_inputs v hf).typed h mem) (body_inputs v hf h mem)
      (Sequential.budgets v hf h mem) shape forms).1
  obtain ⟨_,layout⟩ := fields
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scope,scalar,unit,read⟩ :=
    produced_scoped (test := fun h => Scoped.Shape h ∨ ¬ Branch.Prior h)
      (reads := Post src.layout) v layout
      (fun hf h mem => advance v hf layout mem (cases _ (by rw [hf]; simp) h mem))
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  suffices ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last ∧ Translated h id last by
    have all : Translations f id last := fun h mem => (this h mem).2
    obtain ⟨t,full,typed,retained⟩ := r.lower.result.retention_iff.mpr (r.selected_terms scalar unit all)
    have state : t.model.S = .int := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,names,_⟩ := retained
      have slot := (r.lower.result.full_layout full names).1
      exact (Prod.mk.inj (Except.ok.inj (slot.symm.trans (r.state_of scalar)))).2
    refine ⟨_,t,r.front,full,r.acceptEq.trans full,typed,retained,state,r.plain,scope,?_⟩
    rw [r.prepared.file]
    exact List.forall_mem_singleton.mpr (fun h mem => (this h mem).1)
  intro h mem
  obtain ⟨post,saved⟩ := read h mem
  have sig := (signature_inputs v r.prepared.file).typed h mem
  by_cases old : Guarded.Prior h
  · exact ⟨⟨post.1,fun miss => (miss old).elim⟩,old.translated sig r.plain (post.1 old) saved⟩
  obtain ⟨ss,sp,detail⟩ := post.2 old
  obtain ⟨b,w,shape,act,has,limit,plan,recorded⟩ := detail
  have bound : budget ss ≤ 772 := by
    have cap := budget_bound ss
    unfold Annotated.budget at cap
    omega
  have run := fun k => plan.finish limit recorded shape scope has r.plain scalar owner (k := k)
  have entry := CompareGuards.entry shape r.plain
  refine ⟨⟨post.1,fun _ => ⟨ss,sp,⟨b,w,shape,act,has,limit,plan,recorded⟩,bound,run,entry⟩⟩,?_,?_⟩
  · intro next a
    obtain rfl := a.receiver has
    obtain ⟨x,ok⟩ := run 1000 (by omega)
    exact ⟨x,entry.trans ok⟩
  · intro fn
    cases fn.symm.trans act

end Pipeline.Surface.Tr.Fragment.ReceiverGuards
