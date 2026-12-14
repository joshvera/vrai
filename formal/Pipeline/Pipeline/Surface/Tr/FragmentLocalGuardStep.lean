import Pipeline.Surface.Tr.FragmentLocalGuardRun

/-! # Experimental F0019 / #248, guard-local reads across the callable loop -/

namespace Pipeline.Surface.Tr.Fragment.LocalGuards
open _root_.Surface _root_.Surface.Check Mixed Variant Inventory TypedChain LocalTail
open CompareGuards (atFuel)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp : Span} {w : Writes}
  {g : Graph} {src : Source} {m : String} {f : SourceFile}

theorem Plan.advance {outer} (plan : Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) := by
  intro id st hs ready scalar _ ds
  obtain ⟨pos,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨_,sub,loc⟩ := pos.suffix shape
  have fit := Sequential.widen (plan.range loc) sub
  let start := enterBody id h st
  have slots : Ready s h id start w.types :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun _ => .self has (by simp [start,enterBody,bodyContext,has]),
      fit.1.unique,fun w m => ready.fresh (.head _) (fit.1.inside w m)⟩
  have checked : (checkBody id h.2).run start =
      .ok ((),write id (headerKey h) start w.types w.names) := by
    rw [checkBody,act,shape]
    exact plan.run loc has slots
  have loop (ds) : (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run (finishParams w.types w.names id h st) := by
    rw [bodyLoop_cons ready.scope sig hit,checked]
    rfl
  have frame := write_frame fit.1.inside fit.2.1 start id (headerKey h)
  have stable : Unchanged st (finishParams w.types w.names id h st) :=
    ⟨frame.names,frame.ctors,frame.consts⟩
  refine ⟨_,loop ds,written_suffix ready fit.1.inside fit.2.1,rfl,frame.typeUnits,
    fun _ i => written_keeps fit.1.inside fit.2.1 id st i,stable,?_⟩
  intro last body tables
  have owner : last.names.get? s.state = some (.def_ id) := by
    rw [(stable.trans tables).names,ready.scope.hit]
  obtain ⟨reads,miss⟩ := written_types fit.1 ready body
  obtain ⟨names,absent⟩ := written_names fit.2 ready body
  exact ⟨id,st,hs,ready,owner,checked,loop,body,fit,⟨reads,names⟩,miss,absent⟩

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 308 ∧
    Plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp ∧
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
      Branch.structural_step v hf layout mem old ready scalar basis ds
    exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
      ⟨fun _ => read last body unchanged,fun miss => (miss old).elim⟩),saved⟩
  obtain ⟨act,ss,sp,outer,shape,forms⟩ := form.resolve_left old
  obtain ⟨pos,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨has,bound,plans⟩ := derive pos sig input (Sequential.budgets v hf _ mem) shape forms
  obtain ⟨w,plan⟩ := plans label layout
  obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ :=
    plan.advance has act shape ready scalar basis ds
  have cap : budget ss ≤ 308 := by unfold budget; omega
  exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (old yes).elim,fun _ => ⟨ss,sp,outer,w,shape,act,has,cap,plan,read last body unchanged⟩⟩),
    fun miss => (miss (.inr (fun earlier => old (.inl (.inl earlier))))).elim⟩

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last := by
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply CompareGuards.fields_of v
    intro file hf h mem
    rcases cases file (by rw [hf]; simp) h mem with old | ⟨_,_,_,_,shape,forms⟩
    · exact .inl old
    exact .inr (derive ((header_ranges v.2.1 hf).1 h mem)
      ((signature_inputs v hf).typed h mem) (body_inputs v hf h mem)
      (Sequential.budgets v hf h mem) shape forms).1
  obtain ⟨_,layout⟩ := fields
  refine CompareGuards.terms_for v layout (Post src.layout) (Final src.layout)
    (fun hf h mem => advance v hf layout mem (cases _ (by rw [hf]; simp) h mem)) ?_
  intro h last id post sig plain scalar owner saved
  have prior := post.1
  by_cases old : Guarded.Prior h
  · exact ⟨⟨prior,fun miss => (miss old).elim⟩,old.translated sig plain (prior old) saved⟩
  obtain ⟨ss,sp,detail⟩ := post.2 old
  obtain ⟨b,w,shape,act,has,cap,plan,recorded⟩ := detail
  have run := fun k => recorded.render plan shape has plain scalar owner (k := k)
  have entry := CompareGuards.entry shape plain
  refine ⟨⟨prior,fun _ => ⟨ss,sp,⟨b,w,shape,act,has,cap,plan,recorded⟩,run,entry⟩⟩,?_,?_⟩
  · intro next a
    obtain rfl := a.receiver has
    obtain ⟨x,ok⟩ := run 1000 (by omega)
    exact ⟨x,entry.trans ok⟩
  · intro fn
    cases fn.symm.trans act

end Pipeline.Surface.Tr.Fragment.LocalGuards
