import Pipeline.Surface.Tr.FragmentCompareRun

/-! # Experimental F0019 / #248, guard plans across the callable loop -/

namespace Pipeline.Surface.Tr.Fragment.CompareGuards
open _root_.Surface _root_.Surface.Check Mixed Variant Inventory TypedChain

variable {s : Schema} {h : Header} {ss : List SStmt} {sp : Span} {ps : TypeWrites}
  {g : Graph} {src : Source} {m : String} {f : SourceFile}
  {id : Nat} {last : St}

theorem preserve (id key st) (ps : TypeWrites) :
    Unchanged st (save id key st ps) := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w ps ih =>
    change Unchanged st (saveType (save id key st ps) key w.1 _)
    unfold saveType
    split <;> exact ⟨ih.names,ih.ctors,ih.consts⟩

theorem Plan.advance {outer} (plan : Plan s h sp ss ps) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h ps)) := by
  intro id st hs ready scalar _ ds
  obtain ⟨pos,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨_,sub,loc⟩ := pos.suffix shape
  have r := plan.range loc
  have range : Range h.2.span ps := ⟨fun w m => sub.trans (r.inside w m),r.unique⟩
  let start := enterBody id h st
  have slots : Ready s h id start ps :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun _ => .self has (by simp [start,enterBody,bodyContext,has]),
      r.unique,fun w m => ready.fresh (.head _) (range.inside w m)⟩
  have checked : (checkBody id h.2).run start = .ok ((),save id (headerKey h) start ps) := by
    rw [checkBody,act,shape]
    exact plan.run loc has slots
  have loop (ds) : (bodyLoop (h :: hs) ds).run st =
      (bodyLoop hs ds).run (finishParams ps [] id h st) := by
    rw [bodyLoop_cons ready.scope sig hit,checked]
    rfl
  have stable : Unchanged st (finishParams ps [] id h st) := by
    have u := preserve id (headerKey h) start ps
    exact ⟨u.names,u.ctors,u.consts⟩
  refine ⟨_,loop ds,written_suffix ready range.inside (by simp),rfl,
    (Mixed.frame id (headerKey h) start ps).2.2.2.1,
    fun _ i => written_keeps range.inside (by simp) id st i,stable,?_⟩
  intro last body tables
  have owner : last.names.get? s.state = some (.def_ id) := by
    rw [(stable.trans tables).names,ready.scope.hit]
  obtain ⟨reads,miss⟩ := written_types range ready body
  have unit : (NamedLt.bound h last).unit = 0 := (Witness.Action.context_frame true h last).2
  rw [unit] at miss
  exact ⟨id,st,hs,ready,owner,checked,loop,body,range,reads,miss⟩

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer ps, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 305 ∧
    Plan s h sp ss ps ∧ Recorded s h ps last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

/-- A receiver action cannot supply the zero-argument initializer. -/
theorem fields_of (v : Valid g m src)
    (cases : ∀ {f}, g.files = [f] → ∀ h ∈ f.ast.items.flatMap headers,
      Guarded.Prior h ∨ h.2.selfParam.isSome = true) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨file,_,_,_,_,_,i,st,p⟩ := prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,_⟩ := t.init.header
  have arity := t.init.arity i
  rw [ite_eq_left (beq_self_eq_true _)] at arity
  have pos := (header_ranges v.2.1 p.file).1 _ mem
  have input := body_inputs v p.file _ mem
  have sig := (signature_inputs v p.file).typed _ mem
  rcases cases p.file _ mem with old | has
  · obtain ⟨c⟩ := Guarded.prior_action old t.kinds.init
    exact Positions.init_fields c pos input sig t.kinds.init arity st
  change src.init.decl.selfParam.isSome = true at has
  simp [parameterTypes,has] at arity

theorem fields (v : Valid g m src) (cases : Coverage g) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  apply fields_of v
  intro file hf h mem
  rcases cases file (by rw [hf]; simp) h mem with old | ⟨_,_,_,_,shape,forms⟩
  · exact .inl old
  exact .inr (derive ((header_ranges v.2.1 hf).1 h mem)
    ((signature_inputs v hf).typed h mem) (body_inputs v hf h mem)
    (Sequential.budgets v hf h mem) shape forms).1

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
  obtain ⟨has,cap,ps,plan⟩ := derive pos sig input (Sequential.budgets v hf _ mem) shape forms
  obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ :=
    plan.advance has act shape ready scalar basis ds
  exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (old yes).elim,fun _ => ⟨ss,sp,outer,ps,shape,act,has,cap,plan,read last body unchanged⟩⟩),
    fun miss => (miss (.inr (fun earlier => old (.inl (.inl earlier))))).elim⟩

theorem Post.finish (post : Post s h last) (plain : NamedLt.Plain last)
    (scalar : CoveredBody.Scalar s id last) (owner : last.names.get? s.state = some (.def_ id)) :
    Final s h last := by
  refine ⟨post.1,?_⟩
  intro miss
  obtain ⟨ss,sp,detail⟩ := post.2 miss
  refine ⟨ss,sp,detail,?_⟩
  obtain ⟨_,_,shape,_,has,_,plan,recorded⟩ := detail
  exact ⟨fun _ room => recorded.render plan shape has plain scalar owner room,entry shape plain⟩

theorem Final.translated (post : Final s h last) (sig : Signature s h) (plain : NamedLt.Plain last)
    (saved : ¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Translated h id last) :
    Translated h id last := by
  by_cases old : Guarded.Prior h
  · exact old.translated sig plain (post.1 old) saved
  obtain ⟨ss,sp,⟨_,_,_,act,has,cap,_⟩,run,eq⟩ := post.2 old
  constructor
  · intro next a
    obtain rfl := a.receiver has
    obtain ⟨x,ok⟩ := run 1000 (by omega)
    exact ⟨x,eq.trans ok⟩
  · intro fn
    cases fn.symm.trans act

/-- A single callable loop supplies the final reads for either guard
family. Each consumer discharges translation at that same state. -/
theorem terms_for {label} (v : Valid g m src) (layout : src.layout.fields = [(label,.int)])
    (post final : Header → St → Prop)
    (steps : ∀ {f}, g.files = [f] → ∀ h ∈ f.ast.items.flatMap headers,
      Advance src.layout h (fun i t => After h (post h) i t ∧
        (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout i h t)))
    (finish : ∀ {h last id}, post h last → Signature src.layout h → NamedLt.Plain last →
      CoveredBody.Scalar src.layout id last → last.names.get? src.layout.state = some (.def_ id) →
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Translated h id last) →
      final h last ∧ Translated h id last) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, final h last := by
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scalar,unit,read⟩ :=
    produced_for (test := fun h => Scoped.Shape h ∨ ¬ Branch.Prior h) (reads := post) v layout steps
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  have both := fun h mem => finish (read h mem).1
    ((signature_inputs v r.prepared.file).typed h mem) r.plain scalar owner (read h mem).2
  have all : Translations f id last := fun h mem => (both h mem).2
  exact ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,all,r.selected_terms scalar unit all,
    tables,r.state_of scalar,fun h mem => (both h mem).1⟩

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last := by
  obtain ⟨_,layout⟩ := fields v cases
  refine terms_for v layout (Post src.layout) (Final src.layout)
    (fun hf h mem => advance v hf layout mem (cases _ (by rw [hf]; simp) h mem)) ?_
  intro h last id post sig plain scalar owner saved
  have final := post.finish plain scalar owner
  exact ⟨final,final.translated sig plain saved⟩

end Pipeline.Surface.Tr.Fragment.CompareGuards
