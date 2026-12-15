import Pipeline.Surface.Tr.FragmentTypedTerms

/-! # Experimental F0019 / #248, nested path returns on both sides of equality -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
open _root_.Surface _root_.Surface.Check Variant Inventory

variable {h : Header} {s : Schema} {g : Graph} {m : String} {src : Source}

theorem prefix_map {K L ns ss e} (p : Prefix h K ns ss e)
    (lift : ∀ ys, K ys e → L ys e) : Prefix h L ns ss e := by
  induction p with
  | done t => exact .done (lift _ t)
  | step b path _ ih => exact .step b path (ih lift)

theorem of_side {ns e} (side : Side h ns e) : Form h 15 ns e := by
  cases side with
  | direct path => exact Or.inl path
  | block body => exact Or.inr ⟨_,_,_,_,rfl,prefix_map body (fun _ path => Or.inl path)⟩

theorem lift_shape (shallow : TypedChain.Shape h) : Shape h := by
  obtain ⟨kind,_,_,_,_,_,body,chain⟩ := shallow
  exact ⟨kind,_,_,_,_,_,body,prefix_map chain (fun _ sides => ⟨of_side sides.1,of_side sides.2⟩)⟩

def Coverage (g : Graph) : Prop :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Old h ∨ Shape h

theorem previous (prior : TypedChain.Coverage g) : Coverage g :=
  fun f mem h hit => (prior f mem h hit).imp_right lift_shape

def Post (s : Schema) (h : Header) (last : St) :=
  (Shape h → ∃ ps, Plan s h ps ∧ Final h ps last) ∧ (¬ Shape h → TagLet.Post s h last)

theorem advance {ps} (kind : h.2.kind = .fn) (plan : Plan s h ps) :
    Advance s h (After h (Final h ps)) := by
  obtain ⟨ss,l,r,sp,outer,o,n,shape,chain,lim⟩ := plan
  exact advance_chain (o := o) kind shape chain lim (fun st => close st h l r sp)
    (fun st => framed_close st h l r sp) (fun st => compared st s h o l r sp)

theorem step {f label} (v : Valid g m src) (hf : g.files = [f])
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Old h ∨ Shape h) :
    Advance src.layout h (fun id mid =>
      After h (Post src.layout h) id mid ∧ (¬ Shape h → Saved src.layout id h mid)) := by
  intro id st hs ready scalar basis ds
  by_cases shape : Shape h
  · obtain ⟨ps,plan⟩ := derive v hf mem shape
    obtain ⟨mid,run,tail,mode,units,prior,tables,read⟩ := advance shape.1 plan ready scalar basis ds
    exact ⟨mid,run,tail,mode,units,prior,tables,(fun last body unchanged =>
      ⟨fun _ => ⟨ps,plan,read last body unchanged⟩,fun miss => (miss shape).elim⟩),
      fun miss => (miss shape).elim⟩
  have no : ¬ TypedChain.Shape h := fun x => shape (lift_shape x)
  obtain ⟨mid,run,tail,mode,units,prior,tables,read,saved⟩ :=
    step_with v hf layout mem (.inl (form.resolve_right shape)) ready scalar basis ds
  exact ⟨mid,run,tail,mode,units,prior,tables,(fun last body unchanged =>
    ⟨fun yes => (shape yes).elim,fun _ => (read last body unchanged).2 no⟩),fun _ => saved no⟩

theorem Plan.translated {ps last id} (kind : h.2.kind = .fn) (sig : Signature s h)
    (plan : Plan s h ps) (seen : Final h ps last) (plain : NamedLt.Plain last) :
    Translated h id last := by
  obtain ⟨ss,l,r,sp,outer,o,n,shape,chain,lim⟩ := plan
  constructor
  · intro _ act
    cases act.act.symm.trans kind
  intro _ arity
  have room : n+17+1 ≤ 290 := by omega
  obtain ⟨t,run⟩ := render_chain chain seen plain (render_pair 15 h last s l r o sp)
    (k := 999) (by omega)
  exact ⟨t,Deep.predicate sig shape plain arity run⟩

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Post src.layout h last := by
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply Classify.fields_of_actions v
    intro file hf k mem act
    rcases cases file hf k mem with ((old | ⟨fn,_⟩) | ⟨_,u⟩) | ⟨fn,_⟩
    · exact old
    · cases fn.symm.trans act
    · cases u.kind.symm.trans act
    · cases fn.symm.trans act
  obtain ⟨_,layout⟩ := fields
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scalar,unit,post⟩ :=
    produced_for (test := Shape) (reads := Post src.layout) v layout
      (fun hf h mem => step v hf layout mem (cases _ (by rw [hf]; simp) h mem))
  have all : Translations f id last := by
    intro h mem
    obtain ⟨read,prior⟩ := post h mem
    by_cases shape : Shape h
    · obtain ⟨_,plan,final⟩ := read.1 shape
      exact plan.translated shape.1 ((signature_inputs v r.prepared.file).typed h mem) final r.plain
    exact prior shape
  exact ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,all,r.selected_terms scalar unit all,
    tables,fun h mem => (post h mem).1⟩

end Pipeline.Surface.Tr.Fragment.TypedChain.Scoped
