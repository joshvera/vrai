import Pipeline.Surface.Tr.FragmentBranchAdvance
import Pipeline.Surface.Tr.FragmentBranchRender
import Pipeline.Surface.Tr.FragmentScopeTerms

/-! # Experimental F0019 / #248, typed initializer readings after lowering -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain.Branch
open _root_.Surface _root_.Surface.Check Variant Inventory

variable {h : Header} {s : Schema} {g : Graph} {m : String} {src : Source}

def Prior (h : Header) := Old h ∨ Scoped.Shape h

def Coverage (g : Graph) : Prop :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Prior h ∨ Shape h

theorem previous (prior : Scoped.Coverage g) : Coverage g :=
  fun f mem h hit => .inl (prior f mem h hit)

/-- Preserve the old observations even on overlap. For a new predicate
keep the entire source and execution sequences from its derivation. -/
def Post (s : Schema) (h : Header) (last : St) :=
  (Prior h → Scoped.Post s h last) ∧
  (¬ Prior h → ∃ ps ws, Plan s h ps ws ∧ Final h ps last ∧ Final h ws last)

theorem step {f label} (v : Valid g m src) (hf : g.files = [f])
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Prior h ∨ Shape h) :
    Advance src.layout h (fun id mid =>
      After h (Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Prior h) → Saved src.layout id h mid)) := by
  intro id st hs ready scalar basis ds
  by_cases prior : Prior h
  · obtain ⟨mid,run,tail,mode,units,keep,tables,read,saved⟩ :=
      Scoped.step v hf layout mem prior ready scalar basis ds
    exact ⟨mid,run,tail,mode,units,keep,tables,(fun last body unchanged =>
      ⟨fun _ => read last body unchanged,fun miss => (miss prior).elim⟩),
      fun miss => saved (fun old => miss (.inl old))⟩
  have shape := form.resolve_left prior
  obtain ⟨ps,ws,plan⟩ := derive v hf mem shape
  obtain ⟨mid,run,tail,mode,units,keep,tables,read⟩ := advance shape.1 plan ready scalar basis ds
  exact ⟨mid,run,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (prior yes).elim,fun _ => by
      have final := read last body unchanged
      exact ⟨ps,ws,plan,final,final.1,fun m mem => final.2 m (plan.perm.mem_iff.mpr mem)⟩⟩),
    fun miss => (miss (.inr prior)).elim⟩

theorem Plan.translated {ps ws last id} (kind : h.2.kind = .fn) (sig : Signature s h)
    (plan : Plan s h ps ws) (seen : Final h ps last) (plain : NamedLt.Plain last) :
    Translated h id last := by
  obtain ⟨ss,l,r,sp,outer,o,n,shape,chain,lim⟩ := plan
  constructor
  · intro _ act
    cases act.act.symm.trans kind
  intro _ arity
  have room : n+18 ≤ 290 := by omega
  obtain ⟨t,run⟩ := render_body (sp := sp) chain seen plain (k := 999) (by omega)
  exact ⟨t,Deep.predicate sig shape plain arity run⟩

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Post src.layout h last := by
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply Classify.fields_of_actions v
    intro file hf k mem act
    rcases cases file hf k mem with (((old | ⟨fn,_⟩) | ⟨_,u⟩) | ⟨fn,_⟩) | ⟨fn,_⟩
    · exact old
    · cases fn.symm.trans act
    · cases u.kind.symm.trans act
    · cases fn.symm.trans act
    · cases fn.symm.trans act
  obtain ⟨_,layout⟩ := fields
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scalar,unit,post⟩ :=
    produced_for (test := fun h => Scoped.Shape h ∨ ¬ Prior h) (reads := Post src.layout) v layout
      (fun hf h mem => step v hf layout mem (cases _ (by rw [hf]; simp) h mem))
  have all : Translations f id last := by
    intro h mem
    obtain ⟨read,saved⟩ := post h mem
    have sig := (signature_inputs v r.prepared.file).typed h mem
    by_cases prior : Prior h
    · by_cases old : Scoped.Shape h
      · obtain ⟨_,plan,final⟩ := (read.1 prior).1 old
        exact plan.translated old.1 sig final r.plain
      exact saved (fun bad => bad.elim old (fun no => no prior))
    obtain ⟨_,_,plan,final,_⟩ := read.2 prior
    have shape := (cases f (by rw [r.prepared.file]; simp) h mem).resolve_left prior
    exact plan.translated shape.1 sig final r.plain
  exact ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,all,r.selected_terms scalar unit all,
    tables,fun h mem => (post h mem).1⟩

end Pipeline.Surface.Tr.Fragment.TypedChain.Branch
