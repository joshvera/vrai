import Pipeline.Surface.Tr.FragmentTypedCompare
import Pipeline.Surface.Tr.FragmentTypedFront

/-! # Experimental F0019 / #248, use final chain readings at the selected declarations -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Variant Inventory

/-- The bound comes from Plan, independently of the translator. Only
the actual single-state predicate arity is asked for by Translated. -/
theorem Plan.translated {s h ps last id} (kind : h.2.kind = .fn) (sig : Signature s h)
    (plan : Plan s h ps) (seen : Final h ps last) (plain : NamedLt.Plain last) :
    Translated h id last := by
  obtain ⟨ss,l,r,sp,outer,o,n,shape,chain,lim⟩ := plan
  constructor
  · intro _ act
    cases act.act.symm.trans kind
  intro _ arity
  have room : n+5 ≤ 277 := by omega
  obtain ⟨t,run⟩ := render_body (sp := sp) chain seen plain (k := 999) (by omega)
  exact ⟨t,Deep.predicate sig shape plain arity run⟩

theorem terms {g : Graph} {m : String} {src : Source} (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Post src.layout h last := by
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scalar,unit,post⟩ := produced v cases
  have all : Translations f id last := by
    intro h mem
    obtain ⟨read,prior⟩ := post h mem
    by_cases shape : Shape h
    · obtain ⟨_,plan,final⟩ := read.1 shape
      exact plan.translated shape.1 ((signature_inputs v r.prepared.file).typed h mem) final r.plain
    exact prior shape
  exact ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,all,r.selected_terms scalar unit all,
    tables,fun h mem => (post h mem).1⟩

end Pipeline.Surface.Tr.Fragment.TypedChain
