import Pipeline.Surface.Tr.FragmentFormulaSite
import Pipeline.Surface.Tr.FragmentInference

/-! # Experimental F0019 / #248, consuming independent numeric traces -/

namespace Pipeline.Surface.Tr.Fragment.Inference
open _root_.Surface Inventory CoveredBody

variable {g : Graph} {m : String} {src : Source} {f : SourceFile} {h : Header}

/-- Only the initializer needs to justify the layout. For every other
header the two producers can be used in any order, including the earlier
Boolean predicate cases. -/
theorem source_steps (v : Valid g m src) (hf : g.files = [f])
    (cases : ∀ h ∈ f.ast.items.flatMap headers,
      Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ residual h.2.body = []) :
    ∃ label, src.layout.fields = [(label,.int)] ∧
      ∀ h ∈ f.ast.items.flatMap headers, Step src.layout h := by
  obtain ⟨file,_,_,_,_,_,id,st,p⟩ := prepare v
  have eq := List.singleton_inj.mp (hf.symm.trans p.file)
  subst file
  have t := p.plan.targets
  obtain ⟨o,mem,_⟩ := t.init.header
  have layout : ∃ label, src.layout.fields = [(label,.int)] := by
    rcases cases _ mem with old | ⟨fn,_⟩
    · obtain ⟨c⟩ := old
      have arity := t.init.arity id
      rw [ite_eq_left (beq_self_eq_true _)] at arity
      exact Positions.init_fields c ((header_ranges v.2.1 hf).1 _ mem)
        (body_inputs v hf _ mem) ((signature_inputs v hf).typed _ mem) t.kinds.init arity st
    · cases fn.symm.trans t.kinds.init
  obtain ⟨label,fields⟩ := layout
  refine ⟨label,fields,?_⟩
  intro h mem
  rcases cases h mem with old | ⟨kind,seen⟩
  · intro id st hs
    exact Extended.advance (.inl old)
  · cases shape : h.2.body with
    | mk ss e outer =>
      obtain ⟨_,_,tree,lim⟩ := of_valid v hf mem shape kind fields seen
      exact step_of_checked shape kind tree lim

/-- Read a directly inferred predicate at the final state, accounting
also for positions omitted by the flattened traversal. -/
theorem reads {ss e outer} (v : Valid g m src) (hf : g.files = [f])
    (cases : ∀ h ∈ f.ast.items.flatMap headers,
      Nonempty (CoveredBody h) ∨ h.2.kind = .fn ∧ residual h.2.body = [])
    (mem : h ∈ f.ast.items.flatMap headers) (shape : h.2.body = .mk ss e outer)
    (kind : h.2.kind = .fn) (seen : residual h.2.body = []) :
    ∃ last id w n, Grouped.Checked src.layout h [] ss e w n ∧ n ≤ 272 ∧
      Front.run g m = .ok last ∧ last.stateTy = some (.def_ id) ∧
      Scalar src.layout id last ∧
      let cx := NamedLt.bound h last
      (Mixed.Reads id cx w.types ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.types, p ≠ z.1) → cx.tyAtRec cx.unit p = none) ∧
      Mixed.Names cx w.names ∧ ∀ p, Syntax.Inside h.2.span p →
        (∀ z ∈ w.names, p ≠ z.1) → cx.resAtRec cx.unit p = none := by
  obtain ⟨_,fields,steps⟩ := source_steps v hf cases
  obtain ⟨w,n,tree,lim⟩ := of_valid v hf mem shape kind fields seen
  obtain ⟨last,id,ok⟩ := step_reads v hf fields steps mem shape kind tree lim
  exact ⟨last,id,w,n,tree,lim,ok⟩

end Pipeline.Surface.Tr.Fragment.Inference
