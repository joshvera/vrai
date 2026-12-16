import Pipeline.Surface.Tr.FragmentClassifySite

/-! # Experimental F0019 / #248, source-only coverage for the mixed traversal -/

namespace Pipeline.Surface.Tr.Fragment.Classify
open _root_.Surface Inventory Variant

variable {g : Graph} {src : Source} {m : String} {f : SourceFile}
  {h : Header} {s : Schema}

/-- The remaining premise mentions only source syntax, with no file
selector, schema, anchor, mark function or run supplied by the caller. -/
def Coverage (g : Graph) : Prop :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Form h

theorem previous {sites : Header → Variant.Site} (hf : g.files = [f])
    (cases : ∀ h ∈ f.ast.items.flatMap headers, Deep.SourceCase s h (sites h)) : Coverage g := by
  intro file mem
  rw [hf,List.mem_singleton] at mem
  subst file
  exact fun h hit => of_previous (cases h hit)

/-- Previously marked sites are still marked, with exactly their old
owner and operands. The unmarked alternative makes no read demand. -/
theorem marked {owner l r} (prior : Deep.SourceCase s h (some (owner,l,r))) :
    site s h = some (owner,l,r) := by
  obtain ⟨ss,sp,outer,shape,kind,seen⟩ := prior
  obtain ⟨ok,change⟩ := terminal seen
  unfold Deep.ends at ok
  split at ok <;> try contradiction
  rename_i tag
  obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp ok
  have covered : residual h.2.body = [] := by
    rw [shape]
    exact change comparison (List.append_eq_nil_iff.mpr
      ⟨side_iff.mpr (.inr a),side_iff.mpr (.inr b)⟩)
  rw [site,kind,covered,shape]
  simp only [List.isEmpty_nil,↓reduceIte,pick,tag]

theorem fields_of_actions (v : Valid g m src)
    (cases : ∀ file ∈ g.files, ∀ k ∈ file.ast.items.flatMap headers,
      k.2.kind = .action → Nonempty (CoveredBody k)) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨file,_,_,_,_,_,id,st,p⟩ := prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,_⟩ := t.init.header
  obtain ⟨c⟩ := cases file (by rw [p.file]; simp) _ mem t.kinds.init
  have arity := t.init.arity id
  rw [ite_eq_left (beq_self_eq_true _)] at arity
  exact Positions.init_fields c ((header_ranges v.2.1 p.file).1 _ mem)
    (body_inputs v p.file _ mem) ((signature_inputs v p.file).typed _ mem) t.kinds.init arity st

theorem fields (v : Valid g m src) (cases : Coverage g) :
    ∃ label, src.layout.fields = [(label,.int)] :=
  fields_of_actions v fun file hf k mem act =>
    (cases file hf k mem).resolve_right (fun fn => by cases fn.1.symm.trans act)

theorem source {label} (v : Valid g m src) (hf : g.files = [f])
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Form h) : Deep.SourceCase src.layout h (site src.layout h) := by
  by_cases recognized : h.2.kind = .fn ∧ residual h.2.body = []
  · obtain ⟨kind,seen⟩ := recognized
    obtain ⟨t,run,_⟩ := body_inputs v hf h mem
    cases shape : h.2.body with
    | mk ss e outer =>
      rw [shape] at run
      change Sequential.scanAt 16 src.layout h.1.isSome (Sequential.locals h []) (h.2.kind == .action)
        (some (resultSort h.2)) [] ss e = some t at run
      rw [kind] at run
      exact classify ((header_ranges v.2.1 hf).1 h mem) ((signature_inputs v hf).typed h mem)
        kind layout shape run seen
  · have old := form.resolve_right recognized
    have miss : site src.layout h = none := by
      unfold site
      cases eq : h.2.kind with
      | action => rfl
      | fn => simp [show residual h.2.body ≠ [] from fun bad => recognized ⟨eq,bad⟩]
    rw [miss]
    exact .inl old

theorem cases_iff (v : Valid g m src) :
    Coverage g ↔ ∃ f, g.files = [f] ∧ ∀ h ∈ f.ast.items.flatMap headers,
      Deep.SourceCase src.layout h (site src.layout h) := by
  constructor
  · intro cases
    obtain ⟨file,hf,_⟩ := wellFormed_file v.2.1
    obtain ⟨_,layout⟩ := fields v cases
    exact ⟨file,hf,fun h mem => source v hf layout mem (cases file (by rw [hf]; simp) h mem)⟩
  · rintro ⟨file,hf,forms⟩
    exact previous hf forms

end Pipeline.Surface.Tr.Fragment.Classify
