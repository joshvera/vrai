import Pipeline.Surface.Tr.FragmentGuardReads
import Pipeline.Surface.Tr.FragmentBranchTerms

/-! # Experimental F0019 / #248, guarded receivers in the mixed body traversal -/

namespace Pipeline.Surface.Tr.Fragment.Guarded
open _root_.Surface _root_.Surface.Check Inventory Variant TypedChain

def Prior (h : Header) := Branch.Covered h ∨ Branch.recognized h = true

def Form (h : Header) := h.2.kind = .action ∧ ∃ n, Fuel.step h.2.body = some n

def Coverage (g : Graph) : Prop :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Prior h ∨ Form h

variable {s : Schema} {h : Header} {g : Graph} {src : Source} {m : String}
  {f : SourceFile} {last : St} {id : Nat}

theorem previous (cases : Branch.StructuralCoverage g) : Coverage g :=
  fun f hf h mem => .inl (cases f hf h mem)

theorem prior_action (old : Prior h) (act : h.2.kind = .action) : Nonempty (CoveredBody h) := by
  rcases old with ((((form | ⟨fn,_⟩) | ⟨_,u⟩) | ⟨fn,_⟩) | ⟨fn,_⟩) | ok
  · exact form
  · cases fn.symm.trans act
  · cases u.kind.symm.trans act
  · cases fn.symm.trans act
  · cases fn.symm.trans act
  · cases (Branch.recognized_series ok).1.symm.trans act

theorem outside {c p ss e outer} (act : h.2.kind = .action)
    (body : h.2.body = .mk (.require c p :: ss) e outer) : ¬ Prior h := by
  intro old
  obtain ⟨form⟩ := prior_action old act
  cases form with
  | visit v =>
    cases v with
    | predicate fn => cases fn.symm.trans act
    | receiver _ _ eq | parameter _ eq => rw [eq] at body; cases body
  | comparison _ u => cases u.fn.symm.trans act
  | literal _ _ eq | binding _ _ eq | copy _ _ _ eq => rw [eq] at body; cases body

/-- Guarded self returns cannot be the selected zero-arity initializer.
The old initializer therefore still determines the scalar layout. -/
theorem fields (v : Valid g m src) (cases : Coverage g) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  obtain ⟨file,_,_,_,_,_,i,st,p⟩ := prepare v
  have t := p.plan.targets
  obtain ⟨o,mem,_⟩ := t.init.header
  have arity := t.init.arity i
  rw [ite_eq_left (beq_self_eq_true _)] at arity
  have pos := (header_ranges v.2.1 p.file).1 _ mem
  have input := body_inputs v p.file _ mem
  have sig := (signature_inputs v p.file).typed _ mem
  rcases cases file (by rw [p.file]; simp) _ mem with old | ⟨_,n,cost⟩
  · obtain ⟨c⟩ := prior_action old t.kinds.init
    exact Positions.init_fields c pos input sig t.kinds.init arity st
  have has := (Fuel.step_inputs input (Sequential.budgets v p.file _ mem) pos sig cost).2
  change src.init.decl.selfParam.isSome = true at has
  simp [parameterTypes,has] at arity

def Post (s : Schema) (h : Header) (last : St) :=
  (Prior h → Branch.MixedPost s h last) ∧
  (¬ Prior h → ∃ ss sp outer ps, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    Trace ss ps ∧ Recorded s h ps sp last)

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Prior h ∨ Form h) :
    Advance src.layout h (fun id mid =>
      After h (Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) := by
  intro id st hs ready scalar basis ds
  by_cases old : Prior h
  · obtain ⟨mid,run,tail,mode,units,keep,tables,read,saved⟩ :=
      Branch.structural_step v hf layout mem old ready scalar basis ds
    exact ⟨mid,run,tail,mode,units,keep,tables,(fun last body unchanged =>
      ⟨fun _ => read last body unchanged,fun miss => (miss old).elim⟩),saved⟩
  obtain ⟨act,n,cost⟩ := form.resolve_left old
  obtain ⟨pos,input,sig,_⟩ := ready.inputs h (.head _)
  have has := (Fuel.step_inputs input (Sequential.budgets v hf _ mem) pos sig cost).2
  unfold Fuel.step at cost
  split at cost <;> try contradiction
  rename_i ss sp outer shape
  obtain ⟨t,scan,_⟩ := input
  rw [shape] at scan
  obtain ⟨ps,trace⟩ := derive (s := src.layout) (method := h.1.isSome) (env := Sequential.locals h [])
    (action := h.2.kind == .action) (want := some (resultSort h.2)) (sizes := [])
    (e := .mk .selfValue sp) (t := t) scan cost
  obtain ⟨mid,run,tail,mode,units,keep,tables,read⟩ :=
    trace.advance act has shape ready scalar basis ds
  exact ⟨mid,run,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (old yes).elim,fun _ => ⟨ss,sp,outer,ps,shape,trace,read last body unchanged⟩⟩),
    fun miss => (miss (.inr (fun earlier => old (.inl (.inl earlier))))).elim⟩

theorem Form.translated (form : Form h) (v : Valid g m src) (hf : g.files = [f])
    (mem : h ∈ f.ast.items.flatMap headers) (plain : NamedLt.Plain last) :
    Translated h id last := by
  obtain ⟨act,n,cost⟩ := form
  obtain ⟨bound,has⟩ := Fuel.step_inputs (body_inputs v hf _ mem)
    (Sequential.budgets v hf _ mem) ((header_ranges v.2.1 hf).1 _ mem)
    ((signature_inputs v hf).typed _ mem) cost
  constructor
  · intro next a
    obtain rfl := a.receiver has
    obtain ⟨x,_,run⟩ :=
      Fuel.step_exact (b := ⟨headerPath h,h.2⟩) .int plain has cost
    have key : "::".intercalate (headerPath h) = headerKey h := by
      obtain ⟨_|o,f⟩ := h <;> simp [headerPath,headerKey]
    refine ⟨x,?_⟩
    rw [← key]
    exact run.trans (ite_eq_left (by omega))
  · intro fn
    cases fn.symm.trans act

/-- Shared dispatch for previously covered headers on a mixed traversal. -/
theorem Prior.translated (old : Prior h) (sig : Signature s h) (plain : NamedLt.Plain last)
    (seen : Branch.MixedPost s h last)
    (saved : ¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Translated h id last) :
    Translated h id last := by
  by_cases earlier : Branch.Covered h
  · have prev := seen.1 earlier
    by_cases prior : Branch.Prior h
    · by_cases inScope : Scoped.Shape h
      · obtain ⟨_,plan,final⟩ := (prev.1 prior).1 inScope
        exact plan.translated inScope.1 sig final plain
      exact saved (fun bad => bad.elim inScope (fun no => no prior))
    obtain ⟨_,_,plan,final,_⟩ := prev.2 prior
    exact plan.translated (Or.resolve_left earlier prior).1 sig final plain
  obtain ⟨_,_,plan,final,_⟩ := seen.2 earlier
  exact plan.translated (Branch.recognized_series (old.resolve_left earlier)).1 sig final plain

/-- Preserve every previous translation route and its postcondition.
A guarded body uses its own fuel bound at the very same lowered state. -/
theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Post src.layout h last := by
  obtain ⟨_,layout⟩ := fields v cases
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scalar,unit,post⟩ :=
    produced_for (test := fun h => Scoped.Shape h ∨ ¬ Branch.Prior h) (reads := Post src.layout) v layout
      (fun hf h mem => advance v hf layout mem (cases _ (by rw [hf]; simp) h mem))
  have all : Translations f id last := by
    intro h mem
    have form := cases f (by rw [r.prepared.file]; simp) h mem
    rcases form with old | guarded
    · obtain ⟨read,saved⟩ := post h mem
      exact old.translated ((signature_inputs v r.prepared.file).typed h mem) r.plain (read.1 old) saved
    exact guarded.translated v r.prepared.file mem r.plain
  exact ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,all,r.selected_terms scalar unit all,
    tables,fun h mem => (post h mem).1⟩

end Pipeline.Surface.Tr.Fragment.Guarded
