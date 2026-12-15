import Pipeline.Surface.Tr.FragmentTypedAdvance
import Pipeline.Surface.Tr.FragmentTagLetVisit

/-! # Experimental F0019 / #248, carry body evidence through final lowering -/

namespace Pipeline.Surface.Tr.Fragment.TypedChain
open _root_.Surface _root_.Surface.Check Variant Inventory

def Old (h : Header) := Classify.Form h ∨ ∃ c, TagLet.Shape h c

def Coverage (g : Graph) : Prop :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Old h ∨ Shape h

/-- A header in the pilot gets its typed observations, including on
overlap. Other headers retain the earlier observation contract. -/
def Post (s : Schema) (h : Header) (last : St) :=
  (Shape h → ∃ ps, Plan s h ps ∧ Final h ps last) ∧ (¬ Shape h → TagLet.Post s h last)

variable {g : Graph} {m : String} {src : Source} {f : SourceFile} {h : Header} {label : String}

theorem previous (prior : TagLet.Coverage g) : Coverage g :=
  fun f mem h hit => .inl (prior f mem h hit)

theorem fields (v : Valid g m src) (cases : Coverage g) :
    ∃ label, src.layout.fields = [(label,.int)] := by
  apply Classify.fields_of_actions v
  intro file hf k mem act
  rcases cases file hf k mem with ((old | ⟨fn,_⟩) | ⟨_,u⟩) | ⟨fn,_⟩
  · exact old
  · cases fn.symm.trans act
  · cases u.kind.symm.trans act
  · cases fn.symm.trans act

/-- Preserve the earlier translation certificate on the old branch.
On a typed chain, translation can instead consume the final readings. -/
theorem step_with (v : Valid g m src) (hf : g.files = [f])
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Old h ∨ Shape h) :
    Advance src.layout h (fun id mid =>
      After h (Post src.layout h) id mid ∧ (¬ Shape h → Saved src.layout id h mid)) := by
  by_cases shape : Shape h
  · obtain ⟨ps,plan⟩ := derive v hf mem shape
    intro ready scalar basis ds
    obtain ⟨mid,run,tail,mode,units,prior,tables,read⟩ := advance shape.1 plan ready scalar basis ds
    exact ⟨mid,run,tail,mode,units,prior,tables,(fun last body unchanged =>
      ⟨fun _ => ⟨ps,plan,read last body unchanged⟩,fun miss => (miss shape).elim⟩),
      fun miss => (miss shape).elim⟩
  have old : VisitWith src.layout h (TagLet.Post src.layout h) := by
    rcases form.resolve_right shape with prior | ⟨c,u⟩
    · have source := Classify.source v hf layout mem prior
      intro id st hs ready scalar basis ds
      obtain ⟨mid,run,tail,mode,units,keep,tables,saved,read⟩ :=
        Deep.visit v hf layout mem source ready scalar basis ds
      exact ⟨mid,run,tail,mode,units,keep,tables,saved,fun last body =>
        ⟨read last body,fun _ matchCopy => (matchCopy.excludes prior).elim⟩⟩
    obtain ⟨_,_,tree,lim⟩ := TagLet.derive v hf mem layout u
    exact TagLet.visit u tree lim
  intro ready scalar basis ds
  obtain ⟨mid,run,tail,mode,units,prior,tables,saved,read⟩ := old ready scalar basis ds
  exact ⟨mid,run,tail,mode,units,prior,tables,(fun last body _ =>
    ⟨fun yes => (shape yes).elim,fun _ => read last body⟩),fun _ => saved⟩

theorem step (v : Valid g m src) (hf : g.files = [f])
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Old h ∨ Shape h) :
    Advance src.layout h (After h (Post src.layout h)) := by
  intro id st hs ready scalar basis ds
  obtain ⟨mid,run,tail,mode,units,prior,tables,read,_⟩ :=
    step_with v hf layout mem form ready scalar basis ds
  exact ⟨mid,run,tail,mode,units,prior,tables,read⟩

/-- Keep unit and layout evidence through lowering. All other bodies
already supply a translation at this same final state. -/
theorem produced_scoped (v : Valid g m src) {test : Header → Prop} {reads : Header → St → Prop}
    (layout : src.layout.fields = [(label,.int)])
    (steps : ∀ {f}, g.files = [f] → ∀ h ∈ f.ast.items.flatMap headers,
      Advance src.layout h (fun i t => After h (reads h) i t ∧
        (¬ test h → Saved src.layout i h t))) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧ Unchanged st last ∧ PlainScope last ∧
      CoveredBody.Scalar src.layout id last ∧ last.typeUnits[id]? = some 0 ∧
      ∀ h ∈ f.ast.items.flatMap headers,
        reads h last ∧ (¬ test h → Translated h id last) := by
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,p⟩ := prepare v
  have ready := recording_start v p.file p.start
  have basis : Basis src.layout st := by
    obtain ⟨other,o,_,z,hg,models,decl,_,b⟩ := start v
    obtain rfl := List.singleton_inj.mp (hg.symm.trans p.file)
    obtain rfl := List.singleton_inj.mp (models.symm.trans p.models)
    rw [p.decl,Except.ok.injEq,Prod.mk.injEq] at decl
    exact decl.2.symm ▸ b
  have scalar := p.scalar label layout
  obtain ⟨checked,run,b,tables,mode,table,frame,results⟩ :=
    advance_loop (post := fun h i t =>
      After h (reads h) i t ∧ (¬ test h → Saved src.layout i h t))
      ready scalar p.start.fresh.synthetic basis
      (steps p.file) []
  have bodies : Check.defineCallables.run st = .ok ([],checked) := by rw [p.start.traversal,run]
  have result := p.finish v bodies (frame 0 (fun _ _ => Nat.zero_le _)).toStable b.plain.cur mode
  have lower : Unchanged checked (paths.lowered id checked) := by
    constructor <;> simp only [Paths.lowered,Paths.withState,Paths.actions,Paths.write,Capture.resolve]
  have final := scalar.transfer result.stable
  have unit : (paths.lowered id checked).typeUnits[id]? = some 0 := by
    have units : (paths.lowered id checked).typeUnits = st.typeUnits := by
      simp only [Paths.lowered,Paths.withState,Paths.actions,Paths.write,Capture.resolve,table]
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (scalar.slot layout)
    rw [units,declaration_units v p.file p.models p.decl,Array.getElem?_replicate,ite_eq_left lt]
  have scope : PlainScope (paths.lowered id checked) := by
    constructor <;> simp only [Paths.lowered,Paths.withState,Paths.actions,Paths.write,Capture.resolve]
    · exact b.plain.cur
    · exact b.plain.root
    · exact b.plain.subs
    · exact b.plain.structs
    · exact b.plain.types
  refine ⟨f,mo,sp,xs,ys,paths,id,st,checked,_,result,tables.trans lower,scope,final,unit,?_⟩
  intro h mem
  obtain ⟨mid,earlier,unchanged,read,saved⟩ := results h mem
  have body := body_at mem earlier result.lower.stable result.lower.reads
  exact ⟨read _ body (unchanged.trans lower),fun miss => saved miss _ body result.plain final⟩

theorem produced_for (v : Valid g m src) {test : Header → Prop} {reads : Header → St → Prop}
    (layout : src.layout.fields = [(label,.int)])
    (steps : ∀ {f}, g.files = [f] → ∀ h ∈ f.ast.items.flatMap headers,
      Advance src.layout h (fun i t => After h (reads h) i t ∧
        (¬ test h → Saved src.layout i h t))) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧ Unchanged st last ∧
      CoveredBody.Scalar src.layout id last ∧ last.typeUnits[id]? = some 0 ∧
      ∀ h ∈ f.ast.items.flatMap headers,
        reads h last ∧ (¬ test h → Translated h id last) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,tables,_,rest⟩ := produced_scoped v layout steps
  exact ⟨_,_,_,_,_,_,_,_,_,_,r,tables,rest⟩

theorem produced (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧ Unchanged st last ∧
      CoveredBody.Scalar src.layout id last ∧ last.typeUnits[id]? = some 0 ∧
      ∀ h ∈ f.ast.items.flatMap headers,
        Post src.layout h last ∧ (¬ Shape h → Translated h id last) := by
  obtain ⟨_,layout⟩ := fields v cases
  exact produced_for (test := Shape) (reads := Post src.layout) v layout
    (fun hf h mem => step_with v hf layout mem (cases _ (by rw [hf]; simp) h mem))

/-- From the independent input, with no caller-chosen schema, plan,
checker state or success premise. Checked includes zero diagnostics,
actual lowerModel, Check.run false and Front.run. -/
theorem front (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧ Unchanged st last ∧
      ∀ h ∈ f.ast.items.flatMap headers, Post src.layout h last := by
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,u,_,_,post⟩ := produced v cases
  exact ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,u,fun h mem => (post h mem).1⟩

end Pipeline.Surface.Tr.Fragment.TypedChain
