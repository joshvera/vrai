import Pipeline.Surface.Tr.FragmentAnnotatedGuard

/-! # Experimental F0019 / #248, final annotation resolution and recorded guard terms -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check Mixed Variant Inventory TypedChain LocalTail
open CompareGuards (atFuel)
open LocalGuards (Recorded)
open Sorted (bindingScanner)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp : Span} {w : Writes}
  {g : Graph} {src : Source} {m : String} {f : SourceFile}

/-- The same writes in the same order and the same sufficient fuel
for every previously recognized sequence. -/
theorem analyze_keep (old : bindingScanner.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = bindingScanner.budget ss := by
  unfold budget Series.Scanner.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [Series.Scanner.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep (typed_keep (arithmetic_keep (compare_keep (formula_keep (nested_keep (inspect_keep first)))))),
      Option.bind_eq_bind,Option.bind_some,more,pure,cost,Series.Scanner.cost,first]
    exact ⟨trivial,by omega⟩

theorem analyze_outer (old : Outer.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = Outer.budget ss := by
  unfold budget Outer.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [Outer.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep (typed_keep (arithmetic_keep (compare_keep (formula_keep (nested_keep first))))),
      Option.bind_eq_bind,Option.bind_some,more,pure,
      cost,Outer.cost,first]
    exact ⟨trivial,by omega⟩

namespace Outer

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

end Outer

theorem analyze_blocks (old : Blocks.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = Blocks.budget ss := by
  unfold budget Blocks.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [Blocks.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep (typed_keep (arithmetic_keep (compare_keep (formula_keep first)))),Option.bind_eq_bind,Option.bind_some,more,pure,
      cost,Blocks.cost,first]
    exact ⟨trivial,by omega⟩

namespace Blocks

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

end Blocks

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 772 ∧
    Plan sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

theorem coverage_keep (old : bindingScanner.family.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep (typed_keep (arithmetic_keep (compare_keep (formula_keep (nested_keep (inspect_keep ok))))))⟩

theorem coverage_outer (old : Outer.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep (typed_keep (arithmetic_keep (compare_keep (formula_keep (nested_keep ok)))))⟩

theorem coverage_blocks (old : Blocks.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep (typed_keep (arithmetic_keep (compare_keep (formula_keep ok))))⟩

theorem analyze_operators (old : Operators.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = Operators.budget ss := by
  unfold budget Operators.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [Operators.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep (typed_keep (arithmetic_keep (compare_keep first))),Option.bind_eq_bind,Option.bind_some,more,pure,
      cost,Operators.cost,first]
    exact ⟨trivial,by omega⟩

namespace Operators

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

end Operators

theorem coverage_operators (old : Operators.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep (typed_keep (arithmetic_keep (compare_keep ok)))⟩

theorem analyze_comparisons (old : Comparisons.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = Comparisons.budget ss := by
  unfold budget Comparisons.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [Comparisons.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep (typed_keep (arithmetic_keep first)),Option.bind_eq_bind,Option.bind_some,more,pure,
      cost,Comparisons.cost,first]
    exact ⟨trivial,by omega⟩

namespace Comparisons

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

end Comparisons

theorem coverage_comparisons (old : Comparisons.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep (typed_keep (arithmetic_keep ok))⟩

theorem analyze_arithmetic (old : ArithmeticGuards.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = ArithmeticGuards.budget ss := by
  unfold budget ArithmeticGuards.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [ArithmeticGuards.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep (typed_keep first),Option.bind_eq_bind,Option.bind_some,more,pure,
      cost,ArithmeticGuards.cost,first]
    exact ⟨trivial,by omega⟩

namespace ArithmeticGuards

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

end ArithmeticGuards

theorem coverage_arithmetic (old : ArithmeticGuards.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep (typed_keep ok)⟩

theorem analyze_typed (old : TypedGuards.analyze sp ss = some w) :
    analyze sp ss = some w ∧ budget ss = TypedGuards.budget ss := by
  unfold budget TypedGuards.budget
  induction ss generalizing w with
  | nil => exact ⟨old,rfl⟩
  | cons b ss ih =>
    cases b <;> try contradiction
    simp only [TypedGuards.analyze,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at old
    obtain ⟨_,first,_,tail,rfl⟩ := old
    obtain ⟨more,price⟩ := ih tail
    simp only [analyze,root_keep first,Option.bind_eq_bind,Option.bind_some,more,pure,
      cost,TypedGuards.cost,first]
    exact ⟨trivial,by omega⟩

namespace TypedGuards

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ Conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ Form h

end TypedGuards

theorem coverage_typed (old : TypedGuards.Coverage g) : Coverage g := by
  intro f mem h hit
  rcases old f mem h hit with prior | ⟨act,ss,sp,b,shape,forms⟩
  · exact .inl prior
  refine .inr ⟨act,ss,sp,b,shape,?_⟩
  intro st member
  obtain ⟨_,_,_,eq,ok⟩ := forms st member
  exact ⟨_,_,_,eq,root_keep ok⟩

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
  obtain ⟨has,limit,w,plan⟩ := derive pos sig input (Sequential.budgets v hf _ mem) shape forms
  obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ :=
    plan.advance limit has act shape ready scalar basis ds
  have bound : budget ss ≤ 772 := by unfold budget; omega
  exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (old yes).elim,fun _ => ⟨ss,sp,outer,w,shape,act,has,bound,plan,read last body unchanged⟩⟩),
    fun miss => (miss (.inr (fun earlier => old (.inl (.inl earlier))))).elim⟩

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧ PlainScope last ∧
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
  obtain ⟨f,mo,sp,xs,ys,paths,id,st,checked,last,r,tables,scope,scalar,unit,read⟩ :=
    produced_scoped (test := fun h => Scoped.Shape h ∨ ¬ Branch.Prior h)
      (reads := Post src.layout) v layout
      (fun hf h mem => advance v hf layout mem (cases _ (by rw [hf]; simp) h mem))
  have owner : last.names.get? src.layout.state = some (.def_ id) := by
    rw [tables.names,r.prepared.start.owner.hit]
  suffices ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last ∧ Translated h id last by
    have all : Translations f id last := fun h mem => (this h mem).2
    exact ⟨_,_,_,_,_,_,_,_,_,_,r,scope,all,r.selected_terms scalar unit all,
      tables,r.state_of scalar,fun h mem => (this h mem).1⟩
  intro h mem
  obtain ⟨post,saved⟩ := read h mem
  have sig := (signature_inputs v r.prepared.file).typed h mem
  have plain := r.plain
  have prior := post.1
  by_cases old : Guarded.Prior h
  · exact ⟨⟨prior,fun miss => (miss old).elim⟩,old.translated sig plain (prior old) saved⟩
  obtain ⟨ss,sp,detail⟩ := post.2 old
  obtain ⟨b,w,shape,act,has,bound,plan,recorded⟩ := detail
  have run := fun k => plan.finish recorded shape scope has plain scalar owner (k := k)
  have entry := CompareGuards.entry shape plain
  refine ⟨⟨prior,fun _ => ⟨ss,sp,⟨b,w,shape,act,has,bound,plan,recorded⟩,run,entry⟩⟩,?_,?_⟩
  · intro next a
    obtain rfl := a.receiver has
    obtain ⟨x,ok⟩ := run 1000 (by omega)
    exact ⟨x,entry.trans ok⟩
  · intro fn
    cases fn.symm.trans act

end Pipeline.Surface.Tr.Fragment.Annotated
