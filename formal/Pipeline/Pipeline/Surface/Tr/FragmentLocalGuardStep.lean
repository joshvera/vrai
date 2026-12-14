import Pipeline.Surface.Tr.FragmentLocalGuardRun

/-! # Experimental F0019 / #248, guard-local reads across the callable loop -/

namespace Pipeline.Surface.Tr.Fragment.LocalGuards
open _root_.Surface _root_.Surface.Check Mixed Variant Inventory TypedChain LocalTail
open CompareGuards (atFuel)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp : Span} {w : Writes}
  {g : Graph} {src : Source} {m : String} {f : SourceFile}

/-- A checked statement sequence enters the same callable loop regardless
of the operand grammar or its accounting for fuel. -/
theorem advanceScoped {outer} (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (fits : ∀ {p}, Syntax.Suffix p ss (.mk .selfValue sp) → Fits p w)
    (check : ∀ {p st id}, Syntax.Suffix p ss (.mk .selfValue sp) → Ready s h id st w.types →
      PlainScope st →
      (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st w.types w.names)) :
    Advance s h (After h (Recorded s h w)) := by
  intro id st hs ready scalar _ ds
  obtain ⟨pos,_,sig,hit,_⟩ := ready.inputs h (.head _)
  obtain ⟨_,sub,loc⟩ := pos.suffix shape
  have fit := Sequential.widen (fits loc) sub
  let start := enterBody id h st
  have slots : Ready s h id start w.types :=
    ⟨⟨scalar.layout,scalar.concrete⟩,fun _ => .self has (by simp [start,enterBody,bodyContext,has]),
      fit.1.unique,fun w m => ready.fresh (.head _) (fit.1.inside w m)⟩
  have checked : (checkBody id h.2).run start =
      .ok ((),write id (headerKey h) start w.types w.names) := by
    rw [checkBody,act,shape]
    have plain := ready.scope.plain
    exact check loc slots ⟨plain.cur,plain.root,plain.subs,plain.structs,plain.types⟩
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

theorem advanceRecorded {outer} (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (fits : ∀ {p}, Syntax.Suffix p ss (.mk .selfValue sp) → Fits p w)
    (check : ∀ {p st id}, Syntax.Suffix p ss (.mk .selfValue sp) → Ready s h id st w.types →
      (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st w.types w.names)) :
    Advance s h (After h (Recorded s h w)) :=
  advanceScoped has act shape fits (fun loc slots _ => check loc slots)

theorem Leaves.Plan.advance {outer} (plan : Leaves.Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) :=
  advanceRecorded has act shape plan.range (fun loc => plan.run loc has)

theorem Blend.Plan.advance {outer} (plan : Blend.Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) :=
  (Leaves.liftPlan plan).advance has act shape

theorem Links.Plan.advance {outer} (plan : Links.Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) :=
  (Blend.liftPlan plan).advance has act shape

theorem Flags.Plan.advance {outer} (plan : Flags.Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) :=
  (Links.liftPlan plan).advance has act shape

theorem Boolean.Plan.advance {outer} (plan : Boolean.Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) :=
  (Flags.liftPlan plan).advance has act shape

theorem Plan.advance {outer} (plan : Plan s h sp ss w) (has : h.2.selfParam.isSome = true)
    (act : h.2.kind = .action) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Advance s h (After h (Recorded s h w)) :=
  (Boolean.liftPlan plan).advance has act shape

/-- Keep the narrower plan as evidence for the old callers. Only
the execution and rendering phases need its Boolean embedding. -/
structure Family where
  conditions : List SStmt → Prop
  plan : Schema → Header → Span → List SStmt → Writes → Prop
  lift : ∀ {s h sp ss w}, plan s h sp ss w → Boolean.Plan s h sp ss w
  derive : ∀ {s h ss sp outer}, Syntax.Placed h.2 → Signature s h → BodyInput s h →
    Sequential.Budget s h → h.2.body = .mk ss (.mk .selfValue sp) outer → conditions ss →
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧
      ∀ label, s.fields = [(label,.int)] → ∃ w, plan s h sp ss w

def comparison : Family := ⟨Conditions,Plan,Boolean.liftPlan,derive⟩
def Boolean.family : Family := ⟨Boolean.Conditions,Boolean.Plan,fun plan => plan,Boolean.derive⟩

/-- Share the callable loop and fuel argument while keeping the exact plan
promised by each public theorem. The earlier Family.lift still returns
the narrower Boolean plan, even for a caller-defined family. -/
structure Engine where
  conditions : List SStmt → Prop
  plan : Schema → Header → Span → List SStmt → Writes → Prop
  lift : ∀ {s h sp ss w}, plan s h sp ss w → Flags.Plan s h sp ss w
  derive : ∀ {s h ss sp outer}, Syntax.Placed h.2 → Signature s h → BodyInput s h →
    Sequential.Budget s h → h.2.body = .mk ss (.mk .selfValue sp) outer → conditions ss →
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧
      ∀ label, s.fields = [(label,.int)] → ∃ w, plan s h sp ss w

def Flags.family : Engine := ⟨Flags.Conditions,Flags.Plan,fun plan => plan,Flags.derive⟩

def Family.engine (F : Family) : Engine :=
  ⟨F.conditions,F.plan,fun plan => Flags.liftPlan (F.lift plan),F.derive⟩

/-- The callable induction uses a common executable plan. The original
plan remains in the final postcondition, including for Engine clients
that require the narrower copy-only syntax. -/
structure Driver where
  conditions : List SStmt → Prop
  plan : Schema → Header → Span → List SStmt → Writes → Prop
  lift : ∀ {s h sp ss w}, plan s h sp ss w → Links.Plan s h sp ss w
  derive : ∀ {s h ss sp outer}, Syntax.Placed h.2 → Signature s h → BodyInput s h →
    Sequential.Budget s h → h.2.body = .mk ss (.mk .selfValue sp) outer → conditions ss →
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧
      ∀ label, s.fields = [(label,.int)] → ∃ w, plan s h sp ss w

def Links.family : Driver := ⟨Links.Conditions,Links.Plan,fun plan => plan,Links.derive⟩

def Engine.driver (F : Engine) : Driver :=
  ⟨F.conditions,F.plan,fun plan => Links.liftPlan (F.lift plan),F.derive⟩

/-- Reuse one callable induction without widening any caller's plan.
Execution and rendering must work for every plan the source derivation
produces, including arbitrary fuel above the syntax bound. -/
structure Execution where
  conditions : List SStmt → Prop
  plan : Schema → Header → Span → List SStmt → Writes → Prop
  derive : ∀ {s h ss sp outer}, Syntax.Placed h.2 → Signature s h → BodyInput s h →
    Sequential.Budget s h → h.2.body = .mk ss (.mk .selfValue sp) outer → conditions ss →
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧
      ∀ label, s.fields = [(label,.int)] → ∃ w, plan s h sp ss w
  execute : ∀ {s h sp ss w outer}, plan s h sp ss w → h.2.selfParam.isSome = true →
    h.2.kind = .action → h.2.body = .mk ss (.mk .selfValue sp) outer →
    Advance s h (After h (Recorded s h w))
  render : ∀ {s h sp ss w last id outer}, Recorded s h w last → plan s h sp ss w →
    h.2.body = .mk ss (.mk .selfValue sp) outer → h.2.selfParam.isSome = true →
    NamedLt.Plain last → CoveredBody.Scalar s id last → last.names.get? s.state = some (.def_ id) →
    ∀ {k}, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t

def Leaves.family : Execution :=
  ⟨Leaves.Conditions,Leaves.Plan,Leaves.derive,fun p => p.advance,fun r p => r.renderLeaves p⟩

def Blend.family : Execution :=
  ⟨Blend.Conditions,Blend.Plan,Blend.derive,fun p => p.advance,fun r p => r.renderBlend p⟩

def Driver.execution (F : Driver) : Execution :=
  ⟨F.conditions,F.plan,F.derive,fun p => (F.lift p).advance,fun r p => r.renderLinks (F.lift p)⟩

/-- Separate the price charged to independent syntax from the translation
fuel it buys. Legacy plans keep their original bound and fuel function. -/
structure Measured (cost budget : List SStmt → Nat) (cap : Nat) where
  upper : cap ≤ 1000
  bound : ∀ ss, cost ss ≤ 256 → budget ss ≤ cap
  conditions : List SStmt → Prop
  plan : Schema → Header → Span → List SStmt → Writes → Prop
  derive : ∀ {s h ss sp outer}, Syntax.Placed h.2 → Signature s h → BodyInput s h →
    Sequential.Budget s h → h.2.body = .mk ss (.mk .selfValue sp) outer → conditions ss →
    h.2.selfParam.isSome = true ∧ cost ss ≤ 256 ∧
      ∀ label, s.fields = [(label,.int)] → ∃ w, plan s h sp ss w
  execute : ∀ {s h sp ss w outer}, plan s h sp ss w → h.2.selfParam.isSome = true →
    h.2.kind = .action → h.2.body = .mk ss (.mk .selfValue sp) outer →
    Advance s h (After h (Recorded s h w))
  render : ∀ {s h sp ss w last id outer}, Recorded s h w last → plan s h sp ss w →
    h.2.body = .mk ss (.mk .selfValue sp) outer → h.2.selfParam.isSome = true →
    NamedLt.Plain last → CoveredBody.Scalar s id last → last.names.get? s.state = some (.def_ id) →
    ∀ {k}, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t

namespace Measured
variable {cost budget : List SStmt → Nat} {cap : Nat} (F : Measured cost budget cap)

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ F.conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ F.Form h

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ cap ∧
    F.plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Guarded.Prior h ∨ F.Form h) :
    Advance src.layout h (fun id mid =>
      After h (F.Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) := by
  intro id st hs ready scalar basis ds
  by_cases old : Guarded.Prior h
  · obtain ⟨mid,loop,tail,mode,units,keep,tables,read,saved⟩ :=
      Branch.structural_step v hf layout mem old ready scalar basis ds
    exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
      ⟨fun _ => read last body unchanged,fun miss => (miss old).elim⟩),saved⟩
  obtain ⟨act,ss,sp,outer,shape,forms⟩ := form.resolve_left old
  obtain ⟨pos,input,sig,_⟩ := ready.inputs h (.head _)
  obtain ⟨has,limit,plans⟩ := F.derive pos sig input (Sequential.budgets v hf _ mem) shape forms
  obtain ⟨w,plan⟩ := plans label layout
  obtain ⟨mid,loop,tail,mode,units,keep,tables,read⟩ :=
    F.execute plan has act shape ready scalar basis ds
  have bound := F.bound ss limit
  exact ⟨mid,loop,tail,mode,units,keep,tables,(fun last body unchanged =>
    ⟨fun yes => (old yes).elim,fun _ => ⟨ss,sp,outer,w,shape,act,has,bound,plan,read last body unchanged⟩⟩),
    fun miss => (miss (.inr (fun earlier => old (.inl (.inl earlier))))).elim⟩

theorem terms (v : Valid g m src) (cases : F.Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h last := by
  have fields : ∃ label, src.layout.fields = [(label,.int)] := by
    apply CompareGuards.fields_of v
    intro file hf h mem
    rcases cases file (by rw [hf]; simp) h mem with old | ⟨_,_,_,_,shape,forms⟩
    · exact .inl old
    exact .inr (F.derive ((header_ranges v.2.1 hf).1 h mem)
      ((signature_inputs v hf).typed h mem) (body_inputs v hf h mem)
      (Sequential.budgets v hf h mem) shape forms).1
  obtain ⟨_,layout⟩ := fields
  refine CompareGuards.terms_for v layout (F.Post src.layout) (F.Final src.layout)
    (fun hf h mem => F.advance v hf layout mem (cases _ (by rw [hf]; simp) h mem)) ?_
  intro h last id post sig plain scalar owner saved
  have prior := post.1
  by_cases old : Guarded.Prior h
  · exact ⟨⟨prior,fun miss => (miss old).elim⟩,old.translated sig plain (prior old) saved⟩
  obtain ⟨ss,sp,detail⟩ := post.2 old
  obtain ⟨b,w,shape,act,has,bound,plan,recorded⟩ := detail
  have run := fun k => F.render recorded plan shape has plain scalar owner (k := k)
  have entry := CompareGuards.entry shape plain
  refine ⟨⟨prior,fun _ => ⟨ss,sp,⟨b,w,shape,act,has,bound,plan,recorded⟩,run,entry⟩⟩,?_,?_⟩
  · intro next a
    obtain rfl := a.receiver has
    obtain ⟨x,ok⟩ := run 1000 (Nat.le_trans bound F.upper)
    exact ⟨x,entry.trans ok⟩
  · intro fn
    cases fn.symm.trans act

end Measured

namespace Execution
variable (F : Execution)

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ F.conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ F.Form h

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 308 ∧
    F.plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

def measured : Measured cost budget 308 :=
  ⟨by decide,fun ss lim => by unfold budget; omega,
   F.conditions,F.plan,F.derive,F.execute,F.render⟩

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Guarded.Prior h ∨ F.Form h) :
    Advance src.layout h (fun id mid =>
      After h (F.Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) :=
  F.measured.advance v hf layout mem form

theorem terms (v : Valid g m src) (cases : F.Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h last :=
  F.measured.terms v cases

end Execution

namespace Driver
variable (F : Driver)

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ F.conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ F.Form h

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 308 ∧
    F.plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Guarded.Prior h ∨ F.Form h) :
    Advance src.layout h (fun id mid =>
      After h (F.Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) :=
  F.execution.advance v hf layout mem form

theorem terms (v : Valid g m src) (cases : F.Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h last :=
  F.execution.terms v cases

end Driver

namespace Engine
variable (F : Engine)

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ F.conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ F.Form h

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 308 ∧
    F.plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Guarded.Prior h ∨ F.Form h) :
    Advance src.layout h (fun id mid =>
      After h (F.Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) :=
  F.driver.advance v hf layout mem form

theorem terms (v : Valid g m src) (cases : F.Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h last :=
  F.driver.terms v cases

end Engine

namespace Family
variable (F : Family)

def Form (h : Header) :=
  h.2.kind = .action ∧ ∃ ss sp outer,
    h.2.body = .mk ss (.mk .selfValue sp) outer ∧ F.conditions ss

def Coverage (g : Graph) :=
  ∀ f ∈ g.files, ∀ h ∈ f.ast.items.flatMap headers, Guarded.Prior h ∨ F.Form h

def Detail (s : Schema) (h : Header) (last : St) (ss : List SStmt) (sp : Span) :=
  ∃ outer w, h.2.body = .mk ss (.mk .selfValue sp) outer ∧
    h.2.kind = .action ∧ h.2.selfParam.isSome = true ∧ budget ss ≤ 308 ∧
    F.plan s h sp ss w ∧ Recorded s h w last

def Post (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp)

def Final (s : Schema) (h : Header) (last : St) :=
  (Guarded.Prior h → Branch.MixedPost s h last) ∧
  (¬ Guarded.Prior h → ∃ ss sp, F.Detail s h last ss sp ∧
    (∀ k, budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) ∧
    stepActOf last .int (h.2,0,headerKey h) (Model.selfTy .int) true = atFuel h last ss sp 1000)

theorem advance (v : Valid g m src) (hf : g.files = [f]) {label}
    (layout : src.layout.fields = [(label,.int)]) (mem : h ∈ f.ast.items.flatMap headers)
    (form : Guarded.Prior h ∨ F.Form h) :
    Advance src.layout h (fun id mid =>
      After h (F.Post src.layout h) id mid ∧
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) :=
  F.engine.advance v hf layout mem form

theorem terms (v : Valid g m src) (cases : F.Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, F.Final src.layout h last :=
  F.engine.terms v cases

end Family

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
      (¬ (Scoped.Shape h ∨ ¬ Branch.Prior h) → Saved src.layout id h mid)) :=
  comparison.advance v hf layout mem form

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last :=
  comparison.terms v cases

namespace Boolean

def Final := family.Final

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last :=
  family.terms v cases

end Boolean

namespace Flags

def Final := family.Final

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last :=
  family.terms v cases

end Flags

namespace Links

def Final := family.Final

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last :=
  family.terms v cases

end Links

namespace Blend

def Final := family.Final

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last :=
  family.terms v cases

end Blend

namespace Leaves

def Final := family.Final

theorem terms (v : Valid g m src) (cases : Coverage g) :
    ∃ f mo sp xs ys paths id st checked last,
      Checked g m f src mo sp xs ys paths id st checked last ∧
      Translations f id last ∧ Terms src id last ∧ Unchanged st last ∧
      stateOf last = .ok (.def_ id,.int) ∧
      ∀ h ∈ f.ast.items.flatMap headers, Final src.layout h last :=
  family.terms v cases

end Leaves

end Pipeline.Surface.Tr.Fragment.LocalGuards
