import Pipeline.Surface.Tr.RangeState.Selection

/-! A direct model with a range. Retention fixes the entire typed model
and all metadata, including the generated inductive conjunct. -/

namespace Pipeline.Surface.Tr.RangeState
open _root_.Surface TypedTLA
open Fragment.Preservation.Extension

def Plan.checks (p : Plan) : Checks .int :=
  { assumes := [], typeOk := some p.bounds.invariant, invs := [], fair := [],
    constraints := [], stepConstraints := [], stepProps := p.edge.toList.map fun _ => binary p.bounds,
    terminal := none, deadlock := true }

def Plan.target (p : Plan) : Pipeline.Model :=
  { init := p.initializer.a, next := p.successor.a, invs := [p.bounds.invariant.e],
    cfg := elabCfg, deadlock := true, stepProps := p.edge.toList.map fun _ => (binary p.bounds).e }

def Plan.result (p : Plan) (ok : p.target.Typed .int) : TFull :=
  { model := ⟨p.target,.int,ok⟩, assumptionsOnly := false, state := p.bounds.owner,
    invNames := [typesName], stabs := [], props := [], propErrs := [], ignored := [], leads := [],
    constraintNames := [], stepConstraintNames := [],
    stepPropNames := p.edge.toList.map (·.header.name.text), terminalName := none,
    inductiveInv := some [p.bounds.invariant], rankings := .ok [] }

def Kept (p : Plan) (t : TFull) : Prop := ∃ ok, t = p.result ok

def Exact (g : _root_.Surface.Graph) (name : String) (st : Check.St) (p : Plan) (t : TFull) : Prop :=
  Front.run g name = .ok st ∧ trFull st = .ok t ∧ accept g name = .ok t ∧
    t.model.M.Typed t.model.S ∧ Kept p t

variable {p : Plan} {st : Check.St} {id : Nat}

theorem Tables.expanded (h : Tables p st id) : entriesIn st = .ok (p.entries,0) := by
  rw [entriesIn,h.entries]
  unfold Plan.entries
  cases p.edge <;> rfl

theorem Tables.reads (h : Tables p st id) : Readings st (settingIn p.entries) 0 := by
  refine ⟨⟨_,h.expanded,fun _ => rfl⟩,fun _ => ?_⟩
  rw [stateless,h.entries]
  rfl

theorem Tables.built (h : Tables p st id) :
    Built st (settingIn p.entries) 0 0 (.def_ id) p.checks := by
  constructor
  case typeOk => exact h.layout.generated
  case stepProps =>
    unfold Plan.entries Plan.checks
    cases edge : p.edge with
    | none => rfl
    | some e =>
      obtain ⟨f,r⟩ := h.edge e edge
      change [e.ref p.bounds].mapM (stepPred st .int) = .ok [binary p.bounds]
      rw [List.mapM_cons,edgeHit h.layout f r]; rfl
  all_goals unfold Plan.entries Plan.checks; cases p.edge <;> rfl

theorem Tables.model (h : Tables p st id) :
    ∃ ok, trModel st = .ok ⟨p.target,.int,ok⟩ := by
  have firstRef : Points st (settingIn p.entries) 0 "init" (resolved p.bounds p.initFn) := by
    refine ⟨⟨[ident p.bounds.owner p.firstRef.owner,ident p.initFn.name.text p.firstRef.member],
      p.firstRef.ref⟩,p.firstRef.ref,?_,h.init.lookup,h.init.decl⟩
    unfold Plan.entries
    cases p.edge <;> rfl
  have nextRef : Points st (settingIn p.entries) 0 "next" (resolved p.bounds p.nextFn) := by
    refine ⟨⟨[ident p.bounds.owner p.nextRef.owner,ident p.nextFn.name.text p.nextRef.member],
      p.nextRef.ref⟩,p.nextRef.ref,?_,h.next.lookup,h.next.decl⟩
    unfold Plan.entries
    cases p.edge <;> rfl
  obtain ⟨⟨m,s,ok⟩,tr,ty,target⟩ := assemble h.reads h.effects firstRef nextRef
    h.layout.stateOf h.built h.actions.1 h.actions.2
  have eq : p.checks.model p.initializer p.successor = p.target := by
    unfold Plan.target Plan.checks
    cases p.edge <;> rfl
  rw [eq] at target
  change m = p.target at target
  change s = .int at ty
  subst s m
  exact ⟨ok,tr⟩

theorem Tables.behavior (h : Tables p st id) :
    behaviorOf st = .ok ⟨0,p.bounds.owner,resolved p.bounds p.initFn,resolved p.bounds p.nextFn⟩ := by
  have start : settingIn p.entries "init" = some (p.firstRef.expr p.bounds p.initFn) := by
    unfold Plan.entries; cases p.edge <;> rfl
  have later : settingIn p.entries "next" = some (p.nextRef.expr p.bounds p.nextFn) := by
    unfold Plan.entries; cases p.edge <;> rfl
  simp only [behaviorOf,h.expanded,Bind.bind,Except.bind,start,later,Ref.expr,refPath,
    pure,Except.pure,h.init.lookup,h.init.decl,h.next.lookup,h.next.decl,h.effects]
  rfl

theorem Tables.names (h : Tables p st id) :
    (((setting st "step_properties").map listOf).getD []).mapM (refName st) =
      .ok (p.edge.toList.map (·.header.name.text)) := by
  rw [h.reads.setting]
  unfold Plan.entries
  cases edge : p.edge with
  | none => rfl
  | some e =>
    change [e.ref p.bounds].mapM (refName st) = .ok [e.header.name.text]
    rw [List.mapM_cons,refName,refHit (h.edge e edge).1]
    rfl

theorem Tables.full (h : Tables p st id) : ∃ ok, trFull st = .ok (p.result ok) := by
  obtain ⟨ok,tr⟩ := h.model
  have active : stateless st = false := by rw [stateless,h.entries]; rfl
  have absent : ∀ k : String, k ∉ ["init","next","step_properties"] → setting st k = none := by
    intro k hk
    simp at hk
    rw [h.reads.setting]
    unfold Plan.entries
    cases p.edge <;> simp [Ref.action,Property.entry,ident,settingIn,
      Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2]
  have ignored : ignoredOf st true [] = [] := by
    rw [ignoredOf,entriesOf,h.expanded]
    unfold Plan.entries
    cases p.edge <;> rfl
  refine ⟨ok,?_⟩
  simp only [trFull,trFullFrom,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,
    h.behavior,h.layout.stateOf,resolved,h.layout.generated,absent "constraints" (by decide),
    absent "invariants" (by decide),absent "step_constraints" (by decide),
    absent "terminal" (by decide),absent "fairness" (by decide),propsOf,trRankings,
    absent "properties" (by decide),absent "inductive" (by decide),absent "rankings" (by decide),
    h.names]
  erw [ignored]
  simp only [Bool.not_false,↓reduceIte,ite_self]
  rfl

/-- Successful recording check and the selected source/table facts suffice.
No hypothesis about translator output, fuel or discharge of a property. -/
theorem complete {g : _root_.Surface.Graph} {name : String} (sel : Selected g name p)
    (run : Check.checkModel g name true = .ok st) (h : Tables p st id) :
    ∃ t, Exact g name st p t := by
  obtain ⟨file,head,_⟩ := sel.entry
  obtain ⟨ok,full⟩ := h.full
  have front : Front.run g name = .ok st := by rw [Front.run,run]; rfl
  have accepted := accept_iff.mpr ⟨file,st,head,front,full,by
    simp only [disciplineOf,boundOf,h.effects]; rfl⟩
  exact ⟨_,front,full,accepted,accept_typed accepted,ok,rfl⟩

theorem rejectChanged {t : TFull} (changed : t.model.M.stepProps ≠ p.target.stepProps) :
    ¬Kept p t := by
  rintro ⟨_,rfl⟩
  exact changed rfl

end Pipeline.Surface.Tr.RangeState
