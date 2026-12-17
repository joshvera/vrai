import Pipeline.Surface.Tr.Whole.Records.Requests

/-! Lift independent layout and body rules through the two model translators.
Each list is traversed once in source order, including repeated references. -/

namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open Whole2 (Ref)
open Preservation.Extension (Step Pred Checks Built Readings Points assemble refs)

structure Grammar where
  layout : Input → Prop
  initial : Input → Prop
  next : Input → Prop
  test : Input → Ref → Prop

structure Covered (grammar : Grammar) (p : Input) : Prop where
  layout : grammar.layout p
  initial : grammar.initial p
  next : grammar.next p
  tests : ∀ r ∈ p.predicates, grammar.test p r

def LayoutResult (p : Input) (gen : Option (Pred p.S)) :=
  stateOf p.st = .ok (.def_ p.id,p.S) ∧
  typeOkOf p.st (.def_ p.id) p.S p.init.unit = .ok gen

def First (p : Input) (a : Preservation.Extension.Initial p.S) :=
  stepActOf p.st p.S p.init.resolved (fun _ => none) false = .ok a

def Later (p : Input) (b : Step p.S) :=
  stepActOf p.st p.S p.next.resolved (Model.selfTy p.S) true = .ok b

structure Sound (grammar : Grammar) : Prop where
  layout : ∀ {p}, grammar.layout p → ∃ gen, LayoutResult p gen
  initial : ∀ {p}, grammar.initial p → ∃ a, First p a
  next : ∀ {p}, grammar.next p → ∃ b, Later p b
  test : ∀ {p r}, grammar.test p r →
    ∃ t, statePredFn p.st p.S (fun _ => none) r.resolved = .ok t

abbrev ClosedTest := Tm .empty (fun _ => none) .bool

def checksA (ts : List ClosedTest) (p : Input) (gen : Option (Pred p.S)) (cs isafe : List (Pred p.S)) : Checks p.S :=
  { assumes := ts, typeOk := gen, invs := isafe, constraints := cs, fair := [],
    stepConstraints := [], stepProps := [], terminal := none, deadlock := p.deadlock }

def resultA (ts : List ClosedTest) (p : Input) (gen : Option (Pred p.S)) (cs isafe : List (Pred p.S))
    (a : Preservation.Extension.Initial p.S) (b : Step p.S) (ok : ((checksA ts p gen cs isafe).model a b).Typed p.S) :
    TFull :=
  { model := ⟨(checksA ts p gen cs isafe).model a b,p.S,ok⟩, state := p.init.owner.text,
    invNames := (gen.map fun _ => typesName).toList ++ names (items p.invariants),
    constraintNames := names (items p.constraints), inductiveInv := some gen.toList,
    stabs := [], props := [], propErrs := [], ignored := [], leads := [],
    stepConstraintNames := [], stepPropNames := [], terminalName := none, rankings := .ok [] }

def RetainsWith (ts : List ClosedTest) (p : Input) (t : TFull) : Prop :=
  ∃ gen cs isafe a b ok, LayoutResult p gen ∧ First p a ∧ Later p b ∧
    Aligned p.st p.S (items p.constraints) cs ∧ Aligned p.st p.S (items p.invariants) isafe ∧
    t = resultA ts p gen cs isafe a b ok

abbrev checks := checksA []
abbrev result := resultA []
abbrev Retains := RetainsWith []

variable {frame : Frame} {g : _root_.Surface.Graph} {m : String} {p : Input}

private theorem settings (p : Input) :
    settingIn p.entries "init" = some (expr p.init) ∧
    settingIn p.entries "next" = some (expr p.next) ∧
    refs (settingIn p.entries) "constraints" = (items p.constraints).map expr ∧
    refs (settingIn p.entries) "invariants" = (items p.invariants).map expr ∧
    (match settingIn p.entries "deadlock" with
      | none => p.deadlock = true
      | some (.mk (.bool b) _) => p.deadlock = b
      | _ => False) := by
  unfold Input.entries Input.requests Input.actions Input.deadlock
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem absent (p : Input) (k : String)
    (hk : k ∉ ["init","next","constraints","invariants","deadlock"]) :
    settingIn p.entries k = none := by
  simp at hk
  unfold Input.entries Input.requests Input.actions
  cases p.constraints <;> cases p.invariants <;> cases p.flag <;>
    simp [group,Whole2.flags,Ref.entry,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,
      Ne.symm hk.2.2.1,Ne.symm hk.2.2.2.1,Ne.symm hk.2.2.2.2]

variable {q : Preservation.Extension.Settings} {ts : List ClosedTest}

private theorem build (p : Input) {gen cs isafe}
    (same : ∀ k, "assumptions" ≠ k → q k = settingIn p.entries k)
    (terms : (refs q "assumptions").mapM (assumption p.st) = .ok ts)
    (layout : LayoutResult p gen)
    (allow : ((items p.constraints).map expr).mapM (statePred p.st p.S) = .ok cs)
    (safe : ((items p.invariants).map expr).mapM (statePred p.st p.S) = .ok isafe) :
    Built p.st q p.unit p.init.unit (.def_ p.id) (checksA ts p gen cs isafe) := by
  obtain ⟨_,_,hc,hi,hd⟩ := settings p
  constructor
  case assumes => exact terms
  case typeOk => exact layout.2
  case invs => unfold refs at *; rw [same _ (by decide),hi]; exact safe
  case constraints => unfold refs at *; rw [same _ (by decide),hc]; exact allow
  case deadlock => rw [same _ (by decide)]; exact hd
  all_goals
    simp only [refs,same "fairness" (by decide),same "step_constraints" (by decide),
      same "step_properties" (by decide),same "terminal" (by decide),absent p "fairness" (by decide),
      absent p "step_constraints" (by decide),absent p "step_properties" (by decide),
      absent p "terminal" (by decide)] <;> rfl

private theorem full (v : Valid frame g m p)
    (read : Readings p.st q p.unit)
    (same : ∀ k, "assumptions" ≠ k → q k = settingIn p.entries k)
    (ignored : ignoredOf p.st true [] = [])
    {gen cs isafe a b} (layout : LayoutResult p gen) (first : First p a) (later : Later p b)
    (built : Built p.st q p.unit p.init.unit (.def_ p.id) (checksA ts p gen cs isafe))
    (allow : ((items p.constraints).map expr).mapM (refName p.st) = .ok (names (items p.constraints)))
    (safe : ((items p.invariants).map expr).mapM (refName p.st) = .ok (names (items p.invariants))) :
    ∃ ok, trFull p.st = .ok (resultA ts p gen cs isafe a b ok) := by
  obtain ⟨es,ex,keys⟩ := read.expanded
  obtain ⟨i,n,hc,hi,_⟩ := settings p
  have qi := (same "init" (by decide)).trans i
  have qn := (same "next" (by decide)).trans n
  have active := read.active (by rw [qi]; simp)
  have init : Points p.st q p.unit "init" p.init.resolved :=
    ⟨p.init.path,p.init.valueSpan,qi,v.init.site,v.init.table⟩
  have next : Points p.st q p.unit "next" p.next.resolved :=
    ⟨p.next.path,p.next.valueSpan,qn,v.next.site,v.next.table⟩
  obtain ⟨⟨model,s,ok⟩,tr,ty,target⟩ :=
    assemble read v.plain.effects init next layout.1 built first later
  change s = p.S at ty
  change model = _ at target
  subst s model
  have behavior : behaviorOf p.st = .ok ⟨p.unit,p.init.owner.text,p.init.resolved,p.next.resolved⟩ := by
    simp only [behaviorOf,ex,keys,Bind.bind,Except.bind,qi,qn,expr,refPath,pure,Except.pure,Ref.path,
      v.init.site,v.init.table,v.next.site,v.next.table,v.plain.effects]
    rfl
  unfold refs at hc hi
  refine ⟨ok,?_⟩
  simp only [trFull,trFullFrom,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,behavior,
    layout.1,show p.init.resolved.2.1 = p.init.unit from rfl,layout.2,propsOf,trRankings,
    read.setting,same "step_constraints" (by decide),
    same "step_properties" (by decide),
    same "terminal" (by decide),
    same "fairness" (by decide),
    same "properties" (by decide),
    same "inductive" (by decide),
    same "rankings" (by decide),
    same "constraints" (by decide),
    same "invariants" (by decide),
    absent p "step_constraints" (by decide),absent p "step_properties" (by decide),
    absent p "terminal" (by decide),absent p "fairness" (by decide),
    absent p "properties" (by decide),absent p "inductive" (by decide),
    absent p "rankings" (by decide),hc,hi,allow,safe]
  erw [ignored]
  simp only [Bool.not_false,↓reduceIte,ite_self]
  cases gen <;> rfl

theorem completeWithAssumptions {grammar : Grammar} (rules : Sound grammar)
    (v : Valid frame g m p) (h : Covered grammar p)
    (read : Readings p.st q p.unit)
    (same : ∀ k, "assumptions" ≠ k → q k = settingIn p.entries k)
    (terms : (refs q "assumptions").mapM (assumption p.st) = .ok ts)
    (ignored : ignoredOf p.st true [] = []) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ RetainsWith ts p t := by
  obtain ⟨gen,layout⟩ := rules.layout h.layout
  obtain ⟨a,first⟩ := rules.initial h.initial
  obtain ⟨b,later⟩ := rules.next h.next
  obtain ⟨cs,ac,hc,nc⟩ := aligned (rs := items p.constraints) (S := p.S)
    (fun r hr => v.installed r (List.mem_append_left _ hr))
    (fun r hr => rules.test (h.tests r (List.mem_append_left _ hr)))
  obtain ⟨isafe,ai,hi,ni⟩ := aligned (rs := items p.invariants) (S := p.S)
    (fun r hr => v.installed r (List.mem_append_right _ hr))
    (fun r hr => rules.test (h.tests r (List.mem_append_right _ hr)))
  obtain ⟨ok,hit⟩ := full v read same ignored layout first later (build p same terms layout hc hi) nc ni
  obtain ⟨file,head⟩ := v.entry
  have front : Front.run g m = .ok p.st := by rw [Front.run,v.checked]; rfl
  have accepted := accept_iff.mpr ⟨file,p.st,head,front,hit,by
    simp only [disciplineOf,boundOf,v.plain.effects]; rfl⟩
  exact ⟨_,front,hit,accepted,rfl,ok,gen,cs,isafe,a,b,ok,layout,first,later,ac,ai,rfl⟩

/-- Shared assembly after proving that the expanded entries have exactly the
requested settings. A frame may retain other checked declarations. -/
theorem completeOfReadings {grammar : Grammar} (rules : Sound grammar)
    (v : Valid frame g m p) (h : Covered grammar p)
    (read : Readings p.st (settingIn p.entries) p.unit)
    (ignored : ignoredOf p.st true [] = []) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t := by
  exact completeWithAssumptions rules v h read (fun _ _ => rfl) (by
    rw [refs, absent p "assumptions" (by decide)]; rfl) ignored

theorem complete {grammar : Grammar} (f : FrameSound frame) (rules : Sound grammar)
    (v : Valid frame g m p) (h : Covered grammar p) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t := by
  have ex := f.expand v.frameEvidence
  have ignored : ignoredOf p.st true [] = [] := by
    rw [ignoredOf,entriesOf,ex]
    unfold Input.entries Input.requests Input.actions
    cases p.constraints <;> cases p.invariants <;> cases p.flag <;> rfl
  exact completeOfReadings rules v h
    ⟨⟨_,ex,fun _ => rfl⟩,fun _ => f.active v.frameEvidence⟩ ignored

end Pipeline.Surface.Tr.Fragment.Whole.Records
