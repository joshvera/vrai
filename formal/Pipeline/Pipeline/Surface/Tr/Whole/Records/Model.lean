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

def checks (p : Input) (gen : Option (Pred p.S)) (cs isafe : List (Pred p.S)) : Checks p.S :=
  { assumes := [], typeOk := gen, invs := isafe, constraints := cs, fair := [],
    stepConstraints := [], stepProps := [], terminal := none, deadlock := p.deadlock }

def result (p : Input) (gen : Option (Pred p.S)) (cs isafe : List (Pred p.S))
    (a : Preservation.Extension.Initial p.S) (b : Step p.S) (ok : ((checks p gen cs isafe).model a b).Typed p.S) :
    TFull :=
  { model := ⟨(checks p gen cs isafe).model a b,p.S,ok⟩, state := p.init.owner.text,
    invNames := (gen.map fun _ => typesName).toList ++ names (items p.invariants),
    constraintNames := names (items p.constraints), inductiveInv := some gen.toList,
    stabs := [], props := [], propErrs := [], ignored := [], leads := [],
    stepConstraintNames := [], stepPropNames := [], terminalName := none, rankings := .ok [] }

def Retains (p : Input) (t : TFull) : Prop :=
  ∃ gen cs isafe a b ok, LayoutResult p gen ∧ First p a ∧ Later p b ∧
    Aligned p.st p.S (items p.constraints) cs ∧ Aligned p.st p.S (items p.invariants) isafe ∧
    t = result p gen cs isafe a b ok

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

private theorem build (p : Input) {gen cs isafe}
    (layout : LayoutResult p gen)
    (allow : ((items p.constraints).map expr).mapM (statePred p.st p.S) = .ok cs)
    (safe : ((items p.invariants).map expr).mapM (statePred p.st p.S) = .ok isafe) :
    Built p.st (settingIn p.entries) p.unit p.init.unit (.def_ p.id) (checks p gen cs isafe) := by
  obtain ⟨_,_,hc,hi,hd⟩ := settings p
  constructor
  case typeOk => exact layout.2
  case invs => rw [hi]; exact safe
  case constraints => rw [hc]; exact allow
  case deadlock => exact hd
  all_goals
    simp only [refs,absent p "assumptions" (by decide),absent p "fairness" (by decide),
      absent p "step_constraints" (by decide),absent p "step_properties" (by decide),
      absent p "terminal" (by decide)] <;> rfl

private theorem full (v : Valid frame g m p)
    (read : Readings p.st (settingIn p.entries) p.unit)
    (ignored : ignoredOf p.st true [] = [])
    {gen cs isafe a b} (layout : LayoutResult p gen) (first : First p a) (later : Later p b)
    (built : Built p.st (settingIn p.entries) p.unit p.init.unit (.def_ p.id) (checks p gen cs isafe))
    (allow : ((items p.constraints).map expr).mapM (refName p.st) = .ok (names (items p.constraints)))
    (safe : ((items p.invariants).map expr).mapM (refName p.st) = .ok (names (items p.invariants))) :
    ∃ ok, trFull p.st = .ok (result p gen cs isafe a b ok) := by
  obtain ⟨es,ex,keys⟩ := read.expanded
  obtain ⟨i,n,hc,hi,_⟩ := settings p
  have active := read.active (by rw [i]; simp)
  have init : Points p.st (settingIn p.entries) p.unit "init" p.init.resolved :=
    ⟨p.init.path,p.init.valueSpan,i,v.init.site,v.init.table⟩
  have next : Points p.st (settingIn p.entries) p.unit "next" p.next.resolved :=
    ⟨p.next.path,p.next.valueSpan,n,v.next.site,v.next.table⟩
  obtain ⟨⟨model,s,ok⟩,tr,ty,target⟩ :=
    assemble read v.plain.effects init next layout.1 built first later
  change s = p.S at ty
  change model = _ at target
  subst s model
  have behavior : behaviorOf p.st = .ok ⟨p.unit,p.init.owner.text,p.init.resolved,p.next.resolved⟩ := by
    simp only [behaviorOf,ex,keys,Bind.bind,Except.bind,i,n,expr,refPath,pure,Except.pure,Ref.path,
      v.init.site,v.init.table,v.next.site,v.next.table,v.plain.effects]
    rfl
  unfold refs at hc hi
  refine ⟨ok,?_⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,behavior,
    layout.1,show p.init.resolved.2.1 = p.init.unit from rfl,layout.2,propsOf,trRankings,
    read.setting,absent p "step_constraints" (by decide),absent p "step_properties" (by decide),
    absent p "terminal" (by decide),absent p "fairness" (by decide),
    absent p "properties" (by decide),absent p "inductive" (by decide),
    absent p "rankings" (by decide),hc,hi,allow,safe]
  erw [ignored]
  simp only [Bool.not_false,↓reduceIte,ite_self]
  cases gen <;> rfl

/-- Shared assembly after proving that the expanded entries have exactly the
requested settings. A frame may retain other checked declarations. -/
theorem completeOfReadings {grammar : Grammar} (rules : Sound grammar)
    (v : Valid frame g m p) (h : Covered grammar p)
    (read : Readings p.st (settingIn p.entries) p.unit)
    (ignored : ignoredOf p.st true [] = []) :
    ∃ t, Front.run g m = .ok p.st ∧ trFull p.st = .ok t ∧ accept g m = .ok t ∧
      t.model.S = p.S ∧ t.model.M.Typed t.model.S ∧ Retains p t := by
  obtain ⟨gen,layout⟩ := rules.layout h.layout
  obtain ⟨a,first⟩ := rules.initial h.initial
  obtain ⟨b,later⟩ := rules.next h.next
  obtain ⟨cs,ac,hc,nc⟩ := aligned (rs := items p.constraints) (S := p.S)
    (fun r hr => v.installed r (List.mem_append_left _ hr))
    (fun r hr => rules.test (h.tests r (List.mem_append_left _ hr)))
  obtain ⟨isafe,ai,hi,ni⟩ := aligned (rs := items p.invariants) (S := p.S)
    (fun r hr => v.installed r (List.mem_append_right _ hr))
    (fun r hr => rules.test (h.tests r (List.mem_append_right _ hr)))
  obtain ⟨ok,hit⟩ := full v read ignored layout first later (build p layout hc hi) nc ni
  obtain ⟨file,head⟩ := v.entry
  have front : Front.run g m = .ok p.st := by rw [Front.run,v.checked]; rfl
  have accepted := accept_iff.mpr ⟨file,p.st,head,front,hit,by
    simp only [disciplineOf,boundOf,v.plain.effects]; rfl⟩
  exact ⟨_,front,hit,accepted,rfl,ok,gen,cs,isafe,a,b,ok,layout,first,later,ac,ai,rfl⟩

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
