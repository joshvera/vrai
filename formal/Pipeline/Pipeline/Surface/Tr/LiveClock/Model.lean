import Pipeline.Surface.Tr.LiveClock.Fairness
import Pipeline.Surface.Tr.LiveClock.Properties

/-! Exact translation of the effective model, including generated checks,
weak fairness and both typed temporal properties. No liveness discharge. -/

namespace Pipeline.Surface.Tr.LiveClock
open _root_.Surface TypedTLA RangeState RangeState.Clock
open Fragment.Preservation.Extension

def checks : Checks .int := { plan.checks with fair := [weak] }
def target : Pipeline.Model := { plan.target with fairness := [⟨false,plan.successor.a⟩] }

def result (ok : target.Typed .int) : TFull :=
  { model := ⟨target,.int,ok⟩, assumptionsOnly := false, state := "State",
    invNames := [typesName], stabs := [], props := [("always_tick",infinitelyOften),
      ("all_times",everyHour)], propErrs := [], ignored := [], leads := [],
    constraintNames := [], stepConstraintNames := [], stepPropNames := [], terminalName := none,
    inductiveInv := some [bounds.invariant], rankings := .ok [] }

def Retained (t : TFull) : Prop := ∃ ok, t = result ok

variable {st : Check.St}

theorem Reads.expanded (h : Reads st) : entriesIn st = .ok (entries "weakly_fair",0) := by
  rw [entriesIn,h.settings]; rfl

theorem Reads.readings (h : Reads st) :
    Readings st (settingIn (entries "weakly_fair")) 0 := by
  refine ⟨⟨_,h.expanded,fun _ => rfl⟩,fun _ => ?_⟩
  rw [stateless,h.settings]; rfl

theorem Reads.built (h : Reads st) :
    Built st (settingIn (entries "weakly_fair")) 0 0 (.def_ 0) checks := by
  constructor
  case typeOk => exact h.layout.generated
  case fair => exact fairness h
  all_goals rfl

private theorem startBlock {b : Bounds} {f : SFn} {body : SExpr} {sp : Span}
    (shape : f.body = .mk [] body sp) :
    stepActOf st .int (resolved b f) RangeState.Closed false =
      trBlockA 1000 .empty RangeState.Closed (context st b f) _ (Alg.act .empty .int)
        (Out.top .int) [] body := by
  unfold stepActOf stepIn
  generalize (1000 : Nat) = fuel
  simp only [resolved,shape,Steps.act,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
    Bind.bind,Except.bind,context]

private theorem actionPair {p : Plan}
    (h : Layout st p.bounds 0) (effects : st.effects = [])
    (first : InitReads (context st p.bounds p.initFn) 0 p.init)
    (move : TickReads st p.bounds 0 p.next) :
    stepActOf st .int (resolved p.bounds p.initFn) RangeState.Closed false = .ok p.initializer ∧
    stepActOf st .int (resolved p.bounds p.nextFn) Γ true = .ok p.successor := by
  constructor
  · have body : p.initFn.body = .mk [] (p.init.expr p.bounds) p.start.body := rfl
    rw [startBlock body]
    exact initial (cx := context st p.bounds p.initFn) h rfl first
  · let cx : Cx := { context st p.bounds p.nextFn with self := some "self" }
    have recv : (context st p.bounds p.nextFn).checkedState p.nextFn = .ok cx := by
      simp only [Cx.checkedState,context,effects]; rfl
    have body : p.nextFn.body = .mk [] (p.next.expr p.bounds) p.move.body := rfl
    rw [resolved,Fragment.Preservation.ChoiceBridge.stepActOf_receiver_block .int Γ recv body]
    exact successor (cx := cx) h rfl rfl move

theorem Reads.model (h : Reads st) : ∃ ok, trModel st = .ok ⟨target,.int,ok⟩ := by
  have a : Points st (settingIn (entries "weakly_fair")) 0 "init" (resolved bounds plan.initFn) :=
    ⟨⟨[ident "State" ⟨1680,1685⟩,ident "init" ⟨1687,1691⟩],plan.firstRef.ref⟩,
      plan.firstRef.ref,rfl,h.start.lookup,h.start.decl⟩
  have b : Points st (settingIn (entries "weakly_fair")) 0 "next" (resolved bounds plan.nextFn) :=
    ⟨⟨[ident "State" ⟨1704,1709⟩,ident "next" ⟨1711,1715⟩],plan.nextRef.ref⟩,
      plan.nextRef.ref,rfl,h.move.lookup,h.move.decl⟩
  have actions := actionPair (p := plan) h.layout h.effects h.initBody h.nextBody
  obtain ⟨⟨m,s,ok⟩,tr,ty,eq⟩ := assemble h.readings h.effects a b h.layout.stateOf h.built
    actions.1 actions.2
  change m = target at eq
  change s = .int at ty
  subst s m
  exact ⟨ok,tr⟩

theorem Reads.behavior (h : Reads st) :
    behaviorOf st = .ok ⟨0,"State",resolved bounds plan.initFn,resolved bounds plan.nextFn⟩ := by
  have start : settingIn (entries "weakly_fair") "init" =
      some (plan.firstRef.expr bounds plan.initFn) := rfl
  have later : settingIn (entries "weakly_fair") "next" =
      some (plan.nextRef.expr bounds plan.nextFn) := rfl
  simp only [behaviorOf,h.expanded,Bind.bind,Except.bind,start,later,Ref.expr,refPath,
    pure,Except.pure,h.start.lookup,h.start.decl,h.move.lookup,h.move.decl,h.effects]
  rfl

theorem Reads.requestList (h : Reads st) :
    propsOf st .int = ([("always_tick",infinitelyOften),("all_times",everyHour)],[]) := by
  have read : setting st "properties" = some requests := by rw [h.readings.setting]; rfl
  simp only [propsOf,read,Option.map_some,Option.getD_some,requests,listOf,
    List.foldl_cons,List.foldl_nil,tickProperty h,timesProperty h]
  rfl

theorem Reads.full (h : Reads st) : ∃ ok, trFull st = .ok (result ok) := by
  obtain ⟨ok,tr⟩ := h.model
  have active : stateless st = false := by rw [stateless,h.settings]; rfl
  have absent : ∀ k : String, k ∉ ["init","next","fairness","properties"] → setting st k = none := by
    intro k hk
    simp at hk
    rw [h.readings.setting]
    simp [entries,plan,hc,Plan.entries,Ref.action,ident,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,
      Ne.symm hk.2.2.1,Ne.symm hk.2.2.2]
  have read : setting st "properties" = some requests := by rw [h.readings.setting]; rfl
  have fair : setting st "fairness" = some (fairList "weakly_fair") := by
    rw [h.readings.setting]; rfl
  have ignored : ignoredOf st true [] = [] := by rw [ignoredOf,entriesOf,h.expanded]; rfl
  refine ⟨ok,?_⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,
    h.behavior,h.layout.stateOf,resolved,h.layout.generated,absent "constraints" (by decide),
    absent "invariants" (by decide),absent "step_constraints" (by decide),
    absent "step_properties" (by decide),absent "terminal" (by decide),fair,h.requestList,
    trRankings,read,absent "inductive" (by decide),absent "rankings" (by decide)]
  erw [fairness h]
  simp only [Except.toOption,Option.isSome_some,ignored,requests,listOf,Option.map_some,
    Option.getD_some,List.filterMap_cons,List.filterMap_nil,propBody,tickLookup h,timesLookup h]
  have args : callArgs "weakly_fair" (unaryCall "weakly_fair" ⟨1733,1744⟩ ⟨1733,1757⟩
      (fairRef.expr bounds plan.nextFn)) = some [fairRef.expr bounds plan.nextFn] := rfl
  simp only [fairList,args]
  simp only [Ref.expr,fairRef,h.fair]
  rfl

theorem admitLive {lowered} (run : Check.checkModel (source lowered) "live" true = .ok st)
    (h : Reads st) :
    ∃ t, Front.run (source lowered) "live" = .ok st ∧ trFull st = .ok t ∧
      accept (source lowered) "live" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retained t := by
  obtain ⟨ok,full⟩ := h.full
  have front : Front.run (source lowered) "live" = .ok st := by rw [Front.run,run]; rfl
  have accepted := accept_iff.mpr ⟨_,st,rfl,front,full,by
    simp only [disciplineOf,boundOf,h.effects]; rfl⟩
  exact ⟨_,front,full,accepted,accept_typed accepted,ok,rfl⟩

theorem rejectStrong {t : TFull} (strong : t.model.M.fairness = [⟨true,plan.successor.a⟩]) :
    ¬ Retained t := by
  rintro ⟨_,rfl⟩
  change [Pipeline.Fair.mk false plan.successor.a] = [⟨true,plan.successor.a⟩] at strong
  cases strong

theorem rejectChangedProperties {t : TFull} (diff : t.props.map (fun p => (p.1,p.2.φ)) ≠
    [("always_tick",infinitelyOften.φ),("all_times",everyHour.φ)]) : ¬ Retained t := by
  rintro ⟨_,rfl⟩
  exact diff rfl

end Pipeline.Surface.Tr.LiveClock
