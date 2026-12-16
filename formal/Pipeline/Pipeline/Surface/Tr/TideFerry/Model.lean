import Pipeline.Surface.Tr.TideFerry.Calls
import Pipeline.Surface.Tr.TideFerry.Requests

/-! Exact typed translation of recurring_windows. The property is
retained as a request. There is no claim here that it holds. -/

namespace Pipeline.Surface.Tr.TideFerry
open _root_.Surface TypedTLA
open RangeState (ident)
open Fragment.Preservation.Extension

def checks : Checks S :=
  { assumes := [], typeOk := none, invs := [], fair := [weak,strong],
    constraints := [], stepConstraints := [], stepProps := [],
    terminal := some doneT, deadlock := true }

def target : Pipeline.Model :=
  { init := initT.a, next := nextT.a, invs := [], cfg := elabCfg, deadlock := true,
    fairness := [⟨false,turnT.a⟩,⟨true,sailT.a⟩], terminal := some doneT.e }

def result (ok : target.Typed S) : TFull :=
  { model := ⟨target,S,ok⟩, assumptionsOnly := false, state := "State", invNames := [],
    stabs := [], props := [("eventually_across",eventual)], propErrs := [], ignored := [],
    leads := [], constraintNames := [], stepConstraintNames := [], stepPropNames := [],
    terminalName := some "across", inductiveInv := some [], rankings := .ok [] }

def Retained (t : TFull) : Prop := ∃ ok, t = result ok

variable {st : Check.St}

theorem Reads.expanded (h : Reads st) : entriesIn st = .ok (entries "strongly_fair",0) := by
  rw [entriesIn,h.settings]; rfl

theorem Reads.readings (h : Reads st) :
    Readings st (settingIn (entries "strongly_fair")) 0 := by
  refine ⟨⟨_,h.expanded,fun _ => rfl⟩,fun _ => ?_⟩
  rw [stateless,h.settings]; rfl

theorem Reads.built (h : Reads st) :
    Built st (settingIn (entries "strongly_fair")) 0 0 (.def_ 1) checks := by
  constructor
  case typeOk => exact h.toLayout.noCheck
  case fair => exact fairness h
  case terminal =>
    change (some stopRef).mapM (statePred st S) = .ok (some doneT)
    have hit : statePred st S stopRef = .ok doneT := predicate h (terminalLookup h)
    simp only [Option.mapM,hit]; rfl
  all_goals rfl

private theorem startBlock {f : SFn} {key : String} {body : SExpr} {sp : Span}
    (shape : f.body = .mk [] body sp) :
    stepActOf st S (f,0,key) EmptyEnv false =
      trBlockA 1000 .empty EmptyEnv { st, unit := 0, key, fn := f.name.text, stack := [f.name.text] }
        _ (Alg.act .empty S) (Out.top S) [] body := by
  unfold stepActOf stepIn
  generalize (1000 : Nat) = fuel
  simp only [shape,Steps.act,Bool.false_eq_true,↓reduceIte,pure,Except.pure,Bind.bind,Except.bind]

private theorem actionPair (h : Reads st) :
    stepActOf st S (initFn,0,"State::init") EmptyEnv false = .ok initT ∧
    stepActOf st S (nextFn,0,"State::next") Env true = .ok nextT := by
  constructor
  · have body : initFn.body = .mk [] initBody ⟨322,349⟩ := rfl
    rw [startBlock body]
    apply initBlock
    · exact h
    · rfl
  · have recv : Cx.checkedState
        { st, unit := 0, key := "State::next", fn := nextFn.name.text, stack := [nextFn.name.text] } nextFn = .ok (nextCx st) := by
      simp only [Cx.checkedState,h.effects]; rfl
    have body : nextFn.body = .mk [] nextBody ⟨642,678⟩ := rfl
    rw [Fragment.Preservation.ChoiceBridge.stepActOf_receiver_block S Env recv body]
    exact nextBlock h

theorem Reads.model (h : Reads st) : ∃ ok, trModel st = .ok ⟨target,S,ok⟩ := by
  have a : Points st (settingIn (entries "strongly_fair")) 0 "init" (initFn,0,"State::init") :=
    ⟨⟨[ident "State" ⟨842,847⟩,ident "init" ⟨849,853⟩],⟨842,853⟩⟩,⟨842,853⟩,rfl,h.start,h.init⟩
  have b : Points st (settingIn (entries "strongly_fair")) 0 "next" (nextFn,0,"State::next") :=
    ⟨⟨[ident "State" ⟨866,871⟩,ident "next" ⟨873,877⟩],⟨866,877⟩⟩,⟨866,877⟩,rfl,h.move,h.next⟩
  obtain ⟨⟨m,s,ok⟩,tr,ty,eq⟩ := assemble h.readings h.effects a b h.toLayout.stateOf h.built
    (actionPair h).1 (actionPair h).2
  change m = target at eq
  change s = S at ty
  subst s m
  exact ⟨ok,tr⟩

theorem Reads.behavior (h : Reads st) :
    behaviorOf st = .ok ⟨0,"State",(initFn,0,"State::init"),(nextFn,0,"State::next")⟩ := by
  have start : settingIn (entries "strongly_fair") "init" = some initRef := rfl
  have later : settingIn (entries "strongly_fair") "next" = some nextRef := rfl
  simp only [behaviorOf,h.expanded,Bind.bind,Except.bind,start,later,initRef,nextRef,ref,refPath,
    pure,Except.pure,h.start,h.init,h.move,h.next,h.effects]
  rfl

theorem Reads.requestList (h : Reads st) :
    propsOf st S = ([("eventually_across",eventual)],[]) := by
  have read : setting st "properties" = some requests := by rw [h.readings.setting]; rfl
  simp only [propsOf,read,Option.map_some,Option.getD_some,requests,listOf,
    List.foldl_cons,List.foldl_nil,request h]
  rfl

theorem Reads.full (h : Reads st) : ∃ ok, trFull st = .ok (result ok) := by
  obtain ⟨ok,tr⟩ := h.model
  have active : stateless st = false := by rw [stateless,h.settings]; rfl
  have absent : ∀ k : String, k ∉ ["init","next","fairness","properties","terminal"] →
      setting st k = none := by
    intro k hk
    simp at hk
    rw [h.readings.setting]
    simp [entries,ident,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2.1,
      Ne.symm hk.2.2.2.1,Ne.symm hk.2.2.2.2]
  have read : setting st "properties" = some requests := by rw [h.readings.setting]; rfl
  have fair : setting st "fairness" = some (fairList "strongly_fair") := by
    rw [h.readings.setting]; rfl
  have stop : setting st "terminal" = some stopRef := by rw [h.readings.setting]; rfl
  have name : refName st stopRef = .ok "across" := by rw [refName,terminalLookup h]; rfl
  have ignored : ignoredOf st true [] = [] := by rw [ignoredOf,entriesOf,h.expanded]; rfl
  refine ⟨ok,?_⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,
    h.behavior,h.toLayout.stateOf,h.toLayout.noCheck,absent "constraints" (by decide),
    absent "invariants" (by decide),absent "step_constraints" (by decide),
    absent "step_properties" (by decide),stop,fair,h.requestList,trRankings,read,
    absent "inductive" (by decide),absent "rankings" (by decide)]
  erw [fairness h]
  simp only [Except.toOption,Option.isSome_some,ignored,requests,listOf,Option.map_some,
    Option.getD_some,List.filterMap_cons,List.filterMap_nil,propBody,propertyLookup h,
    Option.mapM,name]
  rfl

theorem admitRecurring {other lowered}
    (run : Check.checkModel (source other lowered) "recurring_windows" true = .ok st)
    (h : Reads st) :
    ∃ t, Front.run (source other lowered) "recurring_windows" = .ok st ∧ trFull st = .ok t ∧
      accept (source other lowered) "recurring_windows" = .ok t ∧
      t.model.M.Typed t.model.S ∧ Retained t := by
  obtain ⟨ok,full⟩ := h.full
  have front : Front.run (source other lowered) "recurring_windows" = .ok st := by
    rw [Front.run,run]; rfl
  have accepted := accept_iff.mpr ⟨_,st,rfl,front,full,by
    simp only [disciplineOf,boundOf,h.effects]; rfl⟩
  exact ⟨_,front,full,accepted,accept_typed accepted,ok,rfl⟩

theorem rejectChangedAction {t : TFull}
    (changed : t.model.M.next ≠ nextT.a ∨ t.model.M.fairness ≠ target.fairness) :
    ¬ Retained t := by
  rintro ⟨_,rfl⟩
  exact changed.elim (· rfl) (· rfl)

theorem rejectWeakSail {t : TFull}
    (both : t.model.M.fairness = [⟨false,turnT.a⟩,⟨false,sailT.a⟩]) : ¬ Retained t := by
  rintro ⟨_,rfl⟩
  change [Pipeline.Fair.mk false turnT.a,⟨true,sailT.a⟩] = [⟨false,turnT.a⟩,⟨false,sailT.a⟩] at both
  cases both

theorem rejectMissingTerminal {t : TFull} (missing : t.model.M.terminal = none) : ¬ Retained t := by
  rintro ⟨_,rfl⟩
  cases missing

theorem rejectChangedProperty {t : TFull}
    (diff : t.props.map (fun p => (p.1,p.2.φ)) ≠ [("eventually_across",eventual.φ)]) :
    ¬ Retained t := by
  rintro ⟨_,rfl⟩
  exact diff rfl

end Pipeline.Surface.Tr.TideFerry
