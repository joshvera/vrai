import Pipeline.Surface.Tr.Handshake.Calls
import Pipeline.Surface.Tr.Handshake.Invariant

/-! Exact typed translation of two_phase_handshake.mc. There is one
requested state invariant. No inductive proof or refinement is requested. -/

namespace Pipeline.Surface.Tr.Handshake
open _root_.Surface TypedTLA
open RangeState (ident)
open Fragment.Preservation.Extension

def checks : Checks S :=
  { assumes := [], typeOk := none, invs := [invT], fair := [],
    constraints := [], stepConstraints := [], stepProps := [], terminal := none, deadlock := true }

def target : Pipeline.Model :=
  { init := initT.a, next := nextT.a, invs := [invT.e], cfg := elabCfg, deadlock := true }

def result (ok : target.Typed S) : TFull :=
  { model := ⟨target,S,ok⟩, assumptionsOnly := false, state := "State", invNames := ["inv"],
    stabs := [], props := [], propErrs := [], ignored := [], leads := [], constraintNames := [],
    stepConstraintNames := [], stepPropNames := [], terminalName := none,
    inductiveInv := some [], rankings := .ok [] }

def Retained (t : TFull) : Prop := ∃ ok, t = result ok

variable {st : Check.St}

theorem Reads.expanded (h : Reads st) : entriesIn st = .ok (entries,0) := by
  rw [entriesIn,h.settings]; rfl

theorem Reads.readings (h : Reads st) : Readings st (settingIn entries) 0 := by
  refine ⟨⟨_,h.expanded,fun _ => rfl⟩,fun _ => ?_⟩
  rw [stateless,h.settings]; rfl

theorem Reads.built (h : Reads st) : Built st (settingIn entries) 0 0 (.def_ 0) checks := by
  constructor
  case typeOk => exact h.toLayout.noCheck
  case invs =>
    change [invRef].mapM (statePred st S) = .ok [invT]
    simp only [List.mapM_cons,List.mapM_nil,invariant h]; rfl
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
  · have body : initFn.body = .mk [] initBody ⟨579,621⟩ := rfl
    rw [startBlock body]
    apply initBlock
    · exact h
    · rfl
  · have recv : Cx.checkedState
        { st, unit := 0, key := "State::next", fn := nextFn.name.text,
          stack := [nextFn.name.text] } nextFn = .ok (nextCx st) := by
      simp only [Cx.checkedState,h.effects]; rfl
    have body : nextFn.body = .mk [] nextBody ⟨910,976⟩ := rfl
    rw [Fragment.Preservation.ChoiceBridge.stepActOf_receiver_block S Env recv body]
    exact nextBlock h

theorem Reads.model (h : Reads st) : ∃ ok, trModel st = .ok ⟨target,S,ok⟩ := by
  have a : Points st (settingIn entries) 0 "init" (initFn,0,"State::init") :=
    ⟨⟨[ident "State" ⟨1081,1086⟩,ident "init" ⟨1088,1092⟩],⟨1081,1092⟩⟩,⟨1081,1092⟩,rfl,h.start,h.init⟩
  have b : Points st (settingIn entries) 0 "next" (nextFn,0,"State::next") :=
    ⟨⟨[ident "State" ⟨1105,1110⟩,ident "next" ⟨1112,1116⟩],⟨1105,1116⟩⟩,⟨1105,1116⟩,rfl,h.move,h.next⟩
  obtain ⟨⟨m,s,ok⟩,tr,ty,eq⟩ := assemble h.readings h.effects a b h.toLayout.stateOf h.built
    (actionPair h).1 (actionPair h).2
  change m = target at eq
  change s = S at ty
  subst s m
  exact ⟨ok,tr⟩

theorem Reads.behavior (h : Reads st) :
    behaviorOf st = .ok ⟨0,"State",(initFn,0,"State::init"),(nextFn,0,"State::next")⟩ := by
  have start : settingIn entries "init" = some initRef := rfl
  have later : settingIn entries "next" = some nextRef := rfl
  simp only [behaviorOf,h.expanded,Bind.bind,Except.bind,start,later,initRef,nextRef,ref,refPath,
    pure,Except.pure,h.start,h.init,h.move,h.next,h.effects]
  rfl

theorem Reads.full (h : Reads st) : ∃ ok, trFull st = .ok (result ok) := by
  obtain ⟨ok,tr⟩ := h.model
  have active : stateless st = false := by rw [stateless,h.settings]; rfl
  have absent : ∀ k : String, k ∉ ["init","next","invariants"] → setting st k = none := by
    intro k hk
    simp at hk
    rw [h.readings.setting]
    simp [entries,ident,settingIn,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2]
  have invs : setting st "invariants" = some requests := by rw [h.readings.setting]; rfl
  have name : refName st invRef = .ok "inv" := by rw [refName,invLookup h]; rfl
  have ignored : ignoredOf st true [] = [] := by rw [ignoredOf,entriesOf,h.expanded]; rfl
  refine ⟨ok,?_⟩
  simp only [trFull,tr,Bind.bind,Except.bind,active,Bool.false_eq_true,↓reduceIte,
    h.behavior,h.toLayout.stateOf,h.toLayout.noCheck,absent "constraints" (by decide),
    absent "step_properties" (by decide),absent "step_constraints" (by decide),
    absent "terminal" (by decide),absent "fairness" (by decide),propsOf,trRankings,
    absent "properties" (by decide),absent "inductive" (by decide),absent "rankings" (by decide),
    invs,Option.map_some,Option.getD_some,requests,listOf,List.mapM_cons,List.mapM_nil,name]
  erw [ignored]
  rfl

/-- The hypotheses refer only to the input graph and the recording checker. -/
theorem admitHandshake {lowered}
    (run : Check.checkModel (source lowered) "mc" true = .ok st) (h : Reads st) :
    ∃ t, Front.run (source lowered) "mc" = .ok st ∧ trFull st = .ok t ∧
      accept (source lowered) "mc" = .ok t ∧ t.model.M.Typed t.model.S ∧ Retained t := by
  obtain ⟨ok,full⟩ := h.full
  have front : Front.run (source lowered) "mc" = .ok st := by rw [Front.run,run]; rfl
  have accepted := accept_iff.mpr ⟨_,st,rfl,front,full,by
    simp only [disciplineOf,boundOf,h.effects]; rfl⟩
  exact ⟨_,front,full,accepted,accept_typed accepted,ok,rfl⟩

theorem rejectChangedStep {t : TFull} (changed : t.model.M.next ≠ nextT.a) : ¬ Retained t := by
  rintro ⟨_,rfl⟩
  exact changed rfl

theorem rejectChangedInvariant {t : TFull}
    (changed : t.invNames ≠ ["inv"] ∨ t.model.M.invs ≠ [invT.e]) : ¬ Retained t := by
  rintro ⟨_,rfl⟩
  exact changed.elim (· rfl) (· rfl)

end Pipeline.Surface.Tr.Handshake
