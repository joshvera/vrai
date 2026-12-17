import Pipeline.Surface.Tr.SumsEven.Call
import Pipeline.Surface.Tr.Whole2.Batch
import Pipeline.Surface.Tr.Preservation.ModelAssembly

/-! Stateless counterpart of ModelAssembly. Retain the entire typed result,
including the order of the effective assumptions and empty behavior. -/

namespace Pipeline.Surface.Tr.SumsEven
open _root_.Surface TypedTLA
open Fragment.Preservation.Extension Fragment.Whole2

abbrev Tests := List (RangeState.T RangeState.Closed .bool)

def target (xs : Tests) : Pipeline.Model :=
  { assumes := xs.map (·.e), init := .any [], next := .any [], invs := [],
    cfg := elabCfg, deadlock := true }

def result (xs : Tests) (ok : (target xs).Typed .bool) : TFull :=
  { model := ⟨target xs,.bool,ok⟩, assumptionsOnly := true, state := "", invNames := [],
    stabs := [], props := [], propErrs := [], ignored := [], leads := [], constraintNames := [],
    stepConstraintNames := [], stepPropNames := [], terminalName := none }

variable {st : Check.St} {p : Inputs}

/-- For the stateless branch with default deadlock and no expectation.
Read the winning setting from the checked state, in order. -/
theorem assembleStateless {xs : Tests} (mode : stateless st = true)
    (deadlock : setting st "deadlock" = none) (expect : setting st "expect" = none)
    (built : (refs (setting st) "assumptions").mapM (assumption st) = .ok xs) :
    ∃ ok, trFull st = .ok (result xs ok) := by
  have model : ∃ ok, trModel st = .ok ⟨target xs,.bool,ok⟩ := by
    unfold refs at built
    simp only [trModel,trModelWith,mode,↓reduceIte,built,deadlockOf,deadlock,bindOk,pure,Except.pure]
    refine ⟨{ init := (Ta.any (Φ := .empty) (Γ := RangeState.Closed) (τ := .bool) []).ok
              next := (Ta.any (Φ := .empty) (Γ := Pipeline.Model.selfTy .bool) (τ := .bool) []).ok
              assumes := mem_map_e xs
              invs := ?_, fairness := ?_, constraints := ?_, stepConstraints := ?_
              stepProps := ?_, terminal := ?_ },rfl⟩ <;> intro _ h <;> cases h
  obtain ⟨ok,hit⟩ := model
  refine ⟨ok,?_⟩
  simp only [trFull,trFullFrom,hit,bindOk,mode,↓reduceIte,expect]
  rfl

def Inputs.tests (p : Inputs) : Tests := [p.lower,p.universal]

theorem closedAssumption {f : SFn} {e r : SExpr} {name : String} {sp : Span}
    {t : RangeState.T RangeState.Closed .bool}
    (found : refFn st r = .ok (f,0,name)) (free : f.selfParam = none)
    (params : f.params = []) (id : f.name.text = name) (body : f.body = .mk [] e sp)
    (term : tr 998 .empty RangeState.Closed (root st name) e = .ok ⟨.bool,t⟩) :
    assumption st r = .ok t := by
  simp only [assumption,found,bindOk,free,params,id,body]
  exact RangeState.block term

theorem Tables.firstHit (h : Tables p st) : assumption st firstRef = .ok p.lower := by
  refine closedAssumption (f := natural) (sp := ⟨442,462⟩) ?_ rfl rfl rfl rfl h.nonnegative
  simp only [refFn,firstRef,ref,RangeState.path,refPath,pathKey,pure,Except.pure,bindOk,
    h.first,h.naturalDef]
  rfl

theorem Tables.secondHit (h : Tables p st) : assumption st secondRef = .ok p.universal := by
  refine closedAssumption (f := t1) (sp := ⟨561,605⟩) ?_ rfl rfl rfl rfl h.quantified
  simp only [refFn,secondRef,ref,RangeState.path,refPath,pathKey,pure,Except.pure,bindOk,
    h.second,h.t1Def]
  rfl

theorem Tables.full (h : Tables p st) :
    ∃ ok, trFull st = .ok (result p.tests ok) := by
  have effective : setting st = settingIn p.entries := by
    have expanded : entriesIn st = .ok (p.entries,0) := by rw [entriesIn,h.entries]; rfl
    funext k
    rw [setting,entriesOf,expanded]; rfl
  apply assembleStateless
  · rw [stateless,h.entries]; rfl
  · rw [effective]; rfl
  · rw [effective]; rfl
  rw [effective]
  change [firstRef,secondRef].mapM (assumption st) = .ok [p.lower,p.universal]
  simp only [List.mapM_cons,h.firstHit,h.secondHit]
  rfl

def Inputs.job (p : Inputs) : Fragment.Whole2.Job Inputs :=
  ⟨⟨p.file.path,"specs",["mc"],[("mc",none)],[p.file]⟩,"mc",p⟩

def Kept (p : Inputs) (_ : Check.St) (t : TFull) : Prop :=
  ∃ ok, t = result p.tests ok

/-- The only premises are a recording check and source-table facts.
The real 1000-fuel entry point, typing and exact retention are conclusions. -/
theorem complete (run : Check.checkModel p.job.graph "mc" true = .ok st) (h : Tables p st) :
    ∃ t, Job.Exact Kept p.job t := by
  have front : Front.run p.job.graph "mc" = .ok st := by rw [Front.run,run]; rfl
  obtain ⟨ok,full⟩ := h.full
  have accepted := accept_iff.mpr ⟨p.file,st,rfl,front,full,by
    simp only [disciplineOf,boundOf,h.effects]; rfl⟩
  exact ⟨_,st,front,full,accepted,accept_typed accepted,ok,rfl⟩

theorem sumsEven (run : Check.checkModel mc.job.graph "mc" true = .ok st)
    (h : Tables mc st) : ∃ t, Job.Exact Kept mc.job t := complete run h

theorem rejectChanged {t : TFull} (changed : t.model.M ≠ target p.tests) : ¬Kept p st t := by
  rintro ⟨_,rfl⟩
  exact changed rfl

end Pipeline.Surface.Tr.SumsEven
