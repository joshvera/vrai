import Pipeline.Surface.Tr.FragmentReorderedBodies

/-! # Experimental F0019 / #248, the model selected by the reordered requests -/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check TypedTLA
open Capture (requested refsFor)
open Witness (InitTerm StepTerm PredTerm PredicateResult selectedModel)

variable {g : Graph} {f : SourceFile} {src : Source} {p : Positions} {id : Nat}
  {st checked last : St}

/-- The recorded unit and the complete field list determine whether
the translator adds a type invariant, independently of the field name. -/
theorem Result.state_layout (r : p.Result g f src id st checked last)
    (plain : NamedLt.Plain last) (unit : last.typeUnits[id]? = some 0) :
    stateless last = false ∧ stateOf last = .ok (.def_ id, .int) ∧
    typeOkOf last (.def_ id) .int 0 = .ok none := by
  obtain ⟨key, _, slot⟩ := r.layout.layout
  refine ⟨?_, ?_, ?_⟩
  · rw [stateless, r.ready.entries]; rfl
  · have lay : Front.lay last Front.layDepth (.def_ id) = some .int :=
      Witness.Action.lay_field plain.clear slot (Front.layDepth - 3)
    rw [stateOf, r.state]
    simp only [lay]
    rfl
  · let cx : Cx := { st := last, unit := 0, fn := "type_ok" }
    have term : tyOk (Φ := .empty) cx 0 400 (.def_ id) (fun _ => Tm.var "self") = .ok none := by
      rw [tyOk]
      simp only [cx, plain.clear, slot, unit]
      rfl
    dsimp only [typeOkOf]
    rw [term]
    rfl

/-- The input settings consumed by trModel and trFull. In particular,
absence of fairness is established before fairOf can default to []. -/
structure Settings (p : Positions) (last : St) : Prop where
  assumptions : setting last "assumptions" = none
  fair : setting last "fairness" = none
  props : setting last "properties" = none
  rankings : setting last "rankings" = none
  inductiveInv : setting last "inductive" = none
  stepConstraints : setting last "step_constraints" = none
  stepProps : setting last "step_properties" = none
  terminal : setting last "terminal" = none
  deadlock : setting last "deadlock" = some (.mk (.bool true) p.deadlock)

theorem Result.settings (r : p.Result g f src id st checked last) : Settings p last := by
  constructor <;> rw [setting, entriesOf, r.entries] <;> rfl

theorem Settings.run (h : Settings p last) :
    fairOf last .int 0 = [] ∧ deadlockOf last = .ok true ∧
    (refsFor last "assumptions").mapM (assumption last) = .ok [] ∧
    (refsFor last "step_constraints").mapM (stepPred last .int) = .ok [] ∧
    (refsFor last "step_properties").mapM (stepPred last .int) = .ok [] ∧
    (setting last "terminal").mapM (statePred last .int) = .ok none := by
  simp only [fairOf, deadlockOf, refsFor, h.fair, h.deadlock, h.assumptions, h.stepConstraints,
    h.stepProps, h.terminal]
  repeat constructor

theorem Result.model (r : p.Result g f src id st checked last)
    (plain : NamedLt.Plain last) (unit : last.typeUnits[id]? = some 0)
    {init : InitTerm} {next : StepTerm} {allow safe : PredTerm}
    (first : stepActOf last .int (requested src).init (fun _ => none) false = .ok init)
    (step : stepActOf last .int (requested src).next (Pipeline.Model.selfTy .int) true = .ok next)
    (permit : PredicateResult last src.constraint "constraints" allow)
    (check : PredicateResult last src.invariant "invariants" safe) :
    ∃ t, trModel last = .ok t ∧ t.S = .int ∧ t.M = selectedModel init next allow safe := by
  obtain ⟨fair, deadlock, assumptions, sc, sp, terminal⟩ := r.settings.run
  obtain ⟨full, layout, noRange⟩ := r.state_layout plain unit
  have c := permit.list
  have v := check.list
  unfold refsFor at assumptions sc sp c v
  simp only [trModel, full, Bool.false_eq_true, ↓reduceIte, layout, r.behavior,
    Bind.bind, Except.bind, assumptions, first, step, v, c, sc, sp, terminal, deadlock]
  erw [noRange]
  refine ⟨_, rfl, rfl, ?_⟩
  dsimp only
  erw [fair]
  rfl

end Pipeline.Surface.Tr.Fragment.Positions
