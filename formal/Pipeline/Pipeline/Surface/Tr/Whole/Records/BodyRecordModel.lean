import Pipeline.Surface.Tr.Whole.Records.BodyRecordAbsence

/-! F0019, #440. Model checks can read and write name resolutions while
instantiating types and checking closures in a fresh body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open BodyHistory BodyHistory.Slots

variable {k : FocusAt true} {params : List Param} {body : SExpr}

private theorem captures (e : SExpr) : Slots.Safe k (Check.captures e) := by
  unfold Check.captures
  checker_slots

/-- The lifted predicate or view sees syntax at the enclosing formula's
unit. Its captures are read from the actual enclosing checker body. -/
theorem formulaFunction (state ret what) (args : Good k params) (src : Good k body) :
    Slots.Safe k (Check.liftFn params body state ret what) := by
  have readCaptures := @captures k
  unfold Check.liftFn
  generalize Check.captures = read at readCaptures ⊢
  checker_slots

/-- A fairness closure invokes the action checker. Its branch can
contain further probes and record checks under the lifted scope. -/
theorem formulaAction (state) (args : Good k params) (src : Good k body) :
    Slots.Safe k (Check.liftAction params body state) := by
  have readCaptures := @captures k
  unfold Check.liftAction
  generalize Check.captures = read at readCaptures ⊢
  checker_slots

open _root_.Surface.Check (St M)
variable {u j : Nat} {sp : Span} {s t : St} {α : Type} {work : M α} {x : α}

/-- Each recursive formula check runs at its own declaration unit,
leaving the watched address and the registered bodies unchanged. -/
theorem ModelInputs.switch (h : ModelInputs u sp s j) (unit : Nat) :
    ModelInputs u sp {s with cur := unit} unit :=
  ⟨h.initial.atUnit unit,⟨h.log.ledger,h.log.signatures,h.log.previous⟩,h.formulas⟩

theorem ModelInputs.inUnit {unit} (h : ModelInputs u sp s j)
    (run : (Check.inUnit unit work).run s = .ok (x,t))
    (inside : ∀ z, work.run {s with cur := unit} = .ok (x,z) →
      ModelInputs u sp {s with cur := unit} unit → ModelInputs u sp z unit) :
    ModelInputs u sp t j := by
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect run
  have out := (inside z body (h.switch unit)).switch j
  have cur : s.cur = j := h.initial.cur
  rw [cur]
  exact out

/-- Read the tail at the unit returned by this lookup, including a
formula reached from an imported spec or another formula. -/
theorem ModelInputs.formula {name f b unit} {check : SExpr → M α}
    (h : ModelInputs u sp s j)
    (found : s.callables.get? name = some (.formula f b unit))
    (run : (Check.inUnit unit (check (Check.blockTail f.body))).run s = .ok (x,t))
    (recurse : ∀ e, Good ((ordinaryName u sp).home unit) e →
      ∀ z, (check e).run {s with cur := unit} = .ok (x,z) →
      ModelInputs u sp {s with cur := unit} unit → ModelInputs u sp z unit) :
    ModelInputs u sp t j :=
  h.inUnit run (recurse _ (Good.blockTail (h.formulas _ _ _ _ found)))

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
