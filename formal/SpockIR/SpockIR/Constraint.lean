import SpockIR.Eval

/-!
# State and step constraints

A model's `constraints` are functions `fn(self: State) -> Bool` and its `step_constraints`
functions `fn(self: State, next: State) -> Bool` (`Model.constraints`,
`Model.stepConstraints`). The engine bounds its search with them
(`spock_engine/src/search.rs`, `constrained_in` and `Work::look`): a successor is stored, and
later expanded, when it holds every state constraint and the step to it holds every step
constraint. This file gives the two lists that meaning, as the engine evaluates them.

* `Ctx.stateIn c s`: the state constraints on `s`, in order, stopping at the first that is
  `false` (`failing_among`); an error of a constraint that is evaluated is the answer.
* `Ctx.inModel c s s'`: `constrained_in`. The state constraints on the successor, and, if they
  hold, the step constraints on the step.
* `Ctx.stateOk`, `Ctx.stepOk`: the Boolean readings: the answer is `true`, without an error.
  `inModel_ok_true`: `inModel` answers `true` exactly when both hold.
* `stateOk_nil`, `stepOk_nil`: a model without constraints excludes nothing.

Constraints are evaluated at `maxDepth`, like the model's other predicates (`Ctx.predicate`).
-/

namespace SpockIR

/-- The value of the model's function `f` of a step, `fn(self: State, next: State) -> Bool`:
the state in local `0`, its successor in local `1` (`spock_engine/src/compile.rs`, the sources
`[Src::Cur, Src::Next]` of a step predicate). -/
def Ctx.stepPredicate (c : Ctx) (f : FnId) (s s' : Val) : M Bool := do
  let some fn := c.prog.fns[f]? | unsup s!"no function {f}"
  (← eval c maxDepth (((Env.new fn.locals.length).put 0 s).put 1 s') fn.body).asBool

/-- Whether every check of `fs` holds, in order: the first that answers `false` ends the
evaluation, and so does the first error. -/
def holdAll (p : FnId → M Bool) : List FnId → M Bool
  | [] => .ok true
  | f :: fs => do if ← p f then holdAll p fs else pure false

/-- The state constraints on `s`. -/
def Ctx.stateIn (c : Ctx) (s : Val) : M Bool :=
  holdAll (c.predicate · s) c.prog.model.constraints

/-- The step constraints on the step from `s` to `s'`. -/
def Ctx.stepIn (c : Ctx) (s s' : Val) : M Bool :=
  holdAll (c.stepPredicate · s s') c.prog.model.stepConstraints

/-- **Whether the step from `s` to `s'` is in the model**, as the engine decides it: the
successor holds the state constraints, and then the step holds the step constraints. -/
def Ctx.inModel (c : Ctx) (s s' : Val) : M Bool := do
  if ← c.stateIn s' then c.stepIn s s' else pure false

/-- The answer `true`, without an error. -/
def holds : M Bool → Bool
  | .ok b => b
  | .error _ => false

/-- `s` holds every state constraint. -/
def Ctx.stateOk (c : Ctx) (s : Val) : Bool := holds (c.stateIn s)

/-- The step from `s` to `s'` holds every step constraint. -/
def Ctx.stepOk (c : Ctx) (s s' : Val) : Bool := holds (c.stepIn s s')

theorem holds_iff {m : M Bool} : holds m = true ↔ m = .ok true := by
  cases m with
  | ok b => cases b <;> simp [holds]
  | error e => simp [holds]

/-- **The engine keeps a step exactly when both readings hold.** -/
theorem Ctx.inModel_ok_true (c : Ctx) (s s' : Val) :
    c.inModel s s' = .ok true ↔ c.stateOk s' = true ∧ c.stepOk s s' = true := by
  simp only [Ctx.inModel, Ctx.stateOk, Ctx.stepOk, holds_iff]
  cases c.stateIn s' with
  | error e => simp [bind, Except.bind]
  | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure]

/-- Where `inModel` answers, a `false` is a constraint that does not hold: no error is read as
an exclusion. -/
theorem Ctx.inModel_ok_false (c : Ctx) {s s' : Val} (h : c.inModel s s' = .ok false) :
    c.stateOk s' = false ∨ c.stepOk s s' = false := by
  cases hs : c.stateOk s' with
  | false => exact Or.inl rfl
  | true =>
    cases ht : c.stepOk s s' with
    | false => exact Or.inr rfl
    | true => rw [((c.inModel_ok_true s s').2 ⟨hs, ht⟩)] at h; cases h

theorem Ctx.stateOk_nil {c : Ctx} (h : c.prog.model.constraints = []) (s : Val) :
    c.stateOk s = true := by
  simp [Ctx.stateOk, Ctx.stateIn, h, holdAll, holds]

theorem Ctx.stepOk_nil {c : Ctx} (h : c.prog.model.stepConstraints = []) (s s' : Val) :
    c.stepOk s s' = true := by
  simp [Ctx.stepOk, Ctx.stepIn, h, holdAll, holds]

end SpockIR
