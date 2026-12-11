import Pipeline.FxModel
import Pipeline.Temp

/-!
# What a front end makes of a model

`Meaning` is the model of a `.spock` file with what the verdicts and the IR diff read beside it:
the names of its invariants, its temporal properties, and the settings no verdict speaks about.
`FxMeaning` is the same for the effect form. `elab` (`Elab.lean`) and the typed translator
(`Tr/*`) both give these, so the commands of `pipeline` read either.
-/

namespace Pipeline.Surface

open TypedTLA

/-- The name of the invariant made from the declared types; not an identifier, so no function
of the file has it. -/
def typesName : String := "(declared types)"

/-- The name of the invariant made from the declared types of the handler's state. -/
def handlerTypesName : String := "(declared types of the handler)"

/-- What a front end made of a model. -/
structure Meaning where
  model : Model
  /-- The state struct's name. -/
  state : String
  /-- The model's invariants by name, `typesName` first if the state's type has ranges. -/
  invNames : List String
  /-- The model's properties of the form `eventually(always(State::p))`, as `(name, p)`, when
  its fairness is exactly `[weakly_fair(next)]`: what `Stab` states. -/
  stabs : List (String × Expr)
  /-- The model's temporal properties, by name (`Pipeline/Props.lean`), and why each of the
  others is not modelled. -/
  props : List (String × Temp) := []
  propErrs : List (String × String) := []
  /-- Settings the model has that no verdict speaks about. -/
  ignored : List String
  /-- The model's properties of the form `leads_to(State::p, State::q)`, as `(name, p, q)`,
  when its fairness is modelled: what `LeadsToFC` (`Pipeline/Constrained.lean`) states, under
  that fairness and the model's constraints. -/
  leads : List (String × Expr × Expr) := []
  /-- The conjuncts of the model's `inductive` invariant (F0017), which only `spock prove`
  reads: the declared types first, as in `invs`. `none` where one does not elaborate. -/
  inductiveInv : Option (List Expr) := none
  /-- The names of the model's `constraints`, `step_constraints` and `step_properties`, in
  the order of `Model`'s lists, and of its `terminal`. -/
  constraintNames : List String := []
  stepConstraintNames : List String := []
  stepPropNames : List String := []
  terminalName : Option String := none

/-- What a front end made of a model's effect form. -/
structure FxMeaning where
  model : FxModel
  /-- The state struct's name, its carrier field's index, and its number of fields. -/
  state : String
  carrier : Nat
  fields : Nat
  /-- The names of `model.invs`, then of `model.hinvs`. -/
  invNames : List String
  /-- The names of `model.props`, and why each of the other properties is not modelled. -/
  propNames : List String := []
  propErrs : List (String × String) := []
  ignored : List String

end Pipeline.Surface
