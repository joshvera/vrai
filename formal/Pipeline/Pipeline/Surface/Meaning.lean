import Pipeline.FxModel
import Pipeline.Temp
import Pipeline.SymModel
import Pipeline.IR.RefineSymVerify

/-!
# What a front end makes of a model

`Meaning` is the model of a `.spock` file with what the verdicts and the IR diff read beside it:
the names of its invariants, its temporal properties, and the settings no verdict speaks about.
`FxMeaning` is the same for the effect form, `Refined` and `FxRefined` for refinements, and
`Reading` for the IR diff. `Frontend` is a front end: what it makes of each model of a file.
The typed translator gives one (`Tr.Frontend.tr`), and the commands of `pipeline` and the
verdict theorems (`Surface/Verify.lean`) read it through this interface.
-/

-- Decidable equality of a front end's results: the certificates state by `native_decide` that
-- a front end gives their model.
deriving instance DecidableEq for Except

namespace Pipeline.Surface

abbrev TExpr := TypedTLA.Expr
abbrev TAction := TypedTLA.Action
abbrev E := Except String

open TypedTLA

/-- The name of the invariant made from the declared types; not an identifier, so no function
of the file has it. -/
def typesName : String := "(declared types)"

/-- The name of the invariant made from the declared types of the handler's state. -/
def handlerTypesName : String := "(declared types of the handler)"

/-! ### Rankings (F0017 ML-S)

`rankings = [ranking(target, case, ..), ..]` (F0017 §7) names, for a spec the model refines or a
property it has, the levels that a liveness proof descends: a case is `when(guard, [level,
..])` or, last, `[level, ..]`; a level is `(rank, helper)`, with `rank` a function of the state
to `Int` or an integer literal, and `helper` an action of the model's fairness or `none`. They
do not change the model's meaning; the certificate generator reads them. -/

/-- A level's rank. -/
inductive RankD where
  | fn (e : Expr)
  | lit (n : Int)

/-- A level: its rank, and its helper as an index into the model's fairness (`none` for
`none`). -/
structure LevelD where
  rank : RankD
  helper : Option Nat

/-- A case: its guard (`none` for the last, unguarded case) and its levels. -/
structure CaseD where
  guard : Option Expr
  levels : List LevelD

/-- A ranking: what it is for (`spec` path or property name, as written) and its cases. -/
structure RankingD where
  target : String
  cases : List CaseD

/-- What a front end made of a model. -/
structure Meaning where
  model : Model
  /-- The checked source has assumptions alone, without declared or inherited behavior. -/
  assumptionsOnly : Bool := false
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
  /-- The model's `rankings`, or why they do not read. -/
  rankings : Except String (List RankingD) := .ok []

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

/-- What a front end made of one refinement of a model. -/
structure Refined where
  /-- The model, with its fairness. -/
  model : Model
  /-- The spec it refines, with its fairness, as a model of the used file. -/
  spec : Model
  /-- The mapping, over `self`: a state of `spec` in the used file's layout. -/
  map : Expr
  /-- The model's declared symmetry, when the front end reads it: the atom blocks it permutes,
  each with its number of atoms. -/
  sym : List (Nat × Nat) := []
  deriving DecidableEq

/-- What a front end made of one refinement of a model's effect form. -/
structure FxRefined where
  model : FxModel
  spec : Model
  /-- The mapping, over the workload's state. The verdict is about `fxMap map`. -/
  map : Expr
  /-- The carrier field's index and the state's number of fields. -/
  carrier : Nat
  fields : Nat

/-- One reading of a model, as the diff compares it with the IR: `elabModel`'s, the effect
form's handler-substituted model, or the typed translator's (`Tr/IRDiff.lean`). -/
structure Reading where
  model : Model
  state : String
  /-- The model's invariants, by name. -/
  invNames : List String
  /-- The invariants made from the declared types; all hold where the IR's value is typed. -/
  types : List Expr
  /-- A state in `elabModel`'s layout, in this reading's. -/
  place : Val → Except String Val := pure
  /-- Every `fn f(self) -> Bool` of the state's `impl`, by name, over `self` on this
  reading's state: the predicate, or why the reading has none. -/
  preds : List (String × Except String Expr)
  /-- Every `fn f(self, next: State) -> Bool` of the state's `impl`, over `self` and `next`. -/
  stepPreds : List (String × Except String Expr) := []
  /-- The names of the model's constraints, step properties and terminal predicate (M10); the
  effect form has none. -/
  constraintNames : List String := []
  stepConstraintNames : List String := []
  stepPropNames : List String := []
  terminalName : Option String := none
  /-- The temporal properties, and those not modelled; `none` in the effect form, whose
  properties the diff does not compare. -/
  props : Option (List (String × Temp) × List (String × String)) := none

/-- **A front end, as the commands of `pipeline` read it**: the models of a file and what it
makes of each, the plain model, its effect form, their refinements and the diff's reading.
`elab` over a file's tree (`Frontend.elab`) and the typed translator over a source graph
(`Tr.Frontend.tr`) both give one. -/
structure Frontend where
  models : List String
  /-- Whether the model binds a handler, so that it has an effect form. -/
  binds : String → Bool
  meaning : String → Except String Meaning
  fxMeaning : String → Except String FxMeaning
  refined : String → Nat → Except String Refined
  fxRefined : String → Nat → Except String FxRefined
  /-- The diff's reading of the model, of its effect form with `true`. -/
  reading : Bool → String → Except String Reading
  /-- The safety part of the model under its declared symmetry: each permuted type's atoms in
  a block of their own, the literals that hold them as constants (`Surface/Hoist.lean`). -/
  symModel : String → Except String SymModel
  /-- Refinement `k` of the model under its declared symmetry, as `symModel`. -/
  symRefined : String → Nat → Except String IR.SymRefine


/-- A front end that refuses every model with `e` (an input that does not decode). -/
def Frontend.failing (e : String) : Frontend where
  models := []
  binds _ := false
  meaning _ := .error e
  fxMeaning _ := .error e
  refined _ _ := .error e
  fxRefined _ _ := .error e
  reading _ _ := .error e
  symModel _ := .error e
  symRefined _ _ := .error e

end Pipeline.Surface
