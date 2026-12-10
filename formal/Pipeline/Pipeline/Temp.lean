import Pipeline.Model

/-!
# The syntax of a model's temporal properties

`Temp` is spock's `Temporal` without past, branching and probability: what
`Surface.elabTemp` gives a property, and what `Pipeline/Props.lean` gives a meaning and a
checker.
-/

namespace Pipeline

open TypedTLA

/-- A temporal formula over a model's states (`spock_ir::Temporal` without past, branching
and probability). Predicates are over `self` (and `next`) and the variables of the enclosing
`all` and `any`. -/
inductive Temp where
  | state (e : Expr)
  | step (e : Expr)
  | not (φ : Temp)
  | and (φ ψ : Temp)
  | or (φ ψ : Temp)
  | imp (φ ψ : Temp)
  | always (φ : Temp)
  | eventually (φ : Temp)
  | leadsTo (φ ψ : Temp)
  /-- For every element of `dom`, a closed set, bound to `x`. -/
  | all (x : Var) (dom : Expr) (φ : Temp)
  | any (x : Var) (dom : Expr) (φ : Temp)
  deriving Repr

instance : Inhabited Temp := ⟨.state (.boolLit true)⟩

/-- The environment of a state predicate: the binders `ρ` and the state as `self`. -/
def stEnv (ρ : ValEnv) (s : Val) : ValEnv := ρ.extend "self" s

/-- The environment of a step predicate: the binders `ρ`, `self` and `next`. -/
def spEnv (ρ : ValEnv) (s s' : Val) : ValEnv := (ρ.extend "self" s).extend "next" s'

end Pipeline
