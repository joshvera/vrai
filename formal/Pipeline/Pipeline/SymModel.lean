import Pipeline.Model

/-!
# Models with constants and a symmetry

The evaluator under a symmetry (`SpockIR.SymEval`) refuses a literal atom of a permuted type:
a model names such atoms only through constants that the symmetry fixes (the set of acceptors,
the quorums). A `SymModel` is a model whose parts may name constants, the constants as closed
expressions, and the permuted atom blocks.

`SymModel.closed` is the Typed TLA model it denotes: every part under `letIn`/`letAct` of the
constants. Verdicts are about this model, in Typed TLA's semantics alone; the symmetry is a
claim the checker tests (`Pipeline.IR.verifyIRSym`), not part of the meaning.
-/

namespace Pipeline

open TypedTLA

/-- A model with constants and a symmetry. -/
structure SymModel where
  /-- The model. Its parts may name the constants. -/
  model : Model
  /-- The constants, closed expressions, bound outermost in every part. -/
  consts : List (Var × Expr) := []
  /-- The permuted atom blocks, each with its number of atoms. -/
  sym : List (Nat × Nat) := []

/-- `b` under the constants. -/
def bindE (cs : List (Var × Expr)) (b : Expr) : Expr := cs.foldr (fun c b => .letIn c.1 c.2 b) b

/-- `a` under the constants. -/
def bindA (cs : List (Var × Expr)) (a : Action) : Action :=
  cs.foldr (fun c a => .letAct c.1 c.2 a) a

/-- **The Typed TLA model of a `SymModel`**: every part binds the constants. -/
def SymModel.closed (S : SymModel) : Model where
  assumes := S.model.assumes.map (bindE S.consts)
  init := bindA S.consts S.model.init
  next := bindA S.consts S.model.next
  invs := S.model.invs.map (bindE S.consts)
  deadlock := S.model.deadlock
  fairness := S.model.fairness.map fun f => ⟨f.strong, bindA S.consts f.act⟩
  cfg := S.model.cfg

end Pipeline
