import Pipeline.Model

/-!
# A model's parts as Lean definitions (F0017)

The writer `scripts/proofcert_model.lean` and `scripts/proofcert_shallow.lean` share: one
definition for each action and predicate of a model, under a prefix, and the `Model` of them.
What it writes is not trusted; a proof states that it is what `elab` gives.
-/

namespace Pipeline.Shallow

open TypedTLA

/-- The names `pre0`, `pre1`, …, one for each of `xs`. -/
def numbered {α : Type} (pre : String) (xs : List α) : List String :=
  (List.range xs.length).map fun i => s!"{pre}{i}"

/-- A definition of type `ty` for each name and its term. -/
def defsOf {α : Type} [Repr α] (ty : String) (names : List String) (xs : List α) : String :=
  String.join <| (names.zip xs).map fun (n, x) =>
    s!"set_option maxRecDepth 100000 in\ndef {n} : {ty} :=\n  " ++
      Std.Format.pretty (Std.Format.nest 2 (repr x)) 110 ++ "\n\n"

/-- The definitions of a model's parts under the prefix `name`, and the `Model` of them. -/
def modelDefs (what name : String) (M : Model) : Except String String := do
  unless M.stepConstraints.isEmpty && M.stepProps.isEmpty && M.terminal.isNone do
    throw s!"{what}: step constraints, step properties or a terminal predicate"
  let (init, next) := (s!"{name}Init", s!"{name}Next")
  let assumes := numbered s!"{name}Assume" M.assumes
  let invs := numbered s!"{name}Inv" M.invs
  let cons := numbered s!"{name}Con" M.constraints
  let fairActs := numbered s!"{name}Fair" M.fairness
  let fairs := (fairActs.zip M.fairness).map fun (n, f) =>
    s!"\{ strong := {f.strong}, act := {n} }"
  return defsOf "Action" [init, next] [M.init, M.next] ++ defsOf "Expr" assumes M.assumes ++
    defsOf "Expr" invs M.invs ++ defsOf "Expr" cons M.constraints ++
    defsOf "Action" fairActs (M.fairness.map (·.act)) ++
    s!"/-- {what}. -/\ndef {name} : Model :=\n" ++
    s!"  \{ assumes := {assumes}, init := {init}, next := {next}, invs := {invs},\n" ++
    s!"    deadlock := {M.deadlock}, fairness := [{", ".intercalate fairs}],\n" ++
    s!"    cfg := {repr M.cfg},\n" ++
    s!"    constraints := {cons} }\n\n"

end Pipeline.Shallow
