import Base

namespace F0029.Controls
open TypedTLA

/-- Distinguish a refused program from an admitted one that faults. -/
def run (e : Term) : Option EvalRes := do
  let (_, code) ← translate empty e
  return evalM cfg FnEnv.empty (fun _ => none) code

def chooseEnd (n : Int) : Term :=
  .bind "x" (.window (.num 3) (.num 7))
    (.branch (.call "positive" (.num n))
      (.bind "x" (.field (.name "x") "hi") (.name "x"))
      (.field (.name "x") "lo"))

example : run (chooseEnd 1) = some (.ok (.int 7)) := by decide
example : run (chooseEnd 0) = some (.ok (.int 3)) := by decide

-- Neither branch selection nor an unused binding excuses a bad static check.
example : run (.branch (.flag true) (.num 3) (.flag false)) = none := by decide
example : run (.branch (.flag true) (.bind "x" (.num 1) (.name "x")) (.name "x")) =
    none := by decide
example : run (.field (.window (.num 1) (.num 2)) "missing") = none := by decide
example : run (.call "positive" (.flag true)) = none := by decide
example : run (.call "unknown" (.num 1)) = none := by decide

def overflow : Term := .num 9223372036854775808
example : run (.bind "unused" overflow (.num 1)) = some .err := by decide
example : run (.branch (.flag false) overflow (.num 1)) = some (.ok (.int 1)) := by decide
example : run (.call "positive" overflow) = some .err := by decide
example : run (.num (-9223372036854775808)) = some (.ok (.int (-9223372036854775808))) :=
  by decide

/-- A well-typed change of guard breaks the semantic claim at equality. -/
def nonnegative : Expr := .letIn "x" (.intLit 0) (.le (.intLit 0) (.var "x"))

theorem mutation :
    HasType (liftScope layout empty) nonnegative .bool ∧
    ¬ Agrees (.call "positive" (.num 0)) nonnegative := by
  refine ⟨.letIn .intLit (.le .intLit (.var (by simp [TyEnv.extend]))), ?_⟩
  intro h
  have bad : EvalRes.ok (.bool true) = .ok (.bool false) := h empty
  contradiction

#print axioms F0029.endToEnd
#print axioms F0029.accepted
#print axioms mutation

end F0029.Controls
