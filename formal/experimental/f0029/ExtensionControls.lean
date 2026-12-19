import Extension

namespace F0029.ExtensionControls
open TypedTLA

def run (s : Assignment) : Option EvalRes := do
  let (_, code) ← s.translate empty
  return evalM cfg FnEnv.empty (fun _ => none) code

-- The guard reads a Bool local. The terminal and selected arm read Int
-- locals with the same name. The generated temporary also uses "n".
def request (d : Destination) (p q : Bool) : Assignment :=
  ⟨"n", d, .branch (.flag p) (.num (-1))
    (.branch (.bind "n" (.flag q) (.name "n"))
      (.bind "n" (.num 3) (.name "n"))
      (.bind "n" (.num 7) (.name "n"))), .name "n"⟩

-- Check both rows really are flattened and every leaf is marked.
def recorded : Bool :=
  match checkRows empty .nat (request .nat false true).rhs with
  | some (.cons _ _ .narrow (.cons _ _ .narrow (.last _ .narrow))) => true
  | _ => false

example : recorded = true := by decide
example : run (request .nat false true) = some (.ok (.int 3)) := by decide
example : run (request .nat false false) = some (.ok (.int 7)) := by decide
example : run (request .nat true true) = some .err := by decide
example : run (request .int true true) = some (.ok (.int (-1))) := by decide
example : run { request .nat true false with body := .flag true } = some .err := by decide
example : run ⟨"x", .nat, .branch (.flag false) (.num 1) (.num 0), .name "x"⟩ =
    some (.ok (.int 0)) := by decide
example : run ⟨"x", .nat, .branch (.flag false) (.num 1)
    (.branch (.flag false) (.num 3) (.num (-1))), .name "x"⟩ = some .err := by decide
example : run ⟨"x", .nat, .branch (.call "positive" (.num 9223372036854775808))
    (.num 3) (.num 7), .name "x"⟩ = some .err := by decide
example : run ⟨"x", .nat, .branch (.flag true) (.num 1)
    (.branch (.flag false) (.num 3) (.flag true)), .name "x"⟩ = none := by decide
example : run ⟨"x", .nat, .branch (.flag true)
    (.bind "n" (.num 3) (.name "n")) (.name "n"), .name "x"⟩ = none := by decide
example : run ⟨"x", .nat, .branch (.num 0) (.num 3) (.num 7), .name "x"⟩ = none := by decide

/-- Replaying the Int implementation at the same core layout silently
drops the check. Its result at -1 contradicts the Nat source. -/
theorem droppedConversion :
    ∃ code, (request .int true false).translate empty = some (.int, code) ∧
      HasType (liftScope layout empty) code .int ∧
      ¬ (request .nat true false).Agrees code := by
  have ok : Assignment.Valid empty (request .int true false) .int :=
    ⟨.branch .flag .num (.branch (.bind .flag (.name rfl))
      (.bind .num (.name rfl)) (.bind .num (.name rfl))), .name rfl⟩
  obtain ⟨code, out, typed, agrees⟩ := Assignment.endToEnd ok
  refine ⟨code, out, typed, ?_⟩
  intro wrong
  have bad : EvalRes.ok (.int (-1)) = .err := (agrees empty).symm.trans (wrong empty)
  contradiction

#print axioms Assignment.endToEnd
#print axioms Assignment.accepted
#print axioms droppedConversion

end F0029.ExtensionControls
