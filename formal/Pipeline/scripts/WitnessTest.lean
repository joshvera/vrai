import Pipeline.Witness

open Pipeline Pipeline.Witness

/-- Diagnostics only. Acceptance always comes from the checker under test. -/
def explain (b : Binding) (r : Report) : String := Id.run do
  if r.name != b.key then return "identity"
  let M := b.model.M
  if !M.assumes.all (fun φ => isTrue (M.ev (fun _ => none) φ)) then return "assumptions"
  if (M.evA (fun _ => none) M.init).2 then return "generation 0"
  let mut prev : Option TypedTLA.Val := none
  for (row, i) in r.states.zipIdx do
    let s := decode b.firstAtom row
    match prev with
    | none => if !memB s (initsC M) then return "init 0"
    | some p =>
      if (M.evA (Model.env p) M.next).2 then return s!"generation {i}"
      if !memB s (succsC M p) then return s!"edge {i}"
    prev := some s
  let some s := prev | return "empty"
  match M.ev (Model.env s) b.pred with
  | .ok (.bool true) => return s!"predicate {r.states.length - 1}"
  | .ok (.bool false) => return "unexpected rejection of failing predicate"
  | _ => return s!"evaluation {r.states.length - 1}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected decoded reports")
  let b ← IO.ofExcept load
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let rs : List Report ← IO.ofExcept (Lean.fromJson? j)
  for r in rs do
    IO.println (if replay r then "accepted" else explain b r)
