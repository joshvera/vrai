import Discipline.Translate
open SpockIR Discipline
def main (args : List String) : IO Unit := do
  if args.length < 2 then throw (IO.userError "missing inputs")
  let mut actions := 0
  let mut ops := 0
  let mut calls := 0
  let mut reads := 0
  for path in args.tail do
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let prog ← IO.ofExcept (decodeProgram j)
    let marks ← IO.ofExcept (decodeOpMarks j)
    let count := marks.toList.filterMap id |>.length
    match Layout.of prog marks with
    | .error why =>
      if args.head? != some "plain" || count != 0 || why != "no interface operations" then
        throw (IO.userError s!"{path} {count} {why}")
    | .ok L =>
      if args.head? == some "plain" || count == 0 then throw (IO.userError path)
      ops := ops + count
      let acts := modelActions L
      if acts.isEmpty then throw (IO.userError path)
      for a in acts do
        let t ← IO.ofExcept (translate L a)
        if !wtB [t.fr] t.ℓ t.term || !committedRB t.term then throw (IO.userError s!"{path} {a}")
        actions := actions + 1
        calls := calls + t.term.ops
        reads := reads + t.term.reads
  IO.println (Lean.Json.compress (Lean.toJson [args.tail.length, ops, actions, calls, reads]))
