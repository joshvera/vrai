import Surface.Check.Model
import Surface.Json

/-! Compile unchanged against each checker in a separate module directory. -/
namespace Study
open Surface Surface.Check

def load (file : String) : IO (Array (Graph × String)) := do
  let mut inputs := #[]
  for line in (← IO.FS.lines file) do
    let .ok g := Lean.Json.parse line >>= decodeGraph
      | throw (IO.userError "cannot decode graph")
    for model in g.models do inputs := inputs.push (g, model)
  if inputs.isEmpty then throw (IO.userError "no models")
  return inputs

def snapshot (file out : String) : IO Unit := do
  let inputs ← load file
  let h ← IO.FS.Handle.mk out .write
  for record in [false, true] do
    let mut accepted := 0
    for (g, m) in inputs do
      h.putStrLn (reprStr (g.entry, m, record))
      match checkModel g m record with
      | .error d => h.putStrLn (reprStr d)
      | .ok s =>
        accepted := accepted + 1
        h.putStrLn (reprStr (s.stateTy, s.typed))
        h.putStrLn (reprStr (s.tyAt.toList, s.wantAt.toList, s.resAt.toList, s.patTy.toList))
        h.putStrLn (reprStr (s.monoTy.toList, s.monoWant.toList, s.monoRes.toList, s.monoPat.toList))
        h.putStrLn (reprStr (s.monoClash.toList, s.resClash.toList))
    IO.println s!"{file} record={record} accepted={accepted} total={inputs.size}"

def cost (record : Bool) : IO Unit := do
  let inputs ← load "corpus.jsonl"
  let mut kept := #[]
  let start ← IO.monoNanosNow
  for (g, m) in inputs do
    kept := kept.push (checkModel g m record)
  let elapsed := (← IO.monoNanosNow) - start
  let mut accepted := 0
  let mut count := 0
  for r in kept do
    if let .ok st := r then
      accepted := accepted + 1
      count := count + st.typed.size
  IO.println s!"accepted={accepted} completed={kept.size} checksum={count} ns={elapsed}"

end Study
