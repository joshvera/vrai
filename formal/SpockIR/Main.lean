import SpockIR

open Lean (Json toJson)
open SpockIR

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def orThrow {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def errJson (e : Err) : Json := Json.mkObj [("kind", Json.str e.kind), ("msg", Json.str e.msg)]

/-- Lean's answer at one state: its successors, or the error. -/
def answer (r : M (List Val)) : Json :=
  match r with
  | .ok succs => Json.mkObj [("succs", jarr (succs.map encodeVal))]
  | .error e => Json.mkObj [("error", errJson e)]

/-- `spockir walks IR WALKS OUT`: for every state of every walk the engine took, Lean's
successors (or error) from it, and Lean's initial states; `ci/walkdiff.py` compares. -/
def walks (irPath walksPath outPath : String) : IO UInt32 := do
  let prog ← orThrow irPath (decodeProgram (← readJson irPath))
  let doc ← readJson walksPath
  let out ← IO.FS.Handle.mk outPath .write
  match Ctx.load prog with
  | .error e =>
    out.putStrLn (Json.mkObj [("load", errJson e)]).compress
    return 0
  | .ok c =>
    out.putStrLn (Json.mkObj [("init", answer c.initStates)]).compress
    let ws ← orThrow "walks" (do arr (← field doc "walks"))
    for (w, wi) in ws.zipIdx do
      let states ← orThrow "states" (do arr (← field w "states"))
      for (st, si) in states.zipIdx do
        let fields ← orThrow "fields" (do (← arr (← field st "fields")).mapM decodeVal)
        let s := Val.struct prog.state fields
        let invs := c.prog.model.invariants.map fun f => match c.predicate f s with
          | .ok b => toJson b
          | .error e => errJson e
        out.putStrLn (Json.mkObj [("walk", jnat wi), ("i", jnat si),
          ("answer", answer (c.successors s)), ("invariants", jarr invs)]).compress
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["encode", input, output] =>
    match Json.parse (← IO.FS.readFile input) >>= decodeProgram with
    | .ok p =>
      IO.FS.writeFile output (encodeProgram p).compress
      return 0
    | .error e =>
      IO.eprintln s!"{input}: {e}"
      return 1
  | ["walks", ir, ws, out] => walks ir ws out
  | _ =>
    IO.eprintln "usage: spockir encode IN OUT | spockir walks IR WALKS OUT"
    return 2
