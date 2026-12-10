import SpockIR
import SpockIR.Walks
import SpockIR.SymReach

open Lean (Json toJson)
open SpockIR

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
  | ["symwalks", ir, ws, out] => symWalks ir ws out
  | ["symreach", ir] => symReach ir 2000000
  | ["symreach", ir, cap] => symReach ir cap.toNat!
  | _ =>
    IO.eprintln "usage: spockir encode IN OUT | spockir walks IR WALKS OUT | spockir symwalks IR WALKS OUT | spockir symreach IR [CAP]"
    return 2
