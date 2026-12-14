import Pilot
import SpockIR.ValueJson

open Certificate273 SpockIR

def encode (xs : List Val) : String := (jarr (xs.map encodeVal)).compress

def main (args : List String) : IO Unit := do
  match args with
  | ["encode"] => IO.println (encodeProgram program).compress
  | ["generate"] =>
    let some xs := generate ctx | throw (IO.userError "incomplete exploration")
    IO.println (encode xs)
  | ["decode"] =>
    let raw ← (← IO.getStdin).readToEnd
    match Lean.Json.parse raw >>= arr >>= List.mapM decodeVal with
    | .error e => throw (IO.userError e)
    | .ok xs =>
      unless raw == encode xs ++ "\n" do throw (IO.userError "noncanonical states")
      -- This hint chooses which equality to prove. Both go through the kernel.
      IO.println (check ctx xs)
      IO.println "import Pilot\nnamespace Certificate273"
      IO.println s!"def supplied : List SpockIR.Val :=\n{repr xs}"
      IO.println "end Certificate273"
  | _ => throw (IO.userError "expected encode, generate or decode")
