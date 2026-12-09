import SpockIR.Json
import SpockIR.Eval

/-! Helpers the certificate executables share (`spockcert`, `tlccert`, `spockworld`). -/

open Lean (Json)
open SpockIR

def readJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def liftD {α : Type} (what : String) : D α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def liftE {α : Type} (what : String) : M α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e.kind}: {e.msg}")

/-- The position of the first element of `xs` satisfying `p`, or `none`. -/
def findIdx {α : Type} (xs : Array α) (p : α → Bool) : Option Nat :=
  (xs.zipIdx.find? fun (x, _) => p x).map (·.2)
