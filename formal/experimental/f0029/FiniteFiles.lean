import FiniteVerdict
import SurfaceQuote

/- Only data crosses the file boundary. The verification module quotes
the original AST and the supplied candidate independently. -/
namespace F0029.Finite
open TypedTLA Pipeline Lean

inductive Data where
  | flag (b : Bool)
  | number (i : Int)
  | atom (id : Nat)
  | pair (left right : Data)
  | inl (v : Data)
  | inr (v : Data)
  | set (items : List Data)
  | map (entries : List (Data × Data))
  | seq (items : List Data)
  deriving ToJson, FromJson

partial def encode : Val → Except String Data
  | .bool b => .ok (.flag b)
  | .int i => .ok (.number i)
  | .atom i => .ok (.atom i)
  | .bv .. => .error "bit vector in certificate"
  | .pair a b => do return .pair (← encode a) (← encode b)
  | .inl x => do return .inl (← encode x)
  | .inr x => do return .inr (← encode x)
  | .set vs => do return .set (← vs.mapM encode)
  | .seq vs => do return .seq (← vs.mapM encode)
  | .map ps => do return .map (← ps.mapM fun (x,y) => do return (← encode x,← encode y))

partial def decode : Data → Val
  | .flag b => .bool b
  | .number i => .int i
  | .atom i => .atom i
  | .pair a b => .pair (decode a) (decode b)
  | .inl v => .inl (decode v)
  | .inr v => .inr (decode v)
  | .set vs => .set (vs.map decode)
  | .seq vs => .seq (vs.map decode)
  | .map ps => .map (ps.map fun (x,y) => (decode x,decode y))

inductive Payload where
  | closure (states : List Data)
  | failure (reason : Failure) (trace : List Data)
  deriving ToJson, FromJson

structure Artifact where
  surface : Json
  selection : String
  evidence : Payload
  deriving ToJson, FromJson

def input : IO (Json × _root_.Surface.Graph × String) := do
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile "surface.json"))
  let g ← IO.ofExcept (_root_.Surface.decodeGraph raw)
  let name ← IO.FS.readFile "selection"
  return (raw,g,name)

def candidate : IO Candidate := do
  let (raw,_,name) ← input
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "candidate.json"))
  let a : Artifact ← IO.ofExcept (fromJson? j)
  unless toJson a == j && a.surface == raw && a.selection == name do
    throw (IO.userError "malformed artifact or wrong input")
  match a.evidence with
  | .closure xs => return .closure (Tree.ofList (xs.map decode))
  | .failure why tr => return .failure why (tr.map decode)

end F0029.Finite
