import CertifiedRun.Proof

namespace CertifiedRun
open Lean (Json)
open Pipeline.Lowering

def readRows (p : SpockIR.Program) (j : Json) (key : String) :
    Except String (List SpockIR.Val) := do
  let rows : List Json ← j.getObjValAs? _ key
  rows.mapM fun raw => do
    let x ← SpockIR.decodeVal raw
    unless SpockIR.encodeVal x == raw && vtB p (stateTy p) x do
      throw s!"invalid or lossy {key} value"
    return x

def declarations (raw : Json) (key : String) : Except String (Array Site) := do
  let decls : Array Json ← raw.getObjValAs? _ key
  decls.mapM fun f => f.getObjValAs? _ "span"

def decode (j : Json) : Except String (Request × Observation) := do
  let graph ← _root_.Surface.decodeGraph (← j.getObjVal? "graph")
  let raw ← j.getObjVal? "program"
  let files : List String ← raw.getObjValAs? _ "files"
  unless files == graph.files.map (·.path) do throw "source layout mismatch"
  let program ← SpockIR.decodeProgram raw
  let sites := Sites.mk (← declarations raw "actions") (← declarations raw "fns")
  let q : Request := ⟨← j.getObjValAs? _ "requested",graph,← j.getObjValAs? _ "expectedReceipt",
    ← j.getObjValAs? _ "invariants",← j.getObjValAs? _ "steps"⟩
  let actual ← match ← j.getObjValAs? String "kind" with
    | "ok" => pure Actual.pass
    | "invariant" => do
      let origin ← (j.getObjValAs? Identity "origin").mapError fun _ => "missing witness origin"
      pure (.invariant origin (← j.getObjValAs? _ "name") (← readRows program j "rows"))
    | reason => pure (.other s!"unsupported outcome {reason}")
  let e : Observation := {
    sites, program, actual
    invocation := ← j.getObjValAs? _ "observed"
    receipt := ← j.getObjValAs? _ "receipt"
    cached := ← j.getObjValAs? _ "cached"
    unchecked := ← j.getObjValAs? _ "unchecked"
    exit := ← j.getObjValAs? _ "exit"
    cover := ← readRows program j "cover"
    distinct := ← j.getObjValAs? _ "distinct"
    publicKind := ← j.getObjValAs? _ "publicKind"
    publicName := ← j.getObjValAs? _ "publicName"
    publicRows := ← readRows program j "publicRows" }
  return (q,e)

/-- The two stages of certify, with the cover or replay timed separately. -/
def check (input : String) : IO (Except String Unit) := do
  match Lean.Json.parse input >>= decode with
  | .error why => return .error why
  | .ok (q,e) =>
    match prepare q e with
    | .error why => return .error why
    | .ok p =>
      let start ← IO.monoMsNow
      let result := validate q e p
      let stage := match e.actual with | .pass => "cover" | _ => "replay"
      IO.eprintln s!"{stage} {(← IO.monoMsNow) - start}ms"
      return result

end CertifiedRun
