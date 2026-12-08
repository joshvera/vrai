import SpockIR.Json
import SpockIR.Value

/-! `spock_ir::value::Value` JSON, as the engine's reports and the walk dumper write it. -/

namespace SpockIR

open Lean (Json toJson)

partial def decodeVal (j : Json) : D Val := do
  let (k, v) ← variant j
  match k with
  | "Bool" => return .bool (← bool v)
  | "Int" => return .int (← int v)
  | "Atom" => do let xs ← arr v; return .atom (← nat (← at_ xs 0)) (← nat (← at_ xs 1))
  | "Struct" => do let xs ← arr v; return .struct (← nat (← at_ xs 0)) (← (← arr (← at_ xs 1)).mapM decodeVal)
  | "Ctor" => do
    let xs ← arr v
    return .ctor (← nat (← at_ xs 0)) (← nat (← at_ xs 1)) (← (← arr (← at_ xs 2)).mapM decodeVal)
  | "Tuple" => return .tuple (← (← arr v).mapM decodeVal)
  | "Set" => return Val.mkSet (← (← arr v).mapM decodeVal)
  | "Seq" => return .seq (← (← arr v).mapM decodeVal)
  | "Map" => do
    let es ← (← arr v).mapM fun p => do
      let xs ← arr p; return (← decodeVal (← at_ xs 0), ← decodeVal (← at_ xs 1))
    return .map (es.foldl (fun acc (k, v) => Val.put k v acc) [])
  | _ => throw s!"unsupported value {k}"

partial def encodeVal : Val → Json
  | .bool b => tag "Bool" (toJson b)
  | .int n => tag "Int" (toJson n)
  | .atom t i => tag "Atom" (jnats [t, i])
  | .struct t fs => tag "Struct" (jarr [jnat t, jarr (fs.map encodeVal)])
  | .ctor t i fs => tag "Ctor" (jarr [jnat t, jnat i, jarr (fs.map encodeVal)])
  | .tuple es => tag "Tuple" (jarr (es.map encodeVal))
  | .set es => tag "Set" (jarr (es.map encodeVal))
  | .seq es => tag "Seq" (jarr (es.map encodeVal))
  | .map es => tag "Map" (jarr (es.map fun (k, v) => jarr [encodeVal k, encodeVal v]))

end SpockIR
