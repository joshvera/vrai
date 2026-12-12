import Pipeline.Lowering.Check
import Pipeline.Lowering.Show
import Pipeline.Surface.Cli
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Tr.IRDiff
open Pipeline Pipeline.Surface Pipeline.Lowering TypedTLA
partial def why (c : Cfg) (D : List Var) (Γ : Ren) : Action → Action → List String
  | .ret a, .ret b => if eqE c D Γ a b then [] else [s!"RET\n  {showE a}\n  {showE b}"]
  | .letAct x e a, b =>
    if aeqA c D Γ (.letAct x e a) b then [] else
    match b with
    | .letAct y e' b' =>
      if eqE c D Γ e e' then why c D (.both x y :: Γ) a b'
      else match e with
        | .var z => match target Γ z with
          | some y => why c D (.left x y :: Γ) a b
          | none => [s!"LET\n  {showE e}\n  {showE e'}"]
        | _ => match a, b with
          | .ret (.var _), .ret e2 => [s!"YIELD\n  {showE e}\n  {showE e2}"]
          | _, _ => [s!"LET\n  {showE e}\n  {showE e'}"]
    | _ => match e with
        | .var z => match target Γ z with
          | some y => why c D (.left x y :: Γ) a b
          | none => ["LET/other"]
        | _ => match a, b with
          | .ret (.var _), .ret e2 => [s!"YIELD\n  {showE e}\n  {showE e2}"]
          | _, _ => ["LET vs non-let"]
  | .req p a, .req q b => if eqE c D Γ p q then why c D Γ a b else [s!"REQ\n  {showE p}\n  {showE q}"]
  | .any as, .any bs => if as.length != bs.length then [s!"ANY len {as.length} {bs.length}"]
      else (as.zip bs).flatMap fun (a, b) => why c D Γ a b
  | .oneOf x d a, .oneOf y d' b => if eqE c D Γ d d' then why c D (.both x y :: Γ) a b
      else [s!"ONEOF\n  {showE d}\n  {showE d'}"]
  | _, _ => ["SHAPE"]
def main (args : List String) : IO Unit := do
  let [graphs, spec, model, ir] := args | return
  let g ← Pipeline.Surface.Tr.graphOf graphs spec
  let P ← match Lean.Json.parse (← IO.FS.readFile ir) >>= SpockIR.decodeProgram with
    | .ok p => pure p | .error e => throw (IO.userError e)
  let .ok r := (Pipeline.Surface.Tr.Frontend.tr g).meaning model | IO.println "tr"
  let some c := (SpockIR.Ctx.load P).toOption | return
  let some C := mkCx c | return
  let some L := liftModel C liftFuel | IO.println "refused"
  for s in why L.cfg stateVars [] L.next r.model.next do IO.println s
  for s in why L.cfg [] [] L.init r.model.init do IO.println s
  for (a, b) in L.invs.zip r.model.invs do
    if !eqE L.cfg stateVars [] a b then IO.println s!"INV\n  {showE a}\n  {showE b}"
