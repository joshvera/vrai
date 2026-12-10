import Pipeline.Lowering.Verdict
import Pipeline.Lowering.Compare

/-!
# The proved lift against `elabModel` (F0020)

`provedParts` lifts a program with the proved lift (`liftModel`) and compares each part with
`elabModel`'s, through the spike's normaliser for now. A refusal names the first part the
proved lift does not cover.
-/

namespace Pipeline.Lowering

open Spike (Part partE partA partL)

/-- The type of the state: the type expression naming the state's definition. -/
def stateTy (P : SpockIR.Program) : SpockIR.TyId :=
  (P.tys.toList.findIdx? fun t => match t with
    | .defn d => d == P.state
    | _ => false).getD 0

/-- The recursion bound of the proved lift. -/
def liftFuel : Nat := 4096

/-- The first part of the program the proved lift refuses. -/
def refusedPart (C : Cx) (sty : SpockIR.TyId) : String :=
  let m := C.c.prog.model
  let act (a : SpockIR.ActionId) (sc : Scope) : Bool :=
    match C.c.prog.actions[a]? with
    | some x => (liftS C liftFuel 0 x.locals sc [] .ret sty x.body).isSome
    | none => false
  if !act m.init [] then "init"
  else if !act m.next [(0, selfVar, sty)] then "next"
  else match m.invariants.find? (fun g => (liftFnP C liftFuel [(0, selfVar, sty)] g).isNone) with
    | some g => s!"invariant {(C.c.prog.fns[g]?.map (·.name)).getD "?"}"
    | none => match m.assumptions.find? (fun g => (liftFnP C liftFuel [] g).isNone) with
      | some g => s!"assumption {(C.c.prog.fns[g]?.map (·.name)).getD "?"}"
      | none => "frame"

/-- The proved lift's parts against `elabModel`'s. -/
def provedParts (P : SpockIR.Program) (r : Pipeline.Surface.Elabd) :
    Except String (List Part) := do
  let c ← match SpockIR.Ctx.load P with
    | .ok c => pure c
    | .error e => throw s!"constants: {e.msg}"
  let some C := mkCx c | throw "constants out of their types"
  let sty := stateTy P
  let some L := liftModel C sty liftFuel | throw (refusedPart C sty)
  let E := r.model
  let typed := r.invNames.head? == some Pipeline.Surface.typesName
  let elabInvs := if typed then E.invs.drop 1 else E.invs
  let plain : Part := { name := "plain", ok := E.plain,
                        diff := "constraints, step properties or terminal" }
  let deadlock : Part := { name := "deadlock", ok := L.deadlock == E.deadlock,
                           diff := s!"{L.deadlock} vs {E.deadlock}" }
  return partL "assumes" L.assumes E.assumes ++ [partA "init" L.init E.init,
    partA "next" L.next E.next] ++ partL "invs" L.invs elabInvs ++ [plain, deadlock]

end Pipeline.Lowering
