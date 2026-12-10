import Pipeline.Lowering.Verdict
import Pipeline.Lowering.Compare
import Pipeline.Lowering.Transfer
import Pipeline.Constrained

/-!
# The proved lift against `elabModel` (F0020)

`checkLowering c E` lifts the program with the proved lift (`liftModel`) and compares the
lifted model with `E` (`modelEq`). `checkLowering_sound`: when it answers `true`, the IR
program's own verdict (`IRSafe`) gives `E`'s, so a model checker that is right about the IR
is right about `E`.

`provedParts` explains a `false`: the first part the lift refuses, or each part compared, and
whether the spike's normaliser would equate a part `modelEq` does not.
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

/-- **The check**: the lifted program is equivalent to `E`, and `E` is plain. -/
def checkLowering (c : SpockIR.Ctx) (E : Model) : Bool :=
  match mkCx c with
  | some C => match liftModel C (stateTy c.prog) liftFuel with
    | some L => modelEq L E && E.plain
    | none => false
  | none => false

/-- **End to end (F0020, L6)**: when the check passes and the IR program holds in the IR's
semantics, `E` holds, as `Safe` and as its full verdict `SafeC`. -/
theorem checkLowering_sound {c : SpockIR.Ctx} {E : Model} (h : checkLowering c E = true)
    (hS : IRSafe c) : Safe E ∧ SafeC E := by
  unfold checkLowering at h
  split at h
  · next C hC =>
    have hc : C.c = c := by
      unfold mkCx at hC; split at hC <;> cases hC; rfl
    subst hc
    split at h
    · next L hL =>
      simp only [Bool.and_eq_true] at h
      have hE := (safe_iff h.1).1 (lifted_safe hL hS)
      exact ⟨hE, (safeC_iff_safe h.2).2 hE⟩
    · cases h
  · cases h

/-- A part compared by `eqE`; the spike's normaliser says whether more would do. -/
def eqPartE (c : TypedTLA.Cfg) (D : List TypedTLA.Var) (name : String) (l e : TypedTLA.Expr) : Part :=
  if eqE c D [] l e then { name, ok := true }
  else let p := partE name l e
    { name, ok := false, diff := if p.ok then "normalisation" else p.diff }

def aeqPartA (c : TypedTLA.Cfg) (D : List TypedTLA.Var) (name : String) (l e : TypedTLA.Action) : Part :=
  if aeqA c D [] l e then { name, ok := true }
  else let p := partA name l e
    { name, ok := false, diff := if p.ok then "normalisation" else p.diff }

def eqPartL (c : TypedTLA.Cfg) (D : List TypedTLA.Var) (name : String) (ls es : List TypedTLA.Expr) : List Part :=
  if ls.length != es.length then
    [{ name, ok := false, diff := s!"{ls.length} lifted, {es.length} elaborated" }]
  else (ls.zip es).zipIdx.map fun ((a, b), i) => eqPartE c D s!"{name}[{i}]" a b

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
  let c := L.cfg
  let typed := r.invNames.head? == some Pipeline.Surface.typesName
  let cfg : Part := { name := "cfg", ok := decide (L.cfg = E.cfg), diff := "evaluation mode" }
  let plain : Part := { name := "plain", ok := E.plain,
                        diff := "constraints, step properties or terminal" }
  let deadlock : Part := { name := "deadlock", ok := L.deadlock == E.deadlock,
                           diff := s!"{L.deadlock} vs {E.deadlock}" }
  let types : Part := { name := "types", ok := !typed, diff := "declared types" }
  let invs := eqPartL c stateVars "invs" L.invs (if typed then E.invs.drop 1 else E.invs)
  return [cfg] ++ eqPartL c [] "assumes" L.assumes E.assumes ++
    [aeqPartA c [] "init" L.init E.init, aeqPartA c stateVars "next" L.next E.next] ++ invs ++
    [plain, deadlock, types]

end Pipeline.Lowering
