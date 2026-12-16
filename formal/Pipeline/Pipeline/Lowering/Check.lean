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

/-- The recursion bound of the proved lift. -/
def liftFuel : Nat := 4096

/-- The first part of the program the proved lift refuses. -/
def refusedPart (C : Cx) : String :=
  let m := C.c.prog.model
  let sty := stateTy C.c.prog
  let act (a : SpockIR.ActionId) (sc : Scope) : Bool :=
    match C.c.prog.actions[a]? with
    | some x => (liftS C liftFuel 0 x.locals sc [] .ret sty x.body).isSome
    | none => false
  if (tyOkT C liftFuel sty (.var selfVar)).isNone then "declared types"
  else if !act m.init [] then "init"
  else if !act m.next [(0, selfVar, sty)] then "next"
  else
    let fnName (g : SpockIR.FnId) := (C.c.prog.fns[g]?.map (·.name)).getD "?"
    let groups : List (String × Scope × List SpockIR.FnId) :=
      [("invariant", stateScope sty, m.invariants), ("assumption", [], m.assumptions),
       ("constraint", stateScope sty, m.constraints),
       ("step constraint", stepScope sty, m.stepConstraints),
       ("step property", stepScope sty, C.c.prog.ownStepProps),
       ("terminal", stateScope sty, m.terminal.toList)]
    match groups.findSome? (fun (k, sc, gs) =>
        (gs.find? (fun g => (liftFnP C liftFuel sc g).isNone)).map (k, ·)) with
    | some (k, g) => s!"{k} {fnName g}"
    | none => "frame"

/-- **The check**: the lifted program is equivalent to `E`. -/
def checkLowering (c : SpockIR.Ctx) (E : Model) : Bool :=
  match mkCx c with
  | some C => match liftModel C liftFuel with
    | some L => modelEq L E
    | none => false
  | none => false

/-- **End to end (F0020, L6)**: when the check passes and the IR program holds in the IR's
semantics, `E` holds: its verdict `SafeC`, which is `Safe` when `E` is plain
(`safeC_iff_safe`). -/
theorem checkLowering_sound {c : SpockIR.Ctx} {E : Model} (h : checkLowering c E = true)
    (hS : IRSafe c) : SafeC E := by
  unfold checkLowering at h
  split at h
  · next C hC =>
    have hc : C.c = c ∧ C.recs = [] := by
      unfold mkCx at hC; split at hC <;> cases hC; exact ⟨rfl, rfl⟩
    obtain ⟨hc, hr⟩ := hc
    subst hc
    split at h
    · next L hL =>
      exact (safeC_iff h).1 (lifted_safe hr hL hS)
    · cases h
  · cases h

/-- A part compared by `eqE`; the spike's normaliser says whether more would do. -/
def eqPartE (c : TypedTLA.Cfg) (D : List TypedTLA.Var) (name : String) (l e : TypedTLA.Expr) : Part :=
  if eqE c D [] l e then { name, ok := true }
  else let p := partE name l e
    { name, ok := false, diff := if p.ok then "normalisation" else p.diff }

def aeqPartA (c : TypedTLA.Cfg) (D : List TypedTLA.Var) (name : String) (l e : TypedTLA.Action) : Part :=
  if Alias.aeqRight c D l e then { name, ok := true }
  else let p := partA name l e
    { name, ok := false, diff := if p.ok then "normalisation" else p.diff }

def eqPartL (c : TypedTLA.Cfg) (D : List TypedTLA.Var) (name : String) (ls es : List TypedTLA.Expr) : List Part :=
  if ls.length != es.length then
    [{ name, ok := false, diff := s!"{ls.length} lifted, {es.length} elaborated" }]
  else (ls.zip es).zipIdx.map fun ((a, b), i) => eqPartE c D s!"{name}[{i}]" a b

/-- The proved lift's parts against a front end's model. -/
def provedParts (P : SpockIR.Program) (r : Pipeline.Surface.Meaning) :
    Except String (List Part) := do
  let c ← match SpockIR.Ctx.load P with
    | .ok c => pure c
    | .error e => throw s!"constants: {e.msg}"
  let some C := mkCx c | throw "constants out of their types"
  let some L := liftModel C liftFuel | throw (refusedPart C)
  let E := r.model
  let c := L.cfg
  let cfg : Part := { name := "cfg", ok := decide (L.cfg = E.cfg), diff := "evaluation mode" }
  let terminal : Part := { name := "terminal", ok := eqOpt c stateVars L.terminal E.terminal,
                           diff := "terminal predicate" }
  let deadlock : Part := { name := "deadlock", ok := L.deadlock == E.deadlock,
                           diff := s!"{L.deadlock} vs {E.deadlock}" }
  let invs := eqPartL c stateVars "invs" L.invs E.invs
  return [cfg] ++ eqPartL c [] "assumes" L.assumes E.assumes ++
    [aeqPartA c [] "init" L.init E.init, aeqPartA c stateVars "next" L.next E.next] ++ invs ++
    eqPartL c stateVars "constraints" L.constraints E.constraints ++
    eqPartL c stepVars "stepConstraints" L.stepConstraints E.stepConstraints ++
    eqPartL c stepVars "stepProps" L.stepProps E.stepProps ++ [terminal, deadlock]

end Pipeline.Lowering
