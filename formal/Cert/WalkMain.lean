import Cert.Spock
import SpockIR.Walks

/-!
`spockwalk IR WALKS OUT`: `spockir walks` (the model's initial states, successors and
invariants at every state of the engine's walks), and with them what a certificate reads at
those states, for every refinement the model declares, computed by the definitions
`certify_sound` is about (`World`): which successors `succL` keeps (`succl`: the self-loops
removed), the image under the mapping (`callFn` on `map`), whether
an initial state's image is one of the spec's initial states (`absInits`) and whether each
step's images are a step of the spec or equal (`absSucc`), the fairness instances of the
spec and of the model (`instancesAll`) with their strong flags, and per instance its
enabledness by full enumeration (`enabledB`), which steps take it (`angleB`) and its view.
`ci/walkdiff.py` compares each with what the engine evaluated (`tools/spock/walk_dump.rs`).

Errors are written as errors: where `World` reads one as "no step" or `default`, the line
says so (`total`), so that the comparison is of what the evaluator answered.
-/

open Lean (Json toJson)
open SpockIR SpockCert

def instJson (i : Inst) : Json := Json.mkObj [
  ("fairness", jnat i.fairness), ("strong", toJson i.strong),
  ("binders", jarr (i.binders.map encodeVal)), ("args", jarr (i.args.map encodeVal))]

def valJson (r : M Val) : Json := orErr r encodeVal

/-- How many values an evaluation gave, or its error. -/
def countJson (r : M (List Val)) : Json := orErr r fun ys => jnat ys.length

/-- One instance at `x` (a model state for a helper, an image for a spec instance), and on
the steps from `x` to each of `ys`: the instance's own steps at `x` (how many, or the error
`World.stepsOf` reads as none), `World.enabledB`, `World.angleB` to each of `ys`, and the
view of `x`. -/
def instAt (w : World) (i : Inst) (x : Val) (ys : List Val) : Json × List Val :=
  let view := i.changes.map fun ch => callFn w.c ch [x]
  (Json.mkObj [
    ("steps", countJson (runAction w.c maxDepth i.action (x :: i.args))),
    ("total", toJson (w.instOK i x)),
    ("enabled", toJson (w.enabledB i x)),
    ("taken", jarr (ys.map fun y => toJson (w.angleB i x y))),
    ("view", match view with | some v => valJson v | none => Json.null)],
   match view with | some (.ok v) => [v] | _ => [])

/-- A refinement at the model state `s` with successors `ys`: the image (`callFn` on the
mapping, the error kept), whether the image is one of the spec's initial states, the spec's
steps at the image (how many, or the error), per successor whether the two images are a
step of the spec or equal, and each spec instance at the image. -/
def refAt (w : World) (s : Val) (ys : List Val) : Json × List Val :=
  let img := callFn w.c w.map [s]
  let fs := w.f s
  let fys := ys.map w.f
  let insts := w.spec.toList.map fun i => instAt w i fs fys
  (Json.mkObj [
    ("image", valJson img),
    ("init", toJson (memB fs w.absInits)),
    ("abs_init", countJson (runAction w.c maxDepth w.init [])),
    ("abs_next", countJson (runAction w.c maxDepth w.next [fs])),
    ("step", jarr (fys.map fun fy => toJson (memB fy (w.absSucc fs) || decide (fy = fs)))),
    ("insts", jarr (insts.map (·.1)))],
   (match img with | .ok v => [v] | .error _ => []) ++ insts.flatMap (·.2))

/-- The scrambled state `s'` against `s`: the image and each instance's enabledness. -/
def refScrambled (w : World) (s s' : Val) : Json :=
  let same := match callFn w.c w.map [s], callFn w.c w.map [s'] with
    | .ok a, .ok b => a.same b.norm
    | .error _, .error _ => true
    | _, _ => false
  Json.mkObj [("image", toJson same),
    ("enabled", toJson (w.spec.all fun i => w.enabledB i (w.f s) == w.enabledB i (w.f s')))]

def probe (prog : Program) (_ : Ctx) : WalkProbe :=
  let worlds := (List.range prog.model.refinements.length).map (World.ofIR prog)
  -- The model's own instances do not depend on the refinement; without one, they are read
  -- from a World with no spec.
  let helpers : Except String (Array Inst) := do
    let c ← (Ctx.load prog).mapError (fun e => e.msg)
    instancesAll c prog.model.fair
  let hw : Option World := match Ctx.load prog, helpers with
    | .ok c, .ok hs => some { c, map := 0, init := 0, next := 0, spec := #[], helpers := hs,
                              refused := false }
    | _, _ => none
  let instsJson (r : Except String (Array Inst)) : Json := match r with
    | .ok is => jarr (is.toList.map instJson)
    | .error e => Json.mkObj [("error", Json.str e)]
  { head := [
      ("spec", jarr (worlds.map fun w => instsJson (w.map (·.spec)))),
      ("helpers", instsJson helpers)]
    atState := fun s ys =>
      let refs := worlds.map fun
        | .ok w => refAt w s ys
        | .error e => (Json.mkObj [("error", Json.str e)], [])
      let hs := match hw with
        | some w => w.helpers.toList.map fun i => instAt w i s ys
        | none => []
      -- `World.succL`'s filter, by `DecidableEq Val`: the positions it keeps.
      let kept := ys.zipIdx.filterMap fun (y, i) => if y ≠ s then some i else none
      ([("succl", jnats kept), ("refs", jarr (refs.map (·.1))), ("helpers", jarr (hs.map (·.1)))],
       refs.flatMap (·.2) ++ hs.flatMap (·.2))
    scrambled := fun s s' =>
      [("refs", jarr (worlds.map fun
        | .ok w => refScrambled w s s'
        | .error _ => Json.null))] }

def main (args : List String) : IO UInt32 := do
  match args with
  | [ir, ws, out] => walks ir ws out probe
  | _ =>
    IO.eprintln "usage: spockwalk IR WALKS OUT"
    return 2
