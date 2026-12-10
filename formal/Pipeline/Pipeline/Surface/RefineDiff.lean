import Cert.Spock
import Pipeline.Surface.Diff

/-!
# The pointwise diff of a refinement: `elabRefine` against spock's own IR

`elabRefine` is a definition, tested as `elabModel` is. spock's IR of a model carries each
refinement: the mapping, the spec's `init` and `next`, and the spec's fairness; and the model's
fairness. `SpockCert.World.ofIR` reads them (the fairness as instances, one per combination
of a condition's binders, in the evaluator's order).

Once per refinement: the spec's initial states, and for the model and for the spec the number
of fairness conditions and which are strong. At each reachable state `x` of the IR, with
`back x` the state in `elabModel`'s layout:

* **mapping**: `back` of the IR's image of `x` is the value of the mapping expression;
* **spec step**: from that image, the two sides' successors by the spec's `next` agree;
* **fairness**: each fairness action of the model at `x`, and of the spec at the image, has
  the same successors on both sides.

A fairness condition with a view (`changes`) is refused: `Refines` counts every state change.
-/

namespace Pipeline.Surface

open TypedTLA (Val)
open SpockIR (runAction maxDepth)

/-- Compare a list of the IR's values with a list of Typed TLA's, as sets. -/
def Tally.sets (t : Tally) (p : SpockIR.Program) (what : String) (ir : SpockIR.M (List IVal))
    (tt : List Val × Bool) (place : Val → Except String Val := pure) : Tally :=
  match ir with
  | .error (.undefined m) => if tt.2 then t.ok else t.bad s!"{what}: spock errs ({m}), elab does not"
  | .error _ => t.unknown
  | .ok xs =>
    if tt.2 then t.bad s!"{what}: elab errs, spock does not" else
    match xs.mapM (fun x => back p x >>= place) with
    | .error e => t.bad s!"{what}: {e}"
    | .ok ys =>
      if sameSet ys tt.1 then t.ok
      else t.bad s!"{what}: spock has {(TypedTLA.canonSet ys).length} values, elab {(TypedTLA.canonSet tt.1).length}"

/-- The fairness conditions of one side at a state: the IR's instances from `x`, the elaborated
actions from `s`. -/
def Tally.fairs (t : Tally) (M : Model) (c : SpockIR.Ctx) (what : String) (insts : Array SpockCert.Inst)
    (fair : List Fair) (x : IVal) (s : Val) (place : Val → Except String Val := pure) : Tally :=
  (insts.toList.zip fair).zipIdx.foldl (fun t ((i, a), n) =>
    t.sets c.prog s!"{what} fairness {n}" (runAction c maxDepth i.action (x :: i.args))
      (M.evA (Model.env s) a.act) place) t

/-- The diff of refinement `k` of a model, over at most `maxStates` reachable states. -/
def refineDiff (file : File) (deps : List (String × File)) (name : String) (k : Nat)
    (prog : SpockIR.Program) (maxStates : Nat) (fx : Bool := false) : Except String Tally := do
  -- the effect form: the substituted model, on the paired state
  let (r, place) : Refined × (Val → Except String Val) ← if fx then do
      let r ← elabRefineFx file deps name k
      pure ({ model := r.model.subst, spec := r.spec, map := fxMap r.map },
            splitV r.carrier r.fields)
    else do pure (← elabRefine file deps name k, pure)
  let w ← SpockCert.World.ofIR prog k
  let c := w.c
  if (w.spec ++ w.helpers).any (·.changes.isSome) then throw "a fairness condition with a view"
  let mut t : Tally := {}
  for (what, insts, fair) in [("model", w.helpers, r.model.fairness), ("spec", w.spec, r.spec.fairness)] do
    t := if insts.toList.map (·.strong) == fair.map (·.strong) then t.ok
         else t.bad s!"{what} fairness: spock has {insts.size} conditions, elab {fair.length}, or they differ in strength"
  t := t.sets prog "spec init" (runAction c maxDepth w.init []) (r.spec.evA (fun _ => none) r.spec.init)
  let mut queue : Array IVal := #[]
  let mut seen : Std.TreeSet IVal SpockIR.Val.cmp := {}
  for x in (c.initStates.toOption.getD []) do
    if !seen.contains x then
      seen := seen.insert x; queue := queue.push x
  let mut n := 0
  while n < queue.size do
    if n ≥ maxStates then
      t := { t with truncated := true }
      break
    let x := queue[n]!
    n := n + 1
    let what := s!"state {n}"
    match back prog x >>= place with
    | .error e => t := t.bad s!"{what}: {e}"
    | .ok s =>
      t := t.fairs r.model c s!"{what} model" w.helpers r.model.fairness x s place
      match SpockCert.callFn c w.map [x], r.model.ev (Model.env s) r.map with
      | .ok u, .ok v =>
        match back prog u with
        | .error e => t := t.bad s!"{what} mapping: {e}"
        | .ok ub =>
          t := if Val.cmp ub v == .eq then t.ok else t.bad s!"{what} mapping: the images differ"
          t := t.sets prog s!"{what} spec step" (runAction c maxDepth w.next [u])
            (r.spec.evA (Model.env v) r.spec.next)
          t := t.fairs r.spec c s!"{what} spec" w.spec r.spec.fairness u v
      | .error (.undefined _), .err => t := t.ok
      | .error (.undefined m), .ok _ => t := t.bad s!"{what} mapping: spock errs ({m}), elab does not"
      | .error _, _ => t := t.unknown
      | .ok _, .err => t := t.bad s!"{what} mapping: elab errs, spock does not"
    for y in (c.successors x).toOption.getD [] do
      if !seen.contains y then
        seen := seen.insert y; queue := queue.push y
  return { t with states := n }

end Pipeline.Surface
