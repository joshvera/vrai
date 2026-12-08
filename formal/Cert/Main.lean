import Cert.Spock

/-!
`spockcert FILE...`: checks certificates that `spock check --certificate` wrote (F0014).
For each file: decode the model's IR and build the `World` from it (the fairness instances
come from the IR, not from the certificate), align the certificate with the World's
enumeration order (`File`), and run `certify`. A pass instantiates `certify_sound`. The run
also reports whether every evaluator call the check depends on returned a value (`total`):
an error reads as "no successors" inside the specs, so a pass with `total = false` is
reported as a failure.
-/

open Lean (Json)
open SpockIR SpockCert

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

/-- The instances of one fairness condition (`spock_ir::Fairness` JSON): every combination
    of its binders, in the evaluator's domain order, with the action's arguments. -/
def instances (c : Ctx) (index : Nat) (j : Json) : IO (List Inst) := do
  let action ← liftD "fairness action" (do nat (← field j "action"))
  let args ← liftD "fairness args" (do decodeExprs (← field j "args"))
  let binders ← liftD "fairness binders" (do decodeBinders (← field j "binders"))
  let locals ← liftD "fairness locals" (do arr (← field j "locals"))
  let strong ← liftD "fairness strong" (do bool (← field j "strong"))
  let changes ← liftD "fairness changes" (natOpt j "changes")
  let combos ← liftE "fairness domains" <| combos c maxDepth (Env.new locals.length) binders
    fun env => do
      let vs ← args.mapM (eval c maxDepth env)
      let bs := binders.map fun (l, _) => env.getD l default
      return [Val.tuple [Val.tuple bs, Val.tuple vs]]
  combos.mapM fun
    | .tuple [.tuple bs, .tuple vs] =>
      pure { fairness := index, binders := bs, action, args := vs, changes, strong }
    | _ => throw (IO.userError "fairness instance")

def allInstances (c : Ctx) (j : Json) : IO (Array Inst) := do
  let fs ← liftD "fairness" (arr j)
  let mut out := #[]
  for (fj, k) in fs.zipIdx do
    out := out ++ (← instances c k fj).toArray
  return out

/-- The position of the first element of `xs` satisfying `p`, or `none`. -/
def findIdx {α : Type} (xs : Array α) (p : α → Bool) : Option Nat :=
  (xs.zipIdx.find? fun (x, _) => p x).map (·.2)

structure Loaded where
  w : World
  F : File
  total : Bool

def load (path : String) : IO Loaded := do
  let doc ← readJson path
  let pj ← liftD "program" (field doc "program")
  let prog ← liftD "program" (decodeProgram pj)
  let c ← liftE "constants" (Ctx.load prog)
  let cj ← liftD "certificate" (field doc "certificate")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let rj ← liftD "refinements" (do at_ (← arr (← field (← field pj "model") "refinements")) k)
  let w : World := {
    c
    map := ← liftD "map" (do nat (← field rj "map"))
    init := ← liftD "init" (do nat (← field rj "init"))
    next := ← liftD "next" (do nat (← field rj "next"))
    spec := ← allInstances c (← liftD "spec fairness" (field rj "fairness"))
    helpers := ← allInstances c prog.model.fairness }
  -- The certificate's nodes.
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (do decodeVal (← field n "state"))
  let rep ← nodes.toArray.mapM fun n => liftD "rep" (do decodeVal (← field n "rep"))
  let size := st.size
  let initN ← liftD "init" (do nats (← field cj "init"))
  let ini := w.initsL.toArray.map fun s =>
    ((initN.find? fun n => st.getD n default == s)).getD size
  -- Spec instances: the World's, matched to the file's by condition and binders.
  let fjs ← liftD "fairness" (do arr (← field cj "fairness"))
  let mut fileInst : Array (Nat × List Val × Array (List (Nat × Nat))) := #[]
  for fj in fjs do
    let idx ← liftD "fairness index" (do nat (← field fj "fairness"))
    let bs ← liftD "binders" (do (← arr (← field fj "binders")).mapM decodeVal)
    let lv ← liftD "levels" (do (← arr (← field fj "levels")).mapM fun l => do
      (← arr l).mapM fun p => do let xs ← arr p; return (← nat (← at_ xs 0), ← nat (← at_ xs 1)))
    fileInst := fileInst.push (idx, bs, lv.toArray)
  let match_ := w.spec.map fun i =>
    findIdx fileInst fun (idx, bs, _) => idx == i.fairness && decide (bs = i.binders)
  let levels := match_.map fun m => match m with
    | some j => (fileInst.getD j (0, [], #[])).2.2
    | none => #[]
  -- Edges: for each node, the oracle's successors in its order, matched by target state.
  let ejs ← liftD "edges" (do arr (← field cj "edges"))
  let mut tgt := #[]
  let mut seg := #[]
  let mut wit := #[]
  for n in [0:size] do
    let es ← liftD "edges" (do arr (ejs.getD n Json.null))
    let mut edges : Array (Nat × List Val × Array Nat) := #[]
    for e in es do
      let to ← liftD "to" (do nat (← field e "to"))
      let sg ← liftD "seg" (do (← arr (← field e "seg")).mapM decodeVal)
      let wt ← liftD "wit" (do nats (← field e "wit"))
      -- `wit` is indexed by the file's instances; reorder to the World's.
      let wt := match_.map fun m => m.bind (wt[·]?) |>.getD 0
      edges := edges.push (to, sg, wt)
    let succs := w.succL (st.getD n default)
    let row := succs.toArray.map fun s' =>
      (edges.find? fun (to, _, _) => st.getD to default == s')
    tgt := tgt.push (row.map fun r => (r.map (·.1)).getD size)
    seg := seg.push (row.map fun r => (r.map (·.2.1)).getD [])
    wit := wit.push (row.map fun r => (r.map (·.2.2)).getD #[])
  let F : File := { st, rep, ini, tgt, seg, wit, levels }
  -- Totality: the calls `certify` depends on, at every node, returned values.
  let total := okB c.initStates && okB (runAction c maxDepth w.init [] false) &&
    st.all fun s =>
      okB (c.successors s) && okB (callFn c w.map [s]) &&
      okB (runAction c maxDepth w.next [w.f s] false) &&
      w.spec.all (fun i => okB (runAction c maxDepth i.action (w.f s :: i.args) false)) &&
      w.helpers.all (fun i => okB (runAction c maxDepth i.action (s :: i.args) false))
  return { w, F, total }

def main (args : List String) : IO UInt32 := do
  let mut failed := 0
  for path in args do
    let t0 ← IO.monoMsNow
    try
      let l ← load path
      let t1 ← IO.monoMsNow
      let ok := certify l.w l.F
      let t2 ← IO.monoMsNow
      let edges := l.F.tgt.foldl (fun n r => n + r.size) 0
      let verdict := if ok && l.total then "pass" else if ok then "fail (evaluator error)" else "fail"
      IO.println s!"{path}: {verdict}: {l.F.st.size} nodes, {edges} edges, {l.w.spec.size} spec fairness instances, {l.w.helpers.size} helpers; load {t1 - t0} ms, check {t2 - t1} ms"
      unless ok && l.total do failed := failed + 1
    catch e =>
      IO.println s!"{path}: error: {e}"
      failed := failed + 1
  return if failed == 0 then 0 else 1
