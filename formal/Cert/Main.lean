import Cert.Spock
import Cert.SpockSym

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
  let cj ← liftD "certificate" (field doc "certificate")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgram pj k)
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
  let mut fileInst : Array (Nat × List Val × Array Bool × Array (List (Nat × Option Nat))) := #[]
  for fj in fjs do
    let idx ← liftD "fairness index" (do nat (← field fj "fairness"))
    let bs ← liftD "binders" (do (← arr (← field fj "binders")).mapM decodeVal)
    let q ← liftD "q" (do (← arr (← field fj "q")).mapM bool)
    let lv ← liftD "levels" (do (← arr (← field fj "levels")).mapM fun l => do
      (← arr l).mapM fun p => do
        let xs ← arr p
        let h ← at_ xs 1
        let helper ← if h.isNull then pure none else some <$> nat h
        return (← nat (← at_ xs 0), helper))
    fileInst := fileInst.push (idx, bs, q.toArray, lv.toArray)
  let match_ := w.spec.map fun i =>
    findIdx fileInst fun (idx, bs, _) => idx == i.fairness && decide (bs = i.binders)
  let pick := match_.map fun m => m.bind (fileInst[·]?)
  let q := pick.map fun p => (p.map (·.2.2.1)).getD #[]
  let levels := pick.map fun p => (p.map (·.2.2.2)).getD #[]
  let depth ← liftD "depth" (do nat (← field cj "depth"))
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
  let F : File := { st, rep, ini, tgt, seg, wit, q, levels, depth }
  let total := w.total F
  return { w, F, total }


/-- A symmetric certificate (F0015 §4): nodes are representatives; `group` lists the
    renamings besides the identity, `inits` pairs `[node, g]`, and each edge carries `pi`.
    Aligned with the World by renaming: an initial state `s` matches `[n, g]` when
    `g • st n = s`, and a successor `s'` of node `n` matches an edge when `pi • s' = st to`. -/
def loadQ (path : String) : IO (World × QFile) := do
  let doc ← readJson path
  let pj ← liftD "program" (field doc "program")
  let cj ← liftD "certificate" (field doc "certificate")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgramQ pj k)
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (do decodeVal (← field n "state"))
  let rep ← nodes.toArray.mapM fun n => liftD "rep" (do decodeVal (← field n "rep"))
  let size := st.size
  let grp : Array Renaming ← liftD "group" (do
    (← arr (← field cj "group")).toArray.mapM fun g => do
      (← arr g).mapM fun p => do
        let xs ← arr p
        return (← nat (← at_ xs 0), ← nats (← at_ xs 1)))
  let renOf (g : Nat) : Renaming := if g = 0 then [] else grp.getD (g - 1) []
  let pairs ← liftD "inits" (do (← arr (← field cj "inits")).mapM fun p => do
    let xs ← arr p
    return (← nat (← at_ xs 0), ← nat (← at_ xs 1)))
  let iniPick := w.initsL.toArray.map fun s =>
    pairs.find? fun (n, g) => decide (Val.rename (renOf g) (st.getD n default) = s)
  let ini := iniPick.map fun p => (p.map (·.1)).getD size
  let ig := iniPick.map fun p => (p.map (·.2)).getD 0
  let ejs ← liftD "edges" (do arr (← field cj "edges"))
  let mut tgt := #[]
  let mut seg := #[]
  let mut pi := #[]
  for n in [0:size] do
    let es ← liftD "edges" (do arr (ejs.getD n Json.null))
    let mut edges : Array (Nat × List Val × Nat) := #[]
    for e in es do
      let to ← liftD "to" (do nat (← field e "to"))
      let sg ← liftD "seg" (do (← arr (← field e "seg")).mapM decodeVal)
      let g ← liftD "pi" (do nat (← field e "pi"))
      edges := edges.push (to, sg, g)
    let succs := w.succL (st.getD n default)
    let row := succs.toArray.map fun s' =>
      edges.find? fun (to, _, g) => decide (Val.rename (renOf g) s' = st.getD to default)
    tgt := tgt.push (row.map fun r => (r.map (·.1)).getD size)
    seg := seg.push (row.map fun r => (r.map (·.2.1)).getD [])
    pi := pi.push (row.map fun r => (r.map (·.2.2)).getD 0)
  let depth ← liftD "depth" (do nat (← field cj "depth"))
  let base : File := { st, rep, ini, tgt, seg, wit := #[], q := #[], levels := #[], depth }
  let F : QFile := { toFile := base, grp := grp, ig := ig, pi := pi }
  return (w, F)

/-- `spockcert [--ir IR.json] FILE...`. With `--ir`, each file's embedded program must equal
    the given IR (as JSON), which binds a pass to an IR made from the source independently
    (`spock check --ir-json`). -/
def main (args : List String) : IO UInt32 := do
  let (ir, files) ← match args with
    | "--ir" :: p :: rest => pure (some (← readJson p), rest)
    | rest => pure (none, rest)
  let mut failed := 0
  for path in files do
    let t0 ← IO.monoMsNow
    try
      let doc ← readJson path
      let pj ← liftD "program" (field doc "program")
      let bound := match ir with
        | some j => j == pj
        | none => true
      let name := match (do
          let r ← at_ (← arr (← field (← field pj "model") "refinements"))
            (← nat (← field (← field doc "certificate") "refinement"))
          str (← field r "name")) with
        | .ok n => n
        | .error _ => "?"
      let symmetric := match field (← liftD "certificate" (field doc "certificate")) "group" with
        | .ok _ => true
        | .error _ => false
      if symmetric then
        let (w, F) ← loadQ path
        let t1 ← IO.monoMsNow
        let ok := certifyQ w F && bound
        let t2 ← IO.monoMsNow
        let verdict := if ok then (if ir.isSome then "pass" else "pass (unbound; give --ir)")
          else if !bound then "fail (the embedded program is not the given IR)"
          else if w.refused then "fail (constraints or a view)"
          else "fail"
        IO.println s!"{path}: {verdict}: {name}; symmetric: {F.st.size} representatives, {F.grp.size + 1} renamings, {(F.unfolded w).size} unfolded nodes; load {t1 - t0} ms, check {t2 - t1} ms"
        unless ok && ir.isSome do failed := failed + 1
        continue
      let l ← load path
      let t1 ← IO.monoMsNow
      let ok := certify l.w l.F && bound
      let t2 ← IO.monoMsNow
      let edges := l.F.tgt.foldl (fun n r => n + r.size) 0
      let verdict :=
        if ok then (if ir.isSome then "pass" else "pass (unbound: the embedded program, not checked against an IR made from the source; give --ir)")
        else if !bound then "fail (the embedded program is not the given IR)"
        else if !l.total then "fail (evaluator error)"
        else if l.w.refused then "fail (constraints, symmetry or a view)"
        else "fail"
      IO.println s!"{path}: {verdict}: {name}; ir fingerprint {hash pj.compress} (64-bit, not a digest); {l.F.st.size} nodes, {edges} edges, {l.w.spec.size} spec fairness instances, {l.w.helpers.size} helpers; load {t1 - t0} ms, check {t2 - t1} ms"
      unless ok && ir.isSome do failed := failed + 1
    catch e =>
      IO.println s!"{path}: error: {e}"
      failed := failed + 1
  return if failed == 0 then 0 else 1
