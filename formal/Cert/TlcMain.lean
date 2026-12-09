import Cert.Explicit
import Cert.Cli

/-!
`tlccert [--world WORLD.json] FILE...`: checks certificates for refinements that TLC found
(F0016). Each file holds a `world` (the graphs TLC dumped, the mapping and the fairness
instances, written by `tlc/dump.py`) and a `certificate` in the version-2 layout that
`spockcert` reads, with graph nodes for states (written by `tlc/emit.py`). The loader builds
the `World` from the world alone, aligns the certificate with the World's enumeration order
(`File`), and runs `certify`. A pass instantiates `certify_sound` and `certify_nonvacuous`:
the concrete graph has an initial node and its fairness is machine closed. With `--world`, the file's
world must equal the given one (as JSON), which binds a pass to a dump made independently of
the certificate.
-/

open Lean (Json)
open SpockIR TlcCert

def decodeGraph (j : Json) : D EGraph := do
  let init ← nats (← field j "init")
  let succ ← (← arr (← field j "succ")).mapM fun row => do
    (← arr row).mapM fun e => do
      let xs ← arr e
      return (← nat (← at_ xs 0), ← nat (← at_ xs 1))
  return { init := init.toArray, succ := (succ.map List.toArray).toArray }

def decodeInsts (j : Json) : D (Array Inst) := do
  let xs ← (← arr j).mapM fun i => do
    return { labels := ← nats (← field i "labels"), strong := ← bool (← field i "strong") }
  return xs.toArray

/-- The World of a dump. -/
def decodeWorld (j : Json) : D World := do
  return {
    c := ← decodeGraph (← field j "concrete")
    a := ← decodeGraph (← field j "abstract")
    map := (← nats (← field j "map")).toArray
    spec := ← decodeInsts (← field j "spec")
    helpers := ← decodeInsts (← field j "helpers") }

def load (w : World) (cj : Json) : IO File := do
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (do nat (← field n "state"))
  let rep ← nodes.toArray.mapM fun n => liftD "rep" (do nat (← field n "rep"))
  let size := st.size
  let initN ← liftD "init" (do nats (← field cj "init"))
  let ini := w.c.init.map fun s => (initN.find? fun n => st.getD n 0 == s).getD size
  -- Spec instances: the file's, matched to the World's by index.
  let fjs ← liftD "fairness" (do arr (← field cj "fairness"))
  let mut fileInst : Array (Nat × Array Bool × Array (List (Nat × Option Nat))) := #[]
  for fj in fjs do
    let idx ← liftD "fairness index" (do nat (← field fj "fairness"))
    let q ← liftD "q" (do (← arr (← field fj "q")).mapM bool)
    let lv ← liftD "levels" (do (← arr (← field fj "levels")).mapM fun l => do
      (← arr l).mapM fun p => do
        let xs ← arr p
        let h ← at_ xs 1
        let helper ← if h.isNull then pure none else some <$> nat h
        return (← nat (← at_ xs 0), helper))
    fileInst := fileInst.push (idx, q.toArray, lv.toArray)
  let match_ := (Array.range w.spec.size).map fun i => findIdx fileInst fun (idx, _) => idx == i
  let pick := match_.map fun m => m.bind (fileInst[·]?)
  let q := pick.map fun p => (p.map (·.2.1)).getD #[]
  let levels := pick.map fun p => (p.map (·.2.2)).getD #[]
  let depth ← liftD "depth" (do nat (← field cj "depth"))
  -- Edges: for each node, the oracle's successors in its order, matched by target state.
  let ejs := (← liftD "edges" (do arr (← field cj "edges"))).toArray
  let mut tgt := #[]
  let mut seg := #[]
  let mut wit := #[]
  for n in [0:size] do
    let es ← liftD "edges" (do arr (ejs.getD n Json.null))
    let mut edges : Array (Nat × List Nat × Array Nat) := #[]
    for e in es do
      let to ← liftD "to" (do nat (← field e "to"))
      let sg ← liftD "seg" (do nats (← field e "seg"))
      let wt ← liftD "wit" (do nats (← field e "wit"))
      let wt := match_.map fun m => m.bind (wt.toArray[·]?) |>.getD 0
      edges := edges.push (to, sg, wt)
    let row := (w.c.next (st.getD n 0)).toArray.map fun s' =>
      edges.find? fun (to, _, _) => st.getD to 0 == s'
    tgt := tgt.push (row.map fun r => (r.map (·.1)).getD size)
    seg := seg.push (row.map fun r => (r.map (·.2.1)).getD [])
    wit := wit.push (row.map fun r => (r.map (·.2.2)).getD #[])
  return { st, rep, ini, tgt, seg, wit, q, levels, depth }

def main (args : List String) : IO UInt32 := do
  let (given, files) ← match args with
    | "--world" :: p :: rest => pure (some (← readJson p), rest)
    | rest => pure (none, rest)
  let mut failed := 0
  for path in files do
    let t0 ← IO.monoMsNow
    try
      let doc ← readJson path
      let wj ← liftD "world" (field doc "world")
      let cj ← liftD "certificate" (field doc "certificate")
      let bound := match given with
        | some j => j == wj
        | none => true
      let name := (do str (← field wj "name")).toOption.getD "?"
      let w ← liftD "world" (decodeWorld wj)
      let F ← load w cj
      let t1 ← IO.monoMsNow
      let ok := certify w F && bound
      let t2 ← IO.monoMsNow
      -- Why a failed check failed, as in `spockcert`: on a certificate whose `LiveOracle`
      -- check passes, a failed machine-closure test with a passing reachability test is a
      -- finite path of the concrete graph with no fair extension (`certify_not_closed`).
      let noFairPath := !ok && w.oracle.check (F.lcert w) &&
        !(w.oracle.fgraph (F.lcert w)).mcB w.oracle.sf (List.finRange _)
      let notClosed := noFairPath && w.oracle.reachable (F.lcert w)
      let edges := F.tgt.foldl (fun n r => n + r.size) 0
      let verdict :=
        if ok then (if given.isSome then "pass" else "pass (unbound: give --world)")
        else if !bound then "fail (the file's world is not the given one)"
        else if w.c.init.isEmpty then "fail (the concrete graph has no initial node)"
        else if notClosed then "fail (the concrete fairness is not machine closed: a finite path of the concrete graph has no fair continuation)"
        else if noFairPath then "fail (a certificate node has no fair continuation; the reachability test did not reach every node from the initial nodes, so the node is not shown to be a node of the concrete graph)"
        else "fail"
      IO.println s!"{path}: {verdict}: {name}; {F.st.size} nodes, {edges} edges, {w.a.succ.size} abstract nodes, {w.spec.size} spec fairness instances, {w.helpers.size} helpers; load {t1 - t0} ms, check {t2 - t1} ms"
      unless ok && given.isSome do failed := failed + 1
    catch e =>
      IO.println s!"{path}: error: {e}"
      failed := failed + 1
  return if failed == 0 then 0 else 1
