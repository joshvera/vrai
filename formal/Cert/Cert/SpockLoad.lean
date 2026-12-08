import Cert.Spock
import Cert.Cli

/-! Loading a certificate that `spock check --certificate` wrote (F0014): the `World` built
from its program and the `File` aligned with that World's enumeration order. Shared by
`spockcert` and `spockworld`. -/

open Lean (Json)
open SpockIR SpockCert

structure Loaded where
  w : World
  F : File
  total : Bool

def load (path : String) : IO Loaded := do
  let doc ← readJson path
  let pj ← liftD "program" (field doc "program")
  let cj ← liftD "certificate" (field doc "certificate")
  let version ← liftD "version" (do nat (← field cj "version"))
  unless version == 3 do throw (IO.userError s!"certificate version {version}; this checker reads version 3")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgram pj k)
  -- The certificate's nodes.
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (decodeVal n)
  -- Version 3: each node's representative is its image under `f`, and each edge's segment
  -- the two images; the checker computes them, and `check` tests them like any other.
  let rep := st.map w.f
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
  let ejs := (← liftD "edges" (do arr (← field cj "edges"))).toArray
  let mut tgt := #[]
  let mut seg := #[]
  let mut wit := #[]
  for n in [0:size] do
    let es ← liftD "edges" (do arr (ejs.getD n Json.null))
    let mut edges : Array Nat := #[]
    for e in es do
      edges := edges.push (← liftD "to" (nat e))
    let succs := w.succL (st.getD n default)
    let row := succs.toArray.map fun s' => edges.find? fun to => st.getD to default == s'
    let targets := row.map fun r => r.getD size
    tgt := tgt.push targets
    seg := seg.push (targets.map fun t => [rep.getD n default, rep.getD t default])
    wit := wit.push (targets.map fun _ => w.spec.map fun _ => 0)
  let F : File := { st, rep, ini, tgt, seg, wit, q, levels, depth }
  return { w, F, total := true }
