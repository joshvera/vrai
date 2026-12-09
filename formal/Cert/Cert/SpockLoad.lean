import Cert.Spock
import Cert.Bin
import Cert.SpockSym
import Cert.Cli

/-! Loading a certificate that `spock check --certificate` wrote (F0014, F0015): the `World`
built from its program and the `File` aligned with that World's enumeration order. Shared by
`spockcert` and `spockworld`. -/

open Lean (Json)
open SpockIR SpockCert

structure Loaded where
  w : World
  F : File
  total : Bool
  /-- The embedded program, and the certificate's fields but nodes and edges. -/
  pj : Json
  cj : Json

/-- A certificate file in either format: the program, the certificate's other fields, the
    nodes and the edges. A binary file (`Cert.Bin`) starts with `SPOCKCRT`; any other is JSON. -/
def readDoc (path : String) : IO (Json × Json × Array Val × Array (Array Nat)) := do
  let bytes ← IO.FS.readBinFile path
  if Bin.isBinary bytes then
    let d ← match Bin.read bytes with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"{path}: {e}")
    return (← liftD "program" (field d.head "program"), d.head, d.nodes, d.edges)
  let doc ← match String.fromUTF8? bytes with
    | some t => match Json.parse t with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"{path}: {e}")
    | none => throw (IO.userError s!"{path}: neither a binary certificate nor UTF-8 JSON")
  let pj ← liftD "program" (field doc "program")
  let cj ← liftD "certificate" (field doc "certificate")
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (decodeVal n)
  let ejs ← liftD "edges" (do arr (← field cj "edges"))
  let edges ← ejs.toArray.mapM fun e => liftD "edges" (do (← nats e).toArray |> pure)
  return (pj, cj, st, edges)

/-- With `chunk = some (j, k)`, the rows of `tgt`, `seg` and `wit` are computed only for the
    nodes `n % k = j`, unless a spec fairness instance `i % k = j` is in the chunk, or the
    chunk is chunk `0` and the model has a fairness condition: the graph check of the one and
    the machine-closure test, which runs in chunk `0` alone, read every row. The other rows are left empty: `checkNode` at a chunk node reads only
    its own row (`LiveOracle.checkNode_congr`, lifted to files by `certifyChunk_local`), so the chunk's verdict is the one it would
    reach with every row, and each process computes only its share of successors. -/
def load (path : String) (chunk : Option (Nat × Nat) := none) : IO Loaded := do
  let (pj, cj, st, ejs) ← readDoc path
  let version ← liftD "version" (do nat (← field cj "version"))
  unless version == 3 do throw (IO.userError s!"certificate version {version}; this checker reads version 3")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgram pj k)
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
  let mut tgt := #[]
  let mut seg := #[]
  let mut wit := #[]
  let mine : Nat → Bool := match chunk with
    | some (j, k) =>
      if (List.range w.spec.size).any (· % k == j) || (j == 0 && w.helpers.size != 0)
      then fun _ => true else fun n => n % k == j
    | none => fun _ => true
  for n in [0:size] do
    unless mine n do
      tgt := tgt.push #[]
      seg := seg.push #[]
      wit := wit.push #[]
      continue
    let edges := ejs.getD n #[]
    let succs := w.succL (st.getD n default)
    let row := succs.toArray.map fun s' => edges.find? fun to => st.getD to default == s'
    let targets := row.map fun r => r.getD size
    tgt := tgt.push targets
    seg := seg.push (targets.map fun t => [rep.getD n default, rep.getD t default])
    wit := wit.push (targets.map fun _ => w.spec.map fun _ => 0)
  let F : File := { st, rep, ini, tgt, seg, wit, q, levels, depth }
  return { w, F, total := true, pj, cj }


/-- A symmetric certificate (version 4, F0015 §4): nodes are orbit representatives; `group`
    lists the renamings besides the identity, `inits` pairs `[node, g]`, and `pis` gives each
    edge's renaming. Aligned with the World by renaming: an initial state `s` matches
    `[n, g]` when `g • st n = s`, and a successor `s'` of node `n` matches an edge when
    `pi • s' = st to`. As in version 3, `rep` and the segments are the images under `f`. -/
def loadQ (path : String) : IO (Json × Json × World × QFile) := do
  let (pj, cj, st, ejs) ← readDoc path
  let version ← liftD "version" (do nat (← field cj "version"))
  unless version == 4 do throw (IO.userError s!"symmetric certificate version {version}; this checker reads version 4")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgramQ pj k)
  let rep := st.map w.f
  let size := st.size
  let grp : Array SpockCert.Renaming ← liftD "group" (do
    (← arr (← field cj "group")).toArray.mapM fun g => do
      (← arr g).mapM fun p => do
        let xs ← arr p
        return (← nat (← at_ xs 0), ← nats (← at_ xs 1)))
  let renOf (g : Nat) : SpockCert.Renaming := if g = 0 then [] else grp.getD (g - 1) []
  let pairs ← liftD "inits" (do (← arr (← field cj "inits")).mapM fun p => do
    let xs ← arr p
    return (← nat (← at_ xs 0), ← nat (← at_ xs 1)))
  let iniPick := w.initsL.toArray.map fun s =>
    pairs.find? fun (n, g) => decide (rn (renOf g) (st.getD n default) = s)
  let ini := iniPick.map fun p => (p.map (·.1)).getD size
  let ig := iniPick.map fun p => (p.map (·.2)).getD 0
  let pjs := (← liftD "pis" (do arr (← field cj "pis"))).toArray
  let mut tgt := #[]
  let mut seg := #[]
  let mut pi := #[]
  for n in [0:size] do
    let tos := (ejs.getD n #[]).toList
    let gs ← liftD "pis" (nats (pjs.getD n Json.null))
    let edges := tos.zip gs
    let succs := w.succL (st.getD n default)
    let row := succs.toArray.map fun s' =>
      (edges.find? fun (to, g) => decide (rn (renOf g) s' = st.getD to default)).map
        fun (to, g) => (to, g, s')
    tgt := tgt.push (row.map fun r => (r.map (·.1)).getD size)
    seg := seg.push (row.map fun r => (r.map fun (_, _, s') => [rep.getD n default, w.f s']).getD [])
    pi := pi.push (row.map fun r => (r.map (·.2.1)).getD 0)
  let depth ← liftD "depth" (do nat (← field cj "depth"))
  let base : File := { st, rep, ini, tgt, seg, wit := #[], q := #[], levels := #[], depth }
  return (pj, cj, w, { toFile := base, grp := grp, ig := ig, pi := pi })

/-- Whether a certificate is symmetric (version 4). Binary certificates are version 3. -/
def isSymmetric (path : String) : IO Bool := do
  let (_, cj, _, _) ← readDoc path
  return (field cj "group").toOption.isSome
