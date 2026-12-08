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


/-- A symmetric certificate (version 4, F0015 §4): nodes are orbit representatives; `group`
    lists the renamings besides the identity, `inits` pairs `[node, g]`, and `pis` gives each
    edge's renaming. Aligned with the World by renaming: an initial state `s` matches
    `[n, g]` when `g • st n = s`, and a successor `s'` of node `n` matches an edge when
    `pi • s' = st to`. As in version 3, `rep` and the segments are the images under `f`. -/
def loadQ (path : String) : IO (World × QFile) := do
  let doc ← readJson path
  let pj ← liftD "program" (field doc "program")
  let cj ← liftD "certificate" (field doc "certificate")
  let version ← liftD "version" (do nat (← field cj "version"))
  unless version == 4 do throw (IO.userError s!"symmetric certificate version {version}; this checker reads version 4")
  let k ← liftD "refinement" (do nat (← field cj "refinement"))
  let w ← liftD "world" (World.ofProgramQ pj k)
  let nodes ← liftD "nodes" (do arr (← field cj "nodes"))
  let st ← nodes.toArray.mapM fun n => liftD "state" (decodeVal n)
  let rep := st.map w.f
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
  let pjs ← liftD "pis" (do arr (← field cj "pis"))
  let mut tgt := #[]
  let mut seg := #[]
  let mut pi := #[]
  for n in [0:size] do
    let tos ← liftD "edges" (nats (ejs.getD n Json.null))
    let gs ← liftD "pis" (nats (pjs.getD n Json.null))
    let edges := tos.zip gs
    let succs := w.succL (st.getD n default)
    let row := succs.toArray.map fun s' =>
      (edges.find? fun (to, g) => decide (Val.rename (renOf g) s' = st.getD to default)).map
        fun (to, g) => (to, g, s')
    tgt := tgt.push (row.map fun r => (r.map (·.1)).getD size)
    seg := seg.push (row.map fun r => (r.map fun (_, _, s') => [rep.getD n default, w.f s']).getD [])
    pi := pi.push (row.map fun r => (r.map (·.2.1)).getD 0)
  let depth ← liftD "depth" (do nat (← field cj "depth"))
  let base : File := { st, rep, ini, tgt, seg, wit := #[], q := #[], levels := #[], depth }
  return (w, { toFile := base, grp := grp, ig := ig, pi := pi })

/-- `spockcert [--chunk j/k] [--ir IR.json] FILE...`. A certificate passes when `spockcert` passes
    it without `--chunk`, or with each of `--chunk 0/k` … `--chunk (k-1)/k` (`certifyChunk_all`). With `--ir`, each file's embedded program must equal
    the given IR (as JSON), which binds a pass to an IR made from the source independently
    (`spock check --ir-json`). -/
def main (args : List String) : IO UInt32 := do
  -- `--chunk j/k` checks chunk `j` of `k` (0 ≤ j < k); a malformed or out-of-range chunk is
  -- an error, never an empty (vacuously passing) check.
  let (chunk, args) ← match args with
    | "--chunk" :: jk :: rest => match (jk.splitOn "/").map String.toNat? with
      | [some j, some k] =>
        if j < k then pure (some (j, k), rest)
        else throw (IO.userError s!"--chunk {jk}: need j < k")
      | _ => throw (IO.userError s!"--chunk {jk}: expected j/k")
    | rest => pure (none, rest)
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
        if chunk.isSome then throw (IO.userError "--chunk isn't supported for symmetric certificates yet")
        let (w, F) ← loadQ path
        let t1 ← IO.monoMsNow
        let ok := certifyQ w F && bound
        let t2 ← IO.monoMsNow
        let verdict := if ok then (if ir.isSome then "pass" else "pass (unbound; give --ir)")
          else if !bound then "fail (the embedded program is not the given IR)"
          else if w.refused then "fail (constraints or a view)"
          else "fail"
        IO.println s!"{path}: {verdict}: {name}; symmetric: {F.st.size} representatives, {F.grp.size + 1} renamings, {F.st.size * (F.grp.size + 1)} unfolded nodes; load {t1 - t0} ms, check {t2 - t1} ms"
        unless ok && ir.isSome do failed := failed + 1
        continue
      let l ← load path
      let t1 ← IO.monoMsNow
      -- One chunk of `k` (`certifyChunk_all`: all `k` chunks pass exactly when `certify` does).
      let ok := (match chunk with
        | some (j, k) => certifyChunk l.w l.F k j
        | none => certify l.w l.F) && bound
      let t2 ← IO.monoMsNow
      let l := if ok then l else { l with total := l.w.total l.F }
      let edges := l.F.tgt.foldl (fun n r => n + r.size) 0
      let verdict :=
        let ofChunk := match chunk with
          | some (j, k) => s!" (chunk {j} of {k}; the certificate passes when all {k} do)"
          | none => ""
        if ok then (if ir.isSome then s!"pass{ofChunk}" else "pass (unbound: the embedded program, not checked against an IR made from the source; give --ir)")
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
