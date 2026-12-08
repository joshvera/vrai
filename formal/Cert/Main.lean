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

/-- The position of the first element of `xs` satisfying `p`, or `none`. -/
def findIdx {α : Type} (xs : Array α) (p : α → Bool) : Option Nat :=
  (xs.zipIdx.find? fun (x, _) => p x).map (·.2)

/-- A Lean module stating that the kernel checks `F` against refinement `k` of `prog`, in
`parts` declarations (`certifyIR_of_parts`), each a share of the work the kernel holds. -/
def writeLean (out : System.FilePath) (prog : Program) (k : Nat) (F : File) (parts : Nat) :
    IO Unit := do
  let ns := (out.fileStem.getD "Cert").capitalize
  let w := Std.Format.defWidth
  let partThms := (List.range parts).map fun j =>
    s!"theorem part_{j} : certifyPartIR prog k file {parts} {j} = true := by decide +kernel"
  let cases := (List.range parts).map fun j => s!"    if h{j} : j = {j} then h{j} ▸ part_{j} else"
  let check := if parts ≤ 1 then
      ["theorem check : certifyIR prog k file = true := by decide +kernel"]
    else partThms ++ [
      "theorem check : certifyIR prog k file = true :=",
      s!"  certifyIR_of_parts (n := {parts}) (by decide) fun j hj =>"] ++ cases ++
      ["    absurd hj (by omega)"]
  IO.FS.writeFile out <| String.intercalate "\n" ([
    "import Cert.Spock",
    "/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by",
    "the kernel (`decide +kernel`). -/",
    "open SpockIR SpockCert",
    s!"namespace {ns}",
    s!"def prog : Program :=\n    {(Std.Format.nest 4 (repr prog)).pretty w}",
    s!"def k : Nat := {k}",
    s!"def file : File :=\n    {(Std.Format.nest 4 (repr F)).pretty w}"] ++ check ++ [
    "/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/",
    "theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check",
    s!"end {ns}", ""])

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
  let (ir, args) ← match args with
    | "--ir" :: p :: rest => pure (some (← readJson p), rest)
    | rest => pure (none, rest)
  -- `--lean OUT.lean`: also write the program and the certificate as Lean terms, with a
  -- theorem that the kernel checks (`certifyIR_sound`), in parts of 8 nodes: one
  -- certificate file only.
  let (leanOut, files) ← match args with
    | "--lean" :: p :: rest => pure (some p, rest)
    | rest => pure (none, rest)
  -- Nodes per kernel declaration in `--lean` output.
  let perPart := 8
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
      let l ← load path
      if let some out := leanOut then
        let prog ← liftD "program" (decodeProgram pj)
        let k ← liftD "refinement" (do nat (← field (← field doc "certificate") "refinement"))
        writeLean out prog k l.F ((l.F.st.size + perPart - 1) / perPart)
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
