import Cert.SpockLoad
import Cert.SubAction

/-!
`spockcert FILE...`: checks certificates that `spock check --certificate` wrote (F0014).
For each file: decode the model's IR and build the `World` from it (the fairness instances
come from the IR, not from the certificate), align the certificate with the World's
enumeration order (`File`), and run `certify`. A pass instantiates `certify_sound` and, the
model's fairness being machine closed, `certify_nonvacuous`. A failure of the machine-closure
test is reported as "not machine closed" only when the reachability test passes too
(`certify_not_closed`). The run
also reports whether every evaluator call the check depends on returned a value (`total`):
an error reads as "no successors" inside the specs, so a pass with `total = false` is
reported as a failure.
-/

open Lean (Json)
open SpockIR SpockCert

/-- More parts than this are checked one at a time (`Elab.async false`): Lean elaborates the
declarations of a file in parallel, and each part of a large certificate holds gigabytes. -/
def asyncParts : Nat := 8

/-- A Lean module stating that the kernel checks `F` against refinement `k` of `prog`, in
`parts` declarations, each a share of the work the kernel holds, and what fairness that
refinement carries (`shape`, as `fairShape` computes it). With `sub`, the model's helpers are
sub-actions of `next` at every node, and the parts are `certifySubPartIR`'s
(`certifyIR_of_subParts`): non-vacuity follows from a condition per node. Without, they are
`certifyPartIR`'s (`certifyIR_of_parts`), and part `0` runs the machine-closure test on the
whole graph. -/
def writeLean (out : System.FilePath) (prog : Program) (k : Nat) (label : String)
    (shape : List Bool × List Bool) (F : File) (parts : Nat) (sub : Bool) : IO Unit := do
  let ns := (out.fileStem.getD "Cert").capitalize
  let w := Std.Format.defWidth
  let (part, ofParts) := if sub then ("certifySubPartIR", "certifyIR_of_subParts")
    else ("certifyPartIR", "certifyIR_of_parts")
  let partThms := (List.range parts).map fun j =>
    s!"theorem part_{j} : {part} prog k file {parts} {j} = true := by decide +kernel"
  let cases := (List.range parts).map fun j => s!"    if h{j} : j = {j} then h{j} ▸ part_{j} else"
  let check := if parts ≤ 1 then
      ["theorem check : certifyIR prog k file = true := by decide +kernel"]
    else partThms ++ [
      "theorem check : certifyIR prog k file = true :=",
      s!"  {ofParts} (n := {parts}) (by decide) fun j hj =>"] ++ cases ++
      ["    absurd hj (by omega)"]
  let seq := if parts > asyncParts then
      ["-- One part at a time: in parallel, the parts' memory adds up.",
       "set_option Elab.async false"]
    else []
  IO.FS.writeFile out <| String.intercalate "\n" ([
    "import Cert.SubAction",
    "import Cert.FairShape",
    "/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by",
    s!"the kernel (`decide +kernel`). The certificate is for {label}. -/"] ++ seq ++ [
    "open SpockIR SpockCert",
    s!"namespace {ns}",
    s!"def prog : Program :=\n    {(Std.Format.nest 4 (repr prog)).pretty w}",
    s!"def k : Nat := {k}",
    s!"def file : File :=\n    {(Std.Format.nest 4 (repr F)).pretty w}"] ++ check ++ [
    "/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/",
    "theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check",
    "/-- The fairness `refines` is about: the strengths (`true` = strong) of the spec's fairness",
    "instances and of the model's helpers. Two empty lists make `refines` a safety theorem. -/",
    s!"theorem fairness : fairShape prog k = some {repr shape} := by decide +kernel",
    s!"end {ns}", ""])

/-- Which of the model's refinements a certificate names, for the verdict: its index in the
model's `refines` and that spec's name, "refinement 1 of 2 (peterson::main)". The index is
the certificate's own; `certify` reads the same field. -/
def refinementLabel (pj cj : Json) : String :=
  match (do
      let rs ← arr (← field (← field pj "model") "refinements")
      let k ← nat (← field cj "refinement")
      pure (k, rs.length, ← str (← field (← at_ rs k) "name"))) with
  | .ok (k, n, name) => s!"refinement {k} of {n} ({name})"
  | .error _ => "refinement ?"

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
      if ← isSymmetric path then
        if chunk.isSome || leanOut.isSome then
          throw (IO.userError "--chunk and --lean aren't supported for symmetric certificates yet")
        let (pj, cj, w, F) ← loadQ path
        let bound := match ir with
          | some j => j == pj
          | none => true
        let name := refinementLabel pj cj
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
      let l ← load path chunk
      let pj := l.pj
      let bound := match ir with
        | some j => j == pj
        | none => true
      let name := refinementLabel pj l.cj
      -- The kernel-checked form needs every row: written only without `--chunk`.
      if let some out := leanOut then
        if chunk.isSome then throw (IO.userError "--lean needs the whole certificate: drop --chunk")
        let prog ← liftD "program" (decodeProgram pj)
        let k ← liftD "refinement" (do nat (← field l.cj "refinement"))
        -- Whether non-vacuity can be checked per node (SubAction.lean).
        let sub := !l.w.oracle.inits.isEmpty && (List.range l.F.st.size).all (l.w.subAt l.F)
        writeLean out prog k name
          (l.w.spec.toList.map (·.strong), l.w.helpers.toList.map (·.strong)) l.F
          ((l.F.st.size + perPart - 1) / perPart) sub
      let t1 ← IO.monoMsNow
      -- One chunk of `k` (`certifyChunk_all`: all `k` chunks pass exactly when `certify` does).
      let ok := (match chunk with
        | some (j, k) => certifyChunk l.w l.F k j
        | none => certify l.w l.F) && bound
      let t2 ← IO.monoMsNow
      let l := if ok then l else { l with total := l.w.total l.F }
      -- Why a failed whole check failed. On a certificate whose `LiveOracle` check passes, a
      -- failed machine-closure test is a node with no fair path (`LGraph.mcB_iff`). When the
      -- reachability test passes too, it is a finite run of the model with no fair extension
      -- (`certify_not_closed`), and only then the verdict says "not machine closed". When it
      -- fails, some certificate node is unreachable in the certificate's graph
      -- (`certify_unreachable_node`), and the verdict says that instead. The
      -- tests are re-run for the verdict, without `--chunk` only (they need every row).
      let noFairPath := !ok && chunk.isNone && l.w.oracle.check (l.F.lcert l.w) &&
        !(l.w.oracle.fgraph (l.F.lcert l.w)).mcB l.w.oracle.sf (List.finRange _)
      let notClosed := noFairPath && l.w.oracle.reachable (l.F.lcert l.w)
      let edges := l.F.tgt.foldl (fun n r => n + r.size) 0
      let verdict :=
        let ofChunk := match chunk with
          | some (j, k) => s!" (chunk {j} of {k}; the certificate passes when all {k} do)"
          | none => ""
        if ok then (if ir.isSome then s!"pass{ofChunk}" else "pass (unbound: the embedded program, not checked against an IR made from the source; give --ir)")
        else if !bound then "fail (the embedded program is not the given IR)"
        else if !l.total then "fail (evaluator error)"
        else if l.w.refused then "fail (constraints, symmetry or a view)"
        else if l.w.initsL.isEmpty then "fail (the model has no initial state)"
        else if notClosed then "fail (the model's fairness is not machine closed: a finite run of the model has no fair continuation)"
        else if noFairPath then "fail (a certificate node has no fair continuation, and some certificate node is not reachable from the certificate's initial nodes along its edges (certify_unreachable_node): the certificate is not the graph the model reaches, so this is no verdict on the model's fairness)"
        else "fail"
      IO.println s!"{path}: {verdict}: {name}; ir fingerprint {hash pj.compress} (64-bit, not a digest); {l.F.st.size} nodes, {edges} edges, {l.w.spec.size} spec fairness instances, {l.w.helpers.size} helpers; load {t1 - t0} ms, check {t2 - t1} ms"
      unless ok && ir.isSome do failed := failed + 1
    catch e =>
      IO.println s!"{path}: error: {e}"
      failed := failed + 1
  return if failed == 0 then 0 else 1
