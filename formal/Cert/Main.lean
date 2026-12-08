import Cert.SpockLoad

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
