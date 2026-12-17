import Pipeline.LedgerReport
import Pipeline.ObligationReport
import Pipeline.Surface.Cli
import Pipeline.Surface.EraseDiff
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Tr.Census
import Pipeline.Surface.Tr.IRDiff
import Pipeline.Lowering.Check

open Pipeline.Surface

/-- GRAPH is a source graph (one line of `surface_ast_dump`), read by the typed translator. -/
def usage : String :=
  "usage: pipeline census GRAPH\n" ++
  "       pipeline diff GRAPH MODEL IR MAX_STATES SAMPLES SEED\n" ++
  "       pipeline count GRAPH MODEL\n" ++
  "       pipeline lowercheck GRAPHS_JSONL SPEC MODEL IR\n" ++
  "       pipeline verdict [--experimental-struct-lets] GRAPH MODEL\n" ++
  "       pipeline leangraph GRAPH NAME SOURCE\n" ++
  "       pipeline refine GRAPH MODEL K\n" ++
  "       pipeline props GRAPH MODEL\n" ++
  "       pipeline props --experimental-fairness-views GRAPH MODEL\n" ++
  "       pipeline props --experimental-obligations GRAPH MODEL\n" ++
  "       pipeline refdiff GRAPH MODEL K IR MAX_STATES\n" ++
  "       pipeline fxcensus GRAPH\n" ++
  "       pipeline fxcheck GRAPH MODEL\n" ++
  "       pipeline fxdiff GRAPH MODEL IR MAX_STATES SAMPLES SEED\n" ++
  "       pipeline fxrefine GRAPH MODEL K\n" ++
  "       pipeline fxrefdiff GRAPH MODEL K IR MAX_STATES\n" ++
  "       pipeline erasediff GRAPHS_JSONL AST_DIR\n" ++
  "       pipeline trcensus GRAPHS_JSONL [MAX_WIDER]\n" ++
  "       pipeline trirdiff GRAPHS_JSONL SPEC MODEL IR MAX_STATES SAMPLES SEED"

/-- The typed translator over the source graph at `path` (what `surface_ast_dump` writes for
one entry). -/
def loadFrontend (path : String) : IO Frontend := do
  match Lean.Json.parse (← IO.FS.readFile path) >>= Surface.decodeGraph with
  | .ok g => return Pipeline.Surface.Tr.Frontend.tr g
  | .error e => throw (IO.userError s!"{path}: {e}")

def loadIR (ir : String) : IO SpockIR.Program := do
  match Lean.Json.parse (← IO.FS.readFile ir) >>= SpockIR.decodeProgram with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"{ir}: {e}")

/-- Print a diff's report, or why the model was rejected. -/
def report (r : Except String Tally) : IO UInt32 := do
  match r with
  | .ok t =>
    IO.println t.report.compress
    return if t.mismatched == 0 then 0 else 1
  | .error e =>
    IO.println (Lean.Json.mkObj [("rejected", e)]).compress
    return 2

private def runVerdict (fe : Frontend) (model : String) : IO UInt32 := do
  let line := verdictLine fe model
  IO.println line.compress
  return if (line.getObjValAs? String "verdict").toOption == some "empty_init" then 150 else 0

/-- The commands of the effect form (`fx`-prefixed) run the same code with `fx := true`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "ledger" :: rest => Pipeline.Ledger.run rest
  | "ledger-evidence" :: graph :: names => Pipeline.Ledger.evidence graph names
  | ["erasediff", graphs, astDir] => SurfaceErase.erasediff graphs astDir
  | ["trcensus", graphs] => Pipeline.Surface.Tr.trcensus graphs
  | ["trcensus", graphs, maxWider] => Pipeline.Surface.Tr.trcensus graphs maxWider.toNat!
  | ["trirdiff", graphs, spec, model, ir, maxStates, samples, seed] =>
    report (Pipeline.Surface.Tr.trirdiff (← Pipeline.Surface.Tr.graphOf graphs spec) model
      (← loadIR ir) maxStates.toNat! samples.toNat! seed.toNat!)
  | ["census", graph] =>
    for line in censusLines graph (← loadFrontend graph) do IO.println line.compress
    return 0
  | ["fxcensus", graph] =>
    for line in fxCensusLines graph (← loadFrontend graph) do IO.println line.compress
    return 0
  | ["fxcheck", graph, model] =>
    let (line, ok) := fxCheckLine (← loadFrontend graph) model
    IO.println line
    return if ok then 0 else 1
  | ["diff", graph, model, ir, maxStates, samples, seed] =>
    report (diff (← loadFrontend graph) model (← loadIR ir) maxStates.toNat! samples.toNat!
      seed.toNat!)
  | ["fxdiff", graph, model, ir, maxStates, samples, seed] =>
    report (diff (← loadFrontend graph) model (← loadIR ir) maxStates.toNat! samples.toNat!
      seed.toNat! (fx := true))
  | ["lowercheck", graphs, spec, model, ir] =>
    let t0 ← IO.monoMsNow
    let g ← Pipeline.Surface.Tr.graphOf graphs spec
    let P ← loadIR ir
    let t1 ← IO.monoMsNow
    match (Pipeline.Surface.Tr.Frontend.tr g).meaning model with
    | .error e => IO.println (Lean.Json.mkObj [("rejected", e)]).compress; return 2
    | .ok r =>
      let t2 ← IO.monoMsNow
      -- `checked` is the proved check (`checkLowering_sound`); the parts only explain a `false`.
      let checked := match SpockIR.Ctx.load P with
        | .ok c => Pipeline.Lowering.checkLowering c r.model
        | .error _ => false
      let proved : Lean.Json := match Pipeline.Lowering.provedParts P r with
        | .error e => Lean.Json.mkObj [("checked", checked), ("refused", e)]
        | .ok parts =>
          let bad := parts.filter (!·.ok)
          Lean.Json.mkObj [("checked", checked), ("diffs", Lean.toJson (bad.map fun p =>
            Lean.Json.mkObj [("part", p.name), ("diff", p.diff)]))]
      match Pipeline.Lowering.Spike.compareModel P r with
      | .error e =>
        IO.println (Lean.Json.mkObj [("lift", e), ("proved", proved), ("load_ms", t1 - t0),
          ("elab_ms", t2 - t1)]).compress
        return 3
      | .ok parts =>
        let bad := parts.filter (!·.ok)
        let t3 ← IO.monoMsNow
        IO.println (Lean.Json.mkObj [("parts", parts.length), ("ok", bad.isEmpty), ("proved", proved),
          ("load_ms", t1 - t0), ("elab_ms", t2 - t1), ("check_ms", t3 - t2),
          ("diffs", Lean.toJson (bad.map fun p => Lean.Json.mkObj [("part", p.name), ("diff", p.diff)]))]).compress
        return if bad.isEmpty then 0 else 1
  | ["count", graph, model] =>
    match (← loadFrontend graph).meaning model >>= (Pipeline.countsC ·.model) with
    | .ok (d, g) => IO.println s!"{d} distinct, {g} generated"; return 0
    | .error e => IO.eprintln e; return 1
  | ["verdict", graph, model] => runVerdict (← loadFrontend graph) model
  | ["verdict", "--experimental-struct-lets", graph, model] =>
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile graph) >>= Surface.decodeGraph)
    runVerdict (Pipeline.Surface.Tr.Frontend.structLets g) model
  | ["refine", graph, model, k] =>
    let (line, ok) := refineLine (← loadFrontend graph) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | ["props", "--experimental-obligations", graph, model] =>
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile graph) >>= Surface.decodeGraph)
    let (line, closed) := Pipeline.Obligations.line g model
    IO.println line.compress
    return if closed then 0 else 1
  | ["props", "--experimental-fairness-views", graph, model] =>
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile graph) >>= Surface.decodeGraph)
    let result : Except String (String × Bool) := do
      let (r, states) ← Tr.FairViews.checked g model
      let errors ← Tr.reportRefusals g model r.propErrs
      return propsResult model r errors states
    match result with
    | .error why =>
      IO.println (Lean.Json.mkObj [("model", model), ("rejected", why)]).compress
      return 1
    | .ok (line, ok) =>
      IO.println line
      return if ok then 0 else 1
  | ["props", graph, model] =>
    let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile graph) >>= Surface.decodeGraph)
    let (line, ok) := propsLine (Tr.Frontend.tr g) model (Tr.reportRefusals g model)
    IO.println line
    return if ok then 0 else 1
  | ["fxrefine", graph, model, k] =>
    let (line, ok) := fxRefineLine (← loadFrontend graph) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | ["refdiff", graph, model, k, ir, maxStates] =>
    report (refineDiff (← loadFrontend graph) model k.toNat! (← loadIR ir) maxStates.toNat!)
  | ["fxrefdiff", graph, model, k, ir, maxStates] =>
    report (refineDiff (← loadFrontend graph) model k.toNat! (← loadIR ir) maxStates.toNat!
      (fx := true))
  | ["leangraph", graph, name, source] =>
    IO.print (leanGraphModule source name (← IO.FS.readFile graph))
    return 0
  | _ => IO.eprintln usage; return 2
