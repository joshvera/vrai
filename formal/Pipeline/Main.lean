import Pipeline.Surface.Cli
import Pipeline.Surface.EraseDiff
import Pipeline.Surface.FrontDiff
import Pipeline.Surface.Tr.Diff
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Tr.Census
import Pipeline.Surface.Tr.IRDiff
import Pipeline.Lowering.Check

open Pipeline.Surface

/-- AST is a file's tree (`ast_dump` of one file), read by `elab` with the trees of the files it
uses (`MODULE=AST`); GRAPH is a source graph (`surface_ast_dump`), read by the typed
translator. -/
def usage : String :=
  "usage: pipeline census AST|GRAPH [MODULE=AST]...\n" ++
  "       pipeline diff AST|GRAPH MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline count AST|GRAPH MODEL [MODULE=AST]...\n" ++
  "       pipeline lowercheck GRAPHS_JSONL SPEC MODEL IR\n" ++
  "       pipeline verdict AST|GRAPH MODEL [MODULE=AST]...\n" ++
  "       pipeline lean AST NAME SOURCE\n" ++
  "       pipeline leangraph GRAPH NAME SOURCE\n" ++
  "       pipeline refine AST|GRAPH MODEL K [MODULE=AST]...\n" ++
  "       pipeline props AST|GRAPH MODEL [MODULE=AST]...\n" ++
  "       pipeline refdiff AST|GRAPH MODEL K IR MAX_STATES [MODULE=AST]...\n" ++
  "       pipeline fxcensus AST|GRAPH [MODULE=AST]...\n" ++
  "       pipeline fxcheck AST|GRAPH MODEL [MODULE=AST]...\n" ++
  "       pipeline fxdiff AST|GRAPH MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline fxrefine AST|GRAPH MODEL K [MODULE=AST]...\n" ++
  "       pipeline fxrefdiff AST|GRAPH MODEL K IR MAX_STATES [MODULE=AST]...\n" ++
  "       pipeline erasediff GRAPHS_JSONL AST_DIR\n" ++
  "       pipeline frontdiff GRAPHS_JSONL\n" ++
  "       pipeline trdiff GRAPHS_JSONL\n" ++
  "       pipeline trcensus GRAPHS_JSONL [MAX_WIDER]\n" ++
  "       pipeline trirdiff GRAPHS_JSONL SPEC MODEL IR MAX_STATES SAMPLES SEED"

def load (path : String) : IO File := do
  match readFile (← IO.FS.readFile path) with
  | .ok f => pure f
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- The files a model's file uses, each given as `MODULE=AST`. -/
def loadDeps (deps : List String) : IO (List (String × File)) :=
  deps.mapM fun d => do
    match d.splitOn "=" with
    | [m, path] => pure (m, ← load path)
    | _ => throw (IO.userError s!"{d}: not MODULE=AST")

/-- A source graph (what `spock_types`' `ast_dump` example writes for one entry), if `path` holds
one rather than one file's tree: the translator reads it. -/
def loadGraph? (path : String) : IO (Option Surface.Graph) := do
  match Lean.Json.parse (← IO.FS.readFile path) with
  | .ok j =>
    if (j.getObjVal? "files").toOption.isNone then return none
    match Surface.decodeGraph j with
    | .ok g => return some g
    | .error e => throw (IO.userError s!"{path}: {e}")
  | .error _ => return none

/-- The front end for `ast`: the typed translator over a source graph, `elab` over a file's
tree and the trees of the files it uses (`deps`). -/
def loadFrontend (ast : String) (deps : List String) : IO Frontend := do
  match ← loadGraph? ast with
  | some g => return Pipeline.Surface.Tr.Frontend.tr g
  | none => return Frontend.elab (← load ast) (← loadDeps deps)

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

/-- The commands of the effect form (`fx`-prefixed) run the same code with `fx := true`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["erasediff", graphs, astDir] => SurfaceErase.erasediff graphs astDir
  | ["frontdiff", graphs] => Pipeline.Surface.Front.frontdiff graphs
  | ["trdiff", graphs] => Pipeline.Surface.Tr.trdiff graphs
  | ["trcensus", graphs] => Pipeline.Surface.Tr.trcensus graphs
  | ["trcensus", graphs, maxWider] => Pipeline.Surface.Tr.trcensus graphs maxWider.toNat!
  | ["trirdiff", graphs, spec, model, ir, maxStates, samples, seed] =>
    report (Pipeline.Surface.Tr.trirdiff (← Pipeline.Surface.Tr.graphOf graphs spec) model
      (← loadIR ir) maxStates.toNat! samples.toNat! seed.toNat!)
  | "census" :: ast :: deps =>
    for line in censusLines ast (← loadFrontend ast deps) do IO.println line.compress
    return 0
  | "fxcensus" :: ast :: deps =>
    for line in fxCensusLines ast (← loadFrontend ast deps) do IO.println line.compress
    return 0
  | "fxcheck" :: ast :: model :: deps =>
    let (line, ok) := fxCheckLine (← loadFrontend ast deps) model
    IO.println line
    return if ok then 0 else 1
  | "diff" :: ast :: model :: ir :: maxStates :: samples :: seed :: deps =>
    report (diff (← loadFrontend ast deps) model (← loadIR ir) maxStates.toNat! samples.toNat!
      seed.toNat!)
  | "fxdiff" :: ast :: model :: ir :: maxStates :: samples :: seed :: deps =>
    report (diff (← loadFrontend ast deps) model (← loadIR ir) maxStates.toNat! samples.toNat!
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
  | "count" :: ast :: model :: deps =>
    match (← loadFrontend ast deps).meaning model >>= (Pipeline.countsC ·.model) with
    | .ok (d, g) => IO.println s!"{d} distinct, {g} generated"; return 0
    | .error e => IO.eprintln e; return 1
  | "verdict" :: ast :: model :: deps =>
    IO.println (verdictLine (← loadFrontend ast deps) model).compress
    return 0
  | "refine" :: ast :: model :: k :: deps =>
    let (line, ok) := refineLine (← loadFrontend ast deps) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | "props" :: ast :: model :: deps =>
    let (line, ok) := propsLine (← loadFrontend ast deps) model
    IO.println line
    return if ok then 0 else 1
  | "fxrefine" :: ast :: model :: k :: deps =>
    let (line, ok) := fxRefineLine (← loadFrontend ast deps) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | "refdiff" :: ast :: model :: k :: ir :: maxStates :: deps =>
    report (refineDiff (← loadFrontend ast deps) model k.toNat! (← loadIR ir) maxStates.toNat!)
  | "fxrefdiff" :: ast :: model :: k :: ir :: maxStates :: deps =>
    report (refineDiff (← loadFrontend ast deps) model k.toNat! (← loadIR ir) maxStates.toNat!
      (fx := true))
  | ["leangraph", graph, name, source] =>
    IO.print (leanGraphModule source name (← IO.FS.readFile graph))
    return 0
  | ["lean", ast, name, source] =>
    IO.print (leanModule source name (← load ast))
    return 0
  | _ => IO.eprintln usage; return 2
