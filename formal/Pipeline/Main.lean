import Pipeline.Surface.Cli
import Pipeline.Surface.EraseDiff
import Pipeline.Surface.FrontDiff
import Pipeline.Surface.Tr.Diff
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Tr.Census
import Pipeline.Surface.Tr.IRDiff

open Pipeline.Surface

def usage : String :=
  "usage: pipeline census AST [MODULE=AST]...\n" ++
  "       pipeline diff AST|GRAPH MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline count AST MODEL [MODULE=AST]...\n" ++
  "       pipeline verdict AST MODEL [MODULE=AST]...\n" ++
  "       pipeline lean AST NAME SOURCE\n" ++
  "       pipeline refine AST MODEL K [MODULE=AST]...\n" ++
  "       pipeline props AST MODEL [MODULE=AST]...\n" ++
  "       pipeline refdiff AST MODEL K IR MAX_STATES [MODULE=AST]...\n" ++
  "       pipeline fxcensus AST [MODULE=AST]...\n" ++
  "       pipeline fxcheck AST MODEL [MODULE=AST]...\n" ++
  "       pipeline fxdiff AST|GRAPH MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline fxrefine AST MODEL K [MODULE=AST]...\n" ++
  "       pipeline fxrefdiff AST MODEL K IR MAX_STATES [MODULE=AST]...\n" ++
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

/-- The model's reading for the diff: the translator's from a source graph, `elab`'s from a
file's tree and the trees it uses. -/
def readingFrom (fx : Bool) (ast model : String) (deps : List String) :
    IO (Except String Reading) := do
  match ← loadGraph? ast with
  | some g => return Pipeline.Surface.Tr.trReading fx g model
  | none => return readingOf fx (← load ast) (← loadDeps deps) model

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
    for line in censusLines ast (← load ast) (← loadDeps deps) do IO.println line.compress
    return 0
  | "fxcensus" :: ast :: deps =>
    for line in fxCensusLines ast (← load ast) (← loadDeps deps) do IO.println line.compress
    return 0
  | "fxcheck" :: ast :: model :: deps =>
    let (line, ok) := fxCheckLine (← load ast) (← loadDeps deps) model
    IO.println line
    return if ok then 0 else 1
  | "diff" :: ast :: model :: ir :: maxStates :: samples :: seed :: deps =>
    report ((← readingFrom false ast model deps) >>= (diffReading · (← loadIR ir)
      maxStates.toNat! samples.toNat! seed.toNat!))
  | "fxdiff" :: ast :: model :: ir :: maxStates :: samples :: seed :: deps =>
    report ((← readingFrom true ast model deps) >>= (diffReading · (← loadIR ir)
      maxStates.toNat! samples.toNat! seed.toNat!))
  | "count" :: ast :: model :: deps =>
    match elabFull (← load ast) model defaultFuel (← loadDeps deps) >>= (Pipeline.countsC ·.model) with
    | .ok (d, g) => IO.println s!"{d} distinct, {g} generated"; return 0
    | .error e => IO.eprintln e; return 1
  | "verdict" :: ast :: model :: deps =>
    IO.println (verdictLine (← load ast) (← loadDeps deps) model).compress
    return 0
  | "refine" :: ast :: model :: k :: deps =>
    let (line, ok) := refineLine (← load ast) (← loadDeps deps) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | "props" :: ast :: model :: deps =>
    let (line, ok) := propsLine (← load ast) (← loadDeps deps) model
    IO.println line
    return if ok then 0 else 1
  | "fxrefine" :: ast :: model :: k :: deps =>
    let (line, ok) := fxRefineLine (← load ast) (← loadDeps deps) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | "refdiff" :: ast :: model :: k :: ir :: maxStates :: deps =>
    report (refineDiff (← load ast) (← loadDeps deps) model k.toNat! (← loadIR ir) maxStates.toNat!)
  | "fxrefdiff" :: ast :: model :: k :: ir :: maxStates :: deps =>
    report (refineDiff (← load ast) (← loadDeps deps) model k.toNat! (← loadIR ir) maxStates.toNat!
      (fx := true))
  | ["lean", ast, name, source] =>
    IO.print (leanModule source name (← load ast))
    return 0
  | _ => IO.eprintln usage; return 2
