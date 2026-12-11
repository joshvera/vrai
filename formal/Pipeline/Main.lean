import Pipeline.Surface.Cli
import Pipeline.Lowering.Check

open Pipeline.Surface

def usage : String :=
  "usage: pipeline census AST [MODULE=AST]...\n" ++
  "       pipeline diff AST MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline count AST MODEL [MODULE=AST]...\n" ++
  "       pipeline lowercheck AST MODEL IR [MODULE=AST]...\n" ++
  "       pipeline verdict AST MODEL [MODULE=AST]...\n" ++
  "       pipeline lean AST NAME SOURCE\n" ++
  "       pipeline refine AST MODEL K [MODULE=AST]...\n" ++
  "       pipeline props AST MODEL [MODULE=AST]...\n" ++
  "       pipeline refdiff AST MODEL K IR MAX_STATES [MODULE=AST]...\n" ++
  "       pipeline fxcensus AST [MODULE=AST]...\n" ++
  "       pipeline fxcheck AST MODEL [MODULE=AST]...\n" ++
  "       pipeline fxdiff AST MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline fxrefine AST MODEL K [MODULE=AST]...\n" ++
  "       pipeline fxrefdiff AST MODEL K IR MAX_STATES [MODULE=AST]..."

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
    report (diff (← load ast) (← loadDeps deps) model (← loadIR ir) maxStates.toNat!
      samples.toNat! seed.toNat!)
  | "fxdiff" :: ast :: model :: ir :: maxStates :: samples :: seed :: deps =>
    report (diff (← load ast) (← loadDeps deps) model (← loadIR ir) maxStates.toNat!
      samples.toNat! seed.toNat! (fx := true))
  | "lowercheck" :: ast :: model :: ir :: deps =>
    let t0 ← IO.monoMsNow
    let file ← load ast
    let deps ← loadDeps deps
    let P ← loadIR ir
    let t1 ← IO.monoMsNow
    match elabFull file model defaultFuel deps with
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
