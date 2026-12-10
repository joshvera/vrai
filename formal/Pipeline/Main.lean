import Pipeline.Surface.Cli

open Pipeline.Surface

def usage : String :=
  "usage: pipeline census AST [MODULE=AST]...\n" ++
  "       pipeline diff AST MODEL IR MAX_STATES SAMPLES SEED [MODULE=AST]...\n" ++
  "       pipeline count AST MODEL [MODULE=AST]...\n" ++
  "       pipeline lean AST NAME SOURCE\n" ++
  "       pipeline refine AST MODEL K [MODULE=AST]...\n" ++
  "       pipeline refdiff AST MODEL K IR MAX_STATES [MODULE=AST]..."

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

def main (args : List String) : IO UInt32 := do
  match args with
  | "census" :: ast :: deps =>
    for line in censusLines ast (← load ast) (← loadDeps deps) do IO.println line.compress
    return 0
  | "diff" :: ast :: model :: ir :: maxStates :: samples :: seed :: deps =>
    let prog ← match Lean.Json.parse (← IO.FS.readFile ir) >>= SpockIR.decodeProgram with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"{ir}: {e}")
    match diff (← load ast) (← loadDeps deps) model prog maxStates.toNat! samples.toNat!
        seed.toNat! with
    | .ok t =>
      IO.println t.report.compress
      return if t.mismatched == 0 then 0 else 1
    | .error e =>
      IO.println (Lean.Json.mkObj [("rejected", e)]).compress
      return 2
  | "count" :: ast :: model :: deps =>
    match elabFull (← load ast) model defaultFuel (← loadDeps deps) >>= (Pipeline.countsC ·.model) with
    | .ok (d, g) => IO.println s!"{d} distinct, {g} generated"; return 0
    | .error e => IO.eprintln e; return 1
  | "refine" :: ast :: model :: k :: deps =>
    let (line, ok) := refineLine (← load ast) (← loadDeps deps) model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | "refdiff" :: ast :: model :: k :: ir :: maxStates :: deps =>
    let prog ← match Lean.Json.parse (← IO.FS.readFile ir) >>= SpockIR.decodeProgram with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"{ir}: {e}")
    match refineDiff (← load ast) (← loadDeps deps) model k.toNat! prog maxStates.toNat! with
    | .ok t =>
      IO.println t.report.compress
      return if t.mismatched == 0 then 0 else 1
    | .error e =>
      IO.println (Lean.Json.mkObj [("rejected", e)]).compress
      return 2
  | ["lean", ast, name, source] =>
    IO.print (leanModule source name (← load ast))
    return 0
  | _ => IO.eprintln usage; return 2
