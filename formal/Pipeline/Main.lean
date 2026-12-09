import Pipeline.Surface.Cli

open Pipeline.Surface

def usage : String :=
  "usage: pipeline census AST...\n" ++
  "       pipeline diff AST MODEL IR MAX_STATES SAMPLES SEED\n" ++
  "       pipeline count AST MODEL\n" ++
  "       pipeline lean AST NAME SOURCE\n" ++
  "       pipeline refine AST MODEL K [MODULE=AST]..."

def load (path : String) : IO File := do
  match readFile (← IO.FS.readFile path) with
  | .ok f => pure f
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  match args with
  | "census" :: asts =>
    for a in asts do
      for line in censusLines a (← load a) do IO.println line.compress
    return 0
  | ["diff", ast, model, ir, maxStates, samples, seed] =>
    let prog ← match Lean.Json.parse (← IO.FS.readFile ir) >>= SpockIR.decodeProgram with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"{ir}: {e}")
    match diff (← load ast) model prog maxStates.toNat! samples.toNat! seed.toNat! with
    | .ok t =>
      IO.println t.report.compress
      return if t.mismatched == 0 then 0 else 1
    | .error e =>
      IO.println (Lean.Json.mkObj [("rejected", e)]).compress
      return 2
  | ["count", ast, model] =>
    match elabModel (← load ast) model >>= Pipeline.counts with
    | .ok (d, g) => IO.println s!"{d} distinct, {g} generated"; return 0
    | .error e => IO.eprintln e; return 1
  | "refine" :: ast :: model :: k :: deps =>
    let deps ← deps.mapM fun d => do
      match d.splitOn "=" with
      | [m, path] => pure (m, ← load path)
      | _ => throw (IO.userError s!"{d}: not MODULE=AST")
    let (line, ok) := refineLine (← load ast) deps model k.toNat!
    IO.println line
    return if ok then 0 else 1
  | ["lean", ast, name, source] =>
    IO.print (leanModule source name (← load ast))
    return 0
  | _ => IO.eprintln usage; return 2
