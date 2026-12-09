import Surface

open Lean (Json)

/-- `surface roundtrip FILE`: for every line of `ast_dump` output in FILE, decode it and encode
it back, and check the result equals the input. Prints a summary; exits 1 on any mismatch. -/
def roundtrip (path : String) : IO UInt32 := do
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut ok := 0
  let mut bad := 0
  let mut files := 0
  for line in lines do
    match Json.parse line with
    | .error e => IO.eprintln s!"parse: {e}"; bad := bad + 1
    | .ok j =>
      if (j.getObjVal? "error").isOk then
        IO.eprintln s!"skip (Rust error): {(j.getObjVal? "entry").toOption.map (·.compress)}"
        continue
      match Surface.decodeGraph j with
      | .error e =>
        IO.eprintln s!"decode {(j.getObjVal? "entry").toOption.map (·.compress)}: {e}"; bad := bad + 1
      | .ok g =>
        files := files + g.files.length
        if (Surface.encGraph g).compress == j.compress then ok := ok + 1
        else
          IO.eprintln s!"mismatch {g.entry}"; bad := bad + 1
  IO.println s!"entries: {ok} round-trip, {bad} fail; files decoded: {files}"
  return if bad == 0 then 0 else 1

def main : List String → IO UInt32
  | ["roundtrip", path] => roundtrip path
  | _ => do IO.eprintln "usage: surface roundtrip AST_JSONL"; return 2
