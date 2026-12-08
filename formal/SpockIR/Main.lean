import SpockIR

open Lean (Json)
open SpockIR

/-- `spockir encode IN OUT`: decode a `spock_ir` JSON program and write it back as JSON, for
the round-trip check. Exit 1 when the input does not decode. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["encode", input, output] =>
    let text ← IO.FS.readFile input
    match Json.parse text >>= decodeProgram with
    | .ok p =>
      IO.FS.writeFile output (encodeProgram p).compress
      return 0
    | .error e =>
      IO.eprintln s!"{input}: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: spockir encode IN OUT"
    return 2
