import Surface.Json
import Pipeline.Surface.Erase
import Pipeline.Surface.Decode

/-!
# `pipeline erasediff`: `erase` against the decoder (F0019 S4a)

For every file of every source graph `ast_dump` (spock's, with spans) wrote, the tree
`SurfaceErase.file` gives must be the tree `Pipeline.Surface.decodeFile` reads from
`tools/spock/ast_dump.rs`'s dump of the same file, or both must refuse it.
-/

namespace SurfaceErase

open Lean (Json)

/-- The name `tools/spock/ast_dump.rs` gives a file's dump. -/
def dumpName (path : String) : String :=
  let l := (path.replace "/" "_").toList
  let l := if path.endsWith ".spock" then l.take (l.length - 6) else l
  String.ofList l ++ ".json"

inductive Verdict where
  | same | bothRefuse | differ (why : String)

/-- Compare one file: its tree with spans, and the decoder's reading of the other dump. -/
def compare (f : Surface.File) (dumped : Except String Pipeline.Surface.File) : Verdict :=
  match file f, dumped with
  | .ok a, .ok b =>
    if toString (repr a) == toString (repr b) then .same else .differ "trees differ"
  | .error _, .error _ => .bothRefuse
  | .ok _, .error e => .differ s!"only the decoder refuses: {e}"
  | .error e, .ok _ => .differ s!"only erase refuses: {e}"

/-- Every file of every graph (one JSON object per line of `graphs`) against the dump of the
same path under `astDir`: a summary line and the differences. -/
def erasediff (graphs : String) (astDir : String) : IO UInt32 := do
  let mut same : Nat := 0
  let mut refused : Nat := 0
  let mut missing : Nat := 0
  let mut differ : List String := []
  let mut seen : List String := []
  for line in (← IO.FS.readFile graphs).splitOn "\n" do
    if line.all Char.isWhitespace then continue
    -- A file the parser refuses has no tree.
    if (Json.parse line >>= (·.getObjVal? "error")).toOption.isSome then continue
    let g ← match Json.parse line >>= Surface.decodeGraph with
      | .ok g => pure g
      | .error e => throw (IO.userError s!"{graphs}: {e}")
    for sf in g.files do
      if seen.contains sf.path then continue
      seen := sf.path :: seen
      let dump := astDir ++ "/" ++ dumpName sf.path
      if !(← System.FilePath.pathExists dump) then
        missing := missing + 1
        continue
      let text ← IO.FS.readFile dump
      match compare sf.ast (Json.parse text >>= Pipeline.Surface.decodeFile) with
      | .same => same := same + 1
      | .bothRefuse => refused := refused + 1
      | .differ why => differ := s!"{sf.path}: {why}" :: differ
  IO.println (Json.mkObj [("same", Lean.toJson same), ("both_refuse", Lean.toJson refused),
    ("differ", Lean.toJson differ.length), ("no_dump", Lean.toJson missing)]).compress
  for d in differ.reverse do IO.println d
  return if differ.isEmpty && same > 0 then 0 else 1

end SurfaceErase
