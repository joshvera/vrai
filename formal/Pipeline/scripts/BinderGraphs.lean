-- Tail of the binder-graphs recipe. Before and Tr share the checker and
-- target types. Compare the generated trees, including binder spellings.
open Pipeline Pipeline.Surface
deriving instance DecidableEq for Temp
deriving instance DecidableEq for RankD
deriving instance DecidableEq for LevelD
deriving instance DecidableEq for CaseD
deriving instance DecidableEq for RankingD
deriving instance DecidableEq for Meaning
deriving instance BEq for FAct
deriving instance BEq for FxModel
deriving instance BEq for FxMeaning

-- Model.alpha compares actions, predicates and fairness up to bound names.
-- Check the evaluation configuration, state type and all extra fields exactly.
private def sameFull (a : Before.TFull) (b : Tr.TFull) : Bool :=
  a.model.S == b.model.S && a.meaning.model.cfg == b.meaning.model.cfg &&
  a.meaning.model.alpha b.meaning.model &&
  { a.meaning with model := b.meaning.model } == b.meaning

private def graph (line : String) : IO _root_.Surface.Graph :=
  IO.ofExcept (Lean.Json.parse line >>= _root_.Surface.decodeGraph)

private def checkCapture (path : String) : IO Unit := do
  for line in ← IO.FS.lines path do
    let g ← graph line
    let st ← IO.ofExcept (Front.run g "mc")
    let a ← IO.ofExcept (Before.trFull st)
    let b ← IO.ofExcept (Tr.trFull st)
    if a.meaning.model.alpha b.meaning.model then
      throw (IO.userError s!"missed capture in {g.entry}")
    IO.println s!"Detected capture in {g.entry}"

def compareGraphs (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  let mut total := 0
  let mut checked := 0
  let mut exactFull := 0
  let mut renamed := 0
  let mut fx := 0
  for line in lines do
    let g ← graph line
    let some entry := g.files.head? | throw (IO.userError s!"no entry in {g.entry}")
    let models := entry.ast.items.filterMap fun
      | .model m => some m.name.text
      | _ => none
    unless models.mergeSort == g.models.mergeSort do
      throw (IO.userError s!"{g.entry} model inventory mismatch")
    for m in models do
      total := total + 1
      let .ok st := Front.run g m | continue
      checked := checked + 1
      let label := s!"{g.entry}/{m}"
      match Before.trFull st, Tr.trFull st with
      | .ok a, .ok b =>
        if a.model.S == b.model.S && a.meaning == b.meaning then
          exactFull := exactFull + 1
        else if sameFull a b then
          IO.println s!"Bound names changed in {label}"
          renamed := renamed + 1
        else throw (IO.userError s!"{label} full translation differs")
      | .error x, .error y =>
        unless x == y do throw (IO.userError s!"{label} full refusal differs")
      | _, _ => throw (IO.userError s!"{label} full acceptance differs")
      let file := SurfaceErase.file entry.ast
      match file >>= (Before.trFx st · m), file >>= (Tr.trFx st · m) with
      | .ok a, .ok b =>
        unless a.W == b.W && a.H == b.H && a.meaning == b.meaning do
          throw (IO.userError s!"{label} effect translation differs")
        fx := fx + 1
      | .error x, .error y =>
        unless x == y do throw (IO.userError s!"{label} effect refusal differs")
      | _, _ => throw (IO.userError s!"{label} effect acceptance differs")
  IO.println s!"{lines.size} graphs, {total} models, {total - checked} checker refusals"
  IO.println s!"Full: {exactFull} exact, {renamed} renamed, {checked - exactFull - renamed} refused"
  IO.println s!"Effects: {fx} exact, {checked - fx} refused"
  unless exactFull > 0 && fx > 0 do throw (IO.userError "missing corpus coverage")

def main (args : List String) : IO Unit := do
  let [path, controls] := args | throw (IO.userError "expected corpus and capture graphs")
  checkCapture controls
  compareGraphs path
