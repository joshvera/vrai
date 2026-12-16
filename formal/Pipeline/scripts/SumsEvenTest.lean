import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.CarTalk.Census

open Pipeline.Surface.Tr Pipeline.Surface.Tr.SumsEven Surface

private def audit (names : List Lean.Name) : Lean.CoreM Unit := do
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

#eval show Lean.CoreM Unit from do
  audit [``assembleStateless,``complete,``sumsEven,``rejectChanged]
  IO.println "Verified sums_even axiom reports"

#eval show Lean.CoreM Unit from do
  audit [``CarTalk.Reads.selfCall,``CarTalk.Reads.retry,``CarTalk.Reads.expression,
    ``CarTalk.complete,``CarTalk.carTalk,``CarTalk.rejectChanged]
  IO.println "Verified car_talk_puzzle axiom reports"

#eval show IO Unit from do
  IO.ofExcept controls
  IO.println "Checked sums_even mutations and child override"

private def census (input inventory : String) : IO Unit := do
  let mut pending : Std.HashSet String := {}
  for line in (← IO.FS.lines inventory).drop 1 do
    let k ← IO.ofExcept (Lean.Json.parse line >>= (·.getObjValAs? String "model"))
    if pending.contains k then throw <| IO.userError s!"duplicate model {k}"
    pending := pending.insert k
  let total := pending.size
  unless total == 264 do throw <| IO.userError s!"expected 264 models, got {total}"
  let mut admitted := []
  let mut puzzles := []
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let k := g.entry ++ " " ++ m
      unless pending.contains k do throw <| IO.userError s!"unexpected model {k}"
      pending := pending.erase k
    if g.entry == mc.job.graph.entry then
      admitted := (← IO.ofExcept (observe g)) :: admitted
    if g.entry == CarTalk.entry then
      puzzles := (← IO.ofExcept (CarTalk.observe g)) :: puzzles
  unless pending.isEmpty do throw <| IO.userError s!"missing models {pending.toList}"
  unless admitted == ["specs/sums_even.spock mc"] do throw <| IO.userError "sums_even count"
  IO.println s!"{total} models, {admitted.length} sums_even instance: {admitted}"
  unless puzzles == ["specs/car_talk_puzzle.spock model_1"] do throw <| IO.userError "car_talk_puzzle count"
  IO.println s!"{total} models, {puzzles.length} car_talk_puzzle instance: {puzzles}"

def main : List String → IO Unit
  | [graphs,inventory] => census graphs inventory
  | _ => throw <| IO.userError "expected parser graphs and translation-gaps inventory"
