import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.SumsEven.Census

open Pipeline.Surface.Tr.SumsEven Surface

#eval show Lean.CoreM Unit from do
  for name in [``assembleStateless,``complete,``sumsEven,``rejectChanged] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println "Verified sums_even axiom reports"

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
  for line in ← IO.FS.lines input do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    for m in g.models do
      let k := g.entry ++ " " ++ m
      unless pending.contains k do throw <| IO.userError s!"unexpected model {k}"
      pending := pending.erase k
    if g.entry == mc.job.graph.entry then
      admitted := (← IO.ofExcept (observe g)) :: admitted
  unless pending.isEmpty do throw <| IO.userError s!"missing models {pending.toList}"
  unless admitted == ["specs/sums_even.spock mc"] do throw <| IO.userError "sums_even count"
  IO.println s!"{total} models, {admitted.length} sums_even instance: {admitted}"

def main : List String → IO Unit
  | [graphs,inventory] => census graphs inventory
  | _ => throw <| IO.userError "expected parser graphs and translation-gaps inventory"
