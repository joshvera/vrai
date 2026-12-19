import LostUpdateDifferential
import Study

namespace F0029.LostUpdate.Differential
open Machine

/-- Count coverage separately. Unsupported inputs contribute no evidence
for agreement. Fail if the replacement admits an unexpected input. -/
def census (file : String) (expected : List (String × String)) : IO Unit := do
  let inputs ← Study.load file
  let mut accepted := 0
  let mut recorded := 0
  let mut hits := []
  for (g,n) in inputs do
    let p := plain g n
    let r := (Surface.Check.checkModel g n true).toOption.isSome
    if p then accepted := accepted + 1
    if r then recorded := recorded + 1
    if let some c := produce g n then
      let key := (g.entry,n)
      hits := key :: hits
      let some (t,m) := reference g n | throw (IO.userError s!"no translation for {key}")
      let fuel := if ["specs/kvstore.spock","specs/key_value_store.spock"].contains g.entry then 4 else 32
      unless p && r && decide (t = c.source.plan.state.core) && agree c.model m fuel do
        throw (IO.userError s!"different verdict or behavior for {key}")
  IO.println s!"{file} total={inputs.size} plain={accepted} recorded={recorded} compared={hits.length} skipped={inputs.size - hits.length} hits={hits}"
  unless hits.length == expected.length && expected.all hits.contains do
    throw (IO.userError "unexpected coverage")

def scan (study suffix : String) : IO Unit := do
  let expected := ("specs/kvstore.spock","three_keys") ::
    ("specs/key_value_store.spock","small") :: ("specs/two_phase.spock","three_rms") ::
    ("specs/asynch_interface.spock","three_data") ::
    ("specs/channel.spock","three_data") :: ("specs/tcommit.spock","three_rms") ::
    ["one_proc","two_procs"].map ("specs/lost_update.spock",·)
  census (study ++ "/corpus.jsonl") expected
  census (suffix ++ "/pinned.jsonl") expected
  census (study ++ "/fuzz.jsonl") []
  census (study ++ "/focused.jsonl") []

end F0029.LostUpdate.Differential
