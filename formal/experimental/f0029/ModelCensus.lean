import ModelConstraints
import ModelDifferential
import Study

namespace F0029.LostUpdate.Differential
open Machine

/-- Count coverage separately. Unsupported inputs contribute no evidence
for agreement. Fail if the replacement admits an unexpected input. -/
def census (file : String) (expected : List (String × String))
    (refusals : List (String × String) := []) : IO Unit := do
  let inputs ← Study.load file
  let mut accepted := 0
  let mut recorded := 0
  let mut outside := []
  let mut hits := []
  for (g,n) in inputs do
    let p := plain g n
    let r := (Surface.Check.checkModel g n true).toOption.isSome
    if p then accepted := accepted + 1
    if r then recorded := recorded + 1
    let constrained := produceConstrained g n
    if refusals.contains (g.entry,n) then
      unless p && r && (reference g n).isSome && (produce g n).isNone && constrained.isNone do
        throw (IO.userError s!"changed refusal for {g.entry} {n}")
      outside := (g.entry,n) :: outside
    if let some c := produce g n then
      let key := (g.entry,n)
      hits := key :: hits
      let some (t,m) := reference g n | throw (IO.userError s!"no translation for {key}")
      unless p && r && decide (t = c.source.plan.state.core) && compareSelection g n c.model m do
        throw (IO.userError s!"different verdict or behavior for {key}")
    if let some c := constrained then
      let key := (g.entry,n)
      hits := key :: hits
      let some (t,m) := reference g n | throw (IO.userError s!"no translation for {key}")
      unless p && r && decide (t = c.source.base.plan.state.core) && compareConstrained c.model m do
        throw (IO.userError s!"different constrained policy or behavior for {key}")
  IO.println s!"{file} total={inputs.size} plain={accepted} recorded={recorded} compared={hits.length} refusedInCohort={outside.length} skipped={inputs.size - hits.length} hits={hits}"
  unless outside.length == refusals.length && refusals.all outside.contains &&
      hits.length == expected.length && expected.all hits.contains do
    throw (IO.userError "unexpected coverage")

def scan (study suffix : String) : IO Unit := do
  let refusals : List (String × String) := []
  -- G2 includes die_harder. Boulanger is a collateral hit outside the 42.
  let expected := [("specs/btree.spock","mc"),
    ("specs/fifo.spock","three_messages"),
    ("specs/hanoi.spock","three_disks"),
    ("specs/hanoi.spock","five_disks"),
    ("specs/missionaries_and_cannibals.spock","three_each"),
    ("specs/consensus.spock","inductive"),
    ("specs/dining_philosophers.spock","anim"),
    ("specs/simple.spock","five"),
    ("specs/simple_regular.spock","eight"),
    ("specs/game_of_life.spock","four_by_four"),
    ("specs/nbacc_ray97.spock","two"),
    ("specs/bosco.spock","four"),
    ("specs/bakery.spock","two_procs"),
    ("specs/ewd840.spock","json"),
    ("specs/chameneos.spock","four"),
    ("specs/queens.spock","four"),
    ("specs/least_circular_substring.spock","small"),
    ("specs/least_circular_substring.spock","medium"),
    ("specs/boulanger.spock","three_procs"),
    ("specs/cigarette_smokers.spock","three_ingredients"),
    ("specs/die_hardest.spock","five_three_three"),
    ("specs/echo.spock","three_nodes"),
    ("specs/paxos_commit.spock","two_rms"),
    ("specs/pcon_proof.spock","mc"),
    ("specs/slush.spock","medium"),
    ("specs/slush.spock","small"),
    ("specs/spanning.spock","mc"),
    ("specs/stale_shrink.spock","patient"),
    ("specs/stale_shrink.spock","patient_too_short"),
    ("specs/stale_shrink.spock","patient_waits_twice"),
    ("specs/stale_shrink.spock","tie_break_cascade"),
    ("specs/voucher_transaction.spock","cancel"),
    ("specs/voucher_transaction.spock","redeem"),
    ("specs/voucher_transaction.spock","transfer"),
    ("specs/die_harder.spock","three_and_five")] ++
    [("specs/kvstore.spock","three_keys"), ("specs/key_value_store.spock","small"),
     ("specs/two_phase.spock","three_rms"), ("specs/asynch_interface.spock","three_data"),
     ("specs/channel.spock","three_data"), ("specs/tcommit.spock","three_rms"),
     ("specs/lost_update.spock","one_proc"), ("specs/lost_update.spock","two_procs")]
  census (study ++ "/corpus.jsonl") expected refusals
  census (suffix ++ "/pinned.jsonl") expected refusals
  census (study ++ "/fuzz.jsonl") []
  census (study ++ "/focused.jsonl") []

end F0029.LostUpdate.Differential
