import Pipeline.StatementAudit
import Pipeline.StatementAuditFixture
import Pipeline.Surface.Tr.Accept
import Pipeline.Surface.Tr.Whole.Records.AtomFrame
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

open Lean StatementAudit

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed ← match StatementAudit.policy env with
    | .ok p => pure p
    | .error msg => throwError "{msg}"
  -- accept reaches the real checker, trFull and the target model typing judgment.
  for n in [``Pipeline.Surface.Tr.accept_typed, ``StatementAuditFixture.safety,
            ``StatementAuditFixture.proofOnly] do
    if let .error msg := StatementAudit.check env n allowed then throwError "{msg}"
  IO.println "Checked accept_typed, safety and a proof-only helper"
  IO.println s!"All {projectModules.length} listed project modules are used by the reviewed definitions"
  let reject (n : Name) (allow : Name → Name → Bool) (why : String) : CoreM Unit := do
    let .error msg := StatementAudit.check env n allow | throwError "accepted {n}"
    unless msg == why do throwError "unexpected rejection: {msg}"
    IO.println s!"Rejected {msg}"
  let tag := ``Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Tag
  let owner := `Pipeline.Surface.Tr.Whole.Records.BodySites
  let direct := ``StatementAuditFixture.direct
  let indirect := ``StatementAuditFixture.indirect
  let missing := `StatementAuditFixture.unknown
  reject direct allowed s!"{direct}: forbidden {tag} from {owner}"
  reject indirect (fun m n => m == `Pipeline.StatementAuditFixture || allowed m n)
    s!"{indirect}: forbidden {tag} from {owner}"
  reject missing allowed s!"missing theorem {missing}"
  reject ``StatementAuditFixture.wrapper allowed s!"expected theorem {``StatementAuditFixture.wrapper}"
  -- The former whole-module policy admitted each premise. The last three
  -- helpers share modules with definitions still needed by the semantics.
  let former := fun m (_ : Name) => library m || projectModules.contains m ||
    [`Pipeline.Surface.Tr.Alpha, `Pipeline.Layout, `Pipeline.Surface.SeqOps].contains m
  for (n, helper, m) in [
      (``StatementAuditFixture.alphaPremise, ``Pipeline.Surface.Tr.Rel, `Pipeline.Surface.Tr.Alpha),
      (``StatementAuditFixture.comparison, ``Pipeline.Exact, `Pipeline.Model),
      (``StatementAuditFixture.deadPremise, ``TypedTLA.FnEnv.Dead, `TypedTLA.Mode),
      (``StatementAuditFixture.obligations, ``TypedTLA.WdInvObligations, `TypedTLA.Inductive)] do
    if let .error msg := StatementAudit.check env n former then throwError "{msg}"
    reject n allowed s!"{n}: forbidden {helper} from {m}"
  -- Both generic assembly results still require proof-side grammar evidence.
  for n in [``Pipeline.Surface.Tr.Fragment.Whole.Records.complete,
            ``Pipeline.Surface.Tr.Fragment.Whole.Records.atomsComplete] do
    let .error msg := StatementAudit.check env n allowed | throwError "accepted {n}"
    unless msg.contains " from Pipeline.Surface.Tr.Whole.Records.Model" do
      throwError "unexpected rejection: {msg}"
    IO.println s!"Rejected {n} with proof-side grammar premises"
  IO.println "Checked direct, transitive, missing and non-theorem statement refusals"

  let selected ← match selectedPolicy env with
    | .ok p => pure p
    | .error msg => throwError "{msg}"
  let publicName := ``Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.selectedCases
  unless selectedHeadline == publicName && !pending.contains publicName do
    throwError "wrong #440 public statement"
  let expected := [`Pipeline.Surface.Tr.Fragment.Whole.Records.checkedSound,
                   `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedComplete]
  unless pending == expected do throwError "incorrect pending #440 statements"
  for n in expected do
    reject n selected s!"missing theorem {n}"
  let .error empty := checkPending env [] | throwError "accepted an empty pending list"
  unless empty == "expected exactly checkedSound and checkedComplete pending for #440" do
    throwError "unexpected pending-list rejection: {empty}"
  IO.println "Checked both missing #440 statements and rejected an empty pending list"
  -- The existing policy still excludes the scanner. Conversely, the new
  -- one need not trust unrelated definitions from the witness module.
  let .error old := StatementAudit.check env publicName allowed
    | throwError "selection leaked into the translation policy"
  unless old.contains " from Pipeline.Surface.Tr.Whole.Records.BodySites" do
    throwError "unexpected rejection: {old}"
  let openVisit := ``Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.OpenVisit.missingRecord
  let .error msg := StatementAudit.check env openVisit selected | throwError "accepted {openVisit}"
  unless msg.contains " from Pipeline.Surface.Tr.Whole.Records.BodyVisitFailure" do
    throwError "unexpected rejection: {msg}"
  for n in [``Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.requestNamedCases,
            ``Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.requestCoverage,
            ``Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound.familySound] do
    let .error why := StatementAudit.check env n selected | throwError "accepted {n}"
    unless why.contains " from Pipeline.Surface.Tr.Whole.Records.Model" do
      throwError "unexpected rejection: {why}"
    IO.println s!"Kept {n} internal"
  IO.println "Checked selectedCases isolation and rejected OpenVisit from the Named module"

  -- Withhold each owner in turn. Require the missing owner itself in the
  -- rejection, so an unrelated policy error cannot satisfy this control.
  for m in selectedModules do
    let .error why := StatementAudit.check env publicName (fun owner n => owner != m && selected owner n)
      | throwError "selectedCases passed without {m}"
    unless why.endsWith s!" from {m}" do throwError "unexpected rejection: {why}"
  IO.println s!"Withheld each of {selectedModules.length} selectedCases modules"
  for m in projectModules do
    let .error why := policyFor env entryPoints (projectModules.erase m)
      | throwError "translation policy passed without {m}"
    unless why.endsWith s!" from {m}" do throwError "unexpected rejection: {why}"
  IO.println s!"Withheld each of {projectModules.length} translation and safety modules"

#eval StatementAudit.reviewGate
