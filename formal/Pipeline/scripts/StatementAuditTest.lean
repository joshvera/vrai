import Pipeline.StatementAudit
import Pipeline.StatementAuditFixture
import Pipeline.Surface.Tr.Accept
import Pipeline.Surface.Tr.Whole.Records.AtomFrame
import Pipeline.Surface.Tr.Whole.Records.BodyLimits

open Lean StatementAudit

#eval show CoreM Unit from do
  let env ← getEnv
  -- accept reaches the real checker, trFull and the target model typing judgment.
  for n in [``Pipeline.Surface.Tr.accept_typed, ``StatementAuditFixture.proofOnly] do
    if let .error msg := StatementAudit.check env n then throwError "{msg}"
  IO.println "Checked accept_typed and a proof-only helper"
  let reject (n : Name) (allow : Name → Bool) (why : String) : CoreM Unit := do
    let .error msg := StatementAudit.check env n allow | throwError "accepted {n}"
    unless msg == why do throwError "unexpected rejection: {msg}"
    IO.println s!"Rejected {msg}"
  let tag := ``Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Tag
  let owner := `Pipeline.Surface.Tr.Whole.Records.BodySites
  let direct := ``StatementAuditFixture.direct
  let indirect := ``StatementAuditFixture.indirect
  let missing := `StatementAuditFixture.unknown
  reject direct trusted s!"{direct}: forbidden {tag} from {owner}"
  reject indirect (fun m => m == `Pipeline.StatementAuditFixture || trusted m)
    s!"{indirect}: forbidden {tag} from {owner}"
  reject missing trusted s!"missing theorem {missing}"
  reject ``StatementAuditFixture.wrapper trusted s!"expected theorem {``StatementAuditFixture.wrapper}"
  -- Contrast the reviewed policy with the same policy minus the comparison module.
  let alpha := `Pipeline.Surface.Tr.Alpha
  let premise := ``StatementAuditFixture.alphaPremise
  if let .error msg := StatementAudit.check env premise trusted then throwError "{msg}"
  IO.println "With Tr.Alpha trusted, the audit accepted a Rel premise"
  reject premise (fun m => m != alpha && trusted m)
    s!"{premise}: forbidden {``Pipeline.Surface.Tr.Rel} from {alpha}"
  -- Hold out one reviewed module at a time. Never grant trust from this measurement.
  for m in projectModules do
    if let .ok () := StatementAudit.check env ``Pipeline.Surface.Tr.accept_typed (· != m) then
      IO.println s!"accept_typed does not need {m}"
  -- Both generic assembly results still require proof-side grammar evidence.
  for n in [``Pipeline.Surface.Tr.Fragment.Whole.Records.complete,
            ``Pipeline.Surface.Tr.Fragment.Whole.Records.atomsComplete] do
    let .error msg := StatementAudit.check env n | throwError "accepted {n}"
    unless msg.contains " from Pipeline.Surface.Tr.Whole.Records.Model" do
      throwError "unexpected rejection: {msg}"
    IO.println s!"Rejected {n} with proof-side grammar premises"
  IO.println "Checked direct, transitive, missing and non-theorem statement refusals"

#eval StatementAudit.reviewGate
