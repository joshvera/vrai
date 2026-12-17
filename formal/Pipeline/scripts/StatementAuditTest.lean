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

#eval StatementAudit.reviewGate
