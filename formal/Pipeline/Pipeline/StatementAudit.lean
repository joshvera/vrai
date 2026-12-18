import Pipeline.Surface.Tr.Whole.Records.BodyLayoutSound
import Pipeline.TrustedStatement
import Lean.CoreM
import Lean.Util.FoldConsts

/-! #440. Inspired by AxiomMath/lean-openssl's CheckRsaPss (Apache-2.0).
Like F0024's formal/SpecFreeze.lean, follow statement dependencies, including opaque
definitions and recursor rules. A theorem contributes its type, never its proof.
The target itself may live in a proof module. -/
namespace StatementAudit
open Lean

private def walk (env : Environment) (root : Name) (seeds : List Name)
    (allowed : Name → Name → Bool) : Except String (NameSet × NameSet) := do
  let mut work := seeds
  let mut seen : NameSet := {}
  let mut owners : NameSet := {}
  let mut bad : List (Name × Name) := []
  while let n :: rest := work do
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw s!"{root}: unknown dependency {n}"
    let some idx := env.getModuleIdxFor? n | throw s!"{root}: no module for {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    owners := owners.insert owner
    unless allowed owner n || bad.any (fun entry => entry.1 == owner) do
      bad := (owner, n) :: bad
    let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    work := deps.toList ++ work
    if let .inductInfo i := c then work := i.all ++ work
    if let .recInfo r := c then
      for rule in r.rules do work := rule.ctor :: rule.rhs.getUsedConstants.toList ++ work
  unless bad.isEmpty do
    throw (String.intercalate "\n" (bad.reverse.map fun (owner, n) =>
      s!"{root}: forbidden {n} from {owner}"))
  return (seen, owners)

/-- Visit the reviewed entry points independently of the candidate theorem.
Reachability can only narrow the explicit module allowlist. -/
def policyFor (env : Environment) (roots modules : List Name) :
    Except String (Name → Name → Bool) := do
  unless modules.eraseDups == modules do throw "duplicate statement modules"
  let (names, owners) ← walk env `StatementAudit.entryPoints roots
    (fun m _ => library m || modules.contains m)
  let unused := modules.filter (fun m => !owners.contains m)
  unless unused.isEmpty do throw s!"unused statement modules: {unused}"
  return fun m n => library m || (modules.contains m && names.contains n)

def policy (env : Environment) := policyFor env entryPoints projectModules

def selectedPolicy (env : Environment) := policyFor env selectedEntryPoints selectedModules

private def signature (env : Environment) (root : Name) (allowed : Name → Name → Bool) :
    Except String NameSet := do
  let some info := env.find? root | throw s!"missing theorem {root}"
  unless info.isTheorem do throw s!"expected theorem {root}"
  let (_, owners) ← walk env root info.type.getUsedConstants.toList allowed
  return owners

def check (env : Environment) (root : Name) (allowed : Name → Name → Bool) :
    Except String Unit := do
  let _ ← signature env root allowed

/-- A pending headline must remain absent until its statement review.
Pin both names independently of the policy list so removing one cannot
silently narrow the gate. -/
def checkPending (env : Environment) (names : List Name) : Except String Unit := do
  unless names == [`Pipeline.Surface.Tr.Fragment.Whole.Records.checkedSound,
                   `Pipeline.Surface.Tr.Fragment.Whole.Records.checkedComplete] do
    throw "expected exactly checkedSound and checkedComplete pending for #440"
  for n in names do
    if env.contains n then throw s!"unreviewed #440 declaration {n}"

/-- Also reject a module needed by the policy roots but no longer reached
by the public statement. Never infer permission from the candidate. -/
def audit (env : Environment) : Except String Unit := do
  checkPending env pending
  let allowed ← selectedPolicy env
  let owners ← signature env selectedHeadline allowed
  let unused := selectedModules.filter (fun m => !owners.contains m)
  unless unused.isEmpty do throw s!"unused selectedCases modules: {unused}"

def run : CoreM Unit := do
  if let .error msg := audit (← getEnv) then throwError "{msg}"
  IO.println s!"Verified #440 selectedCases across {selectedModules.length} project modules"

/-- Only selectedCases is active. Its absence is always an error. -/
def reviewGate : CoreM Unit := run

end StatementAudit
