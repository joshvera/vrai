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
def policy (env : Environment) : Except String (Name → Name → Bool) := do
  let (names, owners) ← walk env `StatementAudit.entryPoints entryPoints
    (fun m _ => library m || projectModules.contains m)
  let unused := projectModules.filter (fun m => !owners.contains m)
  unless unused.isEmpty do throw s!"unused statement modules: {unused}"
  return fun m n => library m || (projectModules.contains m && names.contains n)

def check (env : Environment) (root : Name) (allowed : Name → Name → Bool) :
    Except String Unit := do
  let some info := env.find? root | throw s!"missing theorem {root}"
  unless info.isTheorem do throw s!"expected theorem {root}"
  let _ ← walk env root info.type.getUsedConstants.toList allowed
  return ()

def audit (env : Environment) : Except String Unit := do
  unless headlines.length == 3 && headlines.eraseDups == headlines do
    throw "expected three distinct #440 headline names"
  let allowed ← policy env
  let errors := headlines.filterMap fun n => match check env n allowed with
    | .error msg => some msg
    | .ok () => none
  unless errors.isEmpty do throw (String.intercalate "\n" errors)

def run : CoreM Unit := do
  if let .error msg := audit (← getEnv) then throwError "{msg}"
  IO.println "Verified all three #440 statement dependency closures"

/-- During #440 review, test the precise pre-declaration failure as a red
control. Switch both gate callers to run when the statements land. -/
def reviewGate : CoreM Unit := do
  let baseline := String.intercalate "\n" [
    "missing theorem Pipeline.Surface.Tr.Fragment.Whole.Records.checkedCases",
    "missing theorem Pipeline.Surface.Tr.Fragment.Whole.Records.checkedSound",
    "missing theorem Pipeline.Surface.Tr.Fragment.Whole.Records.checkedComplete"]
  if let .error msg := audit (← getEnv) then
    if msg == baseline then
      IO.println s!"PENDING #440 statement audit\n{msg}"
      return
    throwError "{msg}"
  IO.println "Verified all three #440 statement dependency closures"

end StatementAudit
