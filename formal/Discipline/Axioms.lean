import Lean
import Discipline

/-!
The axiom check of the `discipline` workflow: every theorem declared in a module of this
package (`Discipline.*`) depends on no axiom but Lean's three. The list is read from the
environment, so a new theorem is covered without being named here. `sorryAx` is an axiom, so
this also refuses `sorry`. Run: `lake env lean Axioms.lean` (after `lake build`).
-/

open Lean Elab Command

/-- The axioms a proof may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The theorems declared in modules of the package `pkg`. -/
def packageTheorems (env : Environment) (pkg : Name) : Array Name :=
  env.constants.map₁.fold (init := #[]) fun acc n ci =>
    match ci, env.getModuleIdxFor? n with
    | .thmInfo _, some idx =>
      if pkg.isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc
    | _, _ => acc

#eval show CommandElabM Unit from do
  let env ← getEnv
  let thms := (packageTheorems env `Discipline).qsort Name.lt
  let mut bad : Array (Name × List Name) := #[]
  let mut used : List Name := []
  for n in thms do
    let axs ← liftCoreM (collectAxioms n)
    used := axs.foldl (fun u a => if u.contains a then u else a :: u) used
    let extra := axs.toList.filter (!allowedAxioms.contains ·)
    unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"{thms.size} theorems of Discipline.*; axioms used: {used}"
  unless bad.isEmpty do
    throwError "theorems with other axioms: {bad.toList}"
