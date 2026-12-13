import Lean
import Pipeline.Lowering.Compare

open Lean Pipeline.Lowering.Alias

#print axioms agreeUnder
#print axioms eval_renameE
#print axioms eval_renameA
#print axioms evalActionM_alias
#print axioms eval_eliminate
#print axioms aeqRight_sound
#print axioms Pipeline.Lowering.Spike.partA_alias_sound

-- Enforce the allowlist for all theorems in this module, including generated ones.
#eval show CoreM Unit from do
  let env ← getEnv
  let ns := `Pipeline.Lowering.Alias
  let thms := env.constants.map₁.fold (init := #[]) fun acc n ci =>
    match ci with
    | .thmInfo _ => if ns.isPrefixOf n || n == ``Pipeline.Lowering.Spike.partA_alias_sound then acc.push n else acc
    | _ => acc
  if thms.size < 7 then throwError "only {thms.size} alias theorems"
  for n in thms.qsort Lean.Name.lt do
    let axs ← collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"
  IO.println s!"audited={thms.size}"
