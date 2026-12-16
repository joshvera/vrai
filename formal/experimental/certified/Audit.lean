import Lean.Util.CollectAxioms
import CertifiedRun.Proof

#eval show Lean.CoreM Unit from do
  let name := ``CertifiedRun.certified_run_sound
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} depends on {ax}"
  IO.println s!"{name}: {axioms.toList}"
