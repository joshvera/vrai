import Lean.CoreM
import Lean.Util.CollectAxioms
import Surface.Json
import Pipeline.Surface.Tr.Whole.Records.BodySites

/-! Compare the occurrence premise on parser exports and on the units
the recording checker actually uses, including rewrites and imports.
WholeModelTest checks the same stream against the inventory by identity. -/
open Surface
open Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits

#eval show Lean.CoreM Unit from do
  let proofs := [``checkSpans_iff, ``roots_spanInjective, ``Declaration.check_iff,
    ``roots_distinctDeclarations, ``literal_endpoint, ``boundAt_id, ``recordBound_preserves,
    ``recordBound_lower, ``fresh_preserves, ``append_preserves, ``Cache.coherence,
    ``Cache.independent, ``roots_coherence, ``roots_callable,
    ``Pipeline.Surface.Tr.Cx.active_entry, ``Pipeline.Surface.Tr.Cx.active_recording]
  for thm in proofs do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on {ax}"
  IO.println s!"Verified {proofs.length} checker key axiom reports"

private def checkGraphs (path : String) : IO Unit := do
  let mut files := 0
  let mut models := 0
  let mut units := 0
  for line in ← IO.FS.lines path do
    let g ← IO.ofExcept (Lean.Json.parse line >>= decodeGraph)
    if let .error e := Occurrence.check (g.files.map (·.ast)) 0 then
      throw <| IO.userError s!"{g.entry} parser output {repr e}"
    files := files + g.files.length
    for m in g.models do
      let st ← IO.ofExcept ((Check.checkModel g m true).mapError fun d => s!"{g.entry} {m} {d.msg}")
      if let .error e := checkSpans st then
        throw <| IO.userError s!"{g.entry} {m} checker units {repr e}"
      unless Declaration.check st do
        throw <| IO.userError s!"{g.entry} {m} ambiguous declaration keys"
      unless Cache.check st do
        let some ref := Cache.fresh (Cache.source st)
          | throw <| IO.userError s!"{g.entry} {m} fresh resolution failed"
        let failed := Cache.inventory.filter (!·.agrees st ref)
        throw <| IO.userError s!"{g.entry} {m} incoherent {failed.map (·.name)}"
      units := units + st.units.size
      models := models + 1
  unless models == 264 do throw <| IO.userError s!"expected 264 inventory models, got {models}"
  IO.println s!"Checked semantic caches against fresh resolution for {models} models"
  IO.println s!"Checked occurrence keys in {files} parsed file instances and {units} checker units for {models} models"

def main : List String → IO Unit
  | [graphs] => checkGraphs graphs
  | _ => throw <| IO.userError "expected the inventory graphs"
