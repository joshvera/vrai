import ParametricStep

namespace F0029.Induction.Run

-- The family builder acts directly on the supplied graph.
theorem inputExact : request = raw := by kernel_rfl
theorem certified : Result target := transfer anchor

#print axioms certified
run_cmd do
  audit ``inputExact
  audit ``certified
  audit ``everySize
  audit ``original
  audit ``fresh
  let claim := summary.setObjVal! "carrier" (.str header.carrier.text)
  let claim := claim.setObjVal! "stem" (.str stem)
  IO.FS.writeFile "claim.json" (claim.setObjVal! "anchor" (.num header.labels.length)).compress

end F0029.Induction.Run
