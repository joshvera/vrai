import InductionAdvance

namespace F0029.Induction.Run

theorem certified : Result target := transfer verdict

#print axioms certified
run_cmd do
  audit ``certified
  IO.FS.writeFile "claim.json" summary.compress

end F0029.Induction.Run
