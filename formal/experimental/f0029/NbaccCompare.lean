import NbaccTree
import ModelDifferential

/- Executable differential only. Neither tree generation nor the safety
theorem imports production's checker or translator. -/
namespace F0029.Cohort
open LostUpdate.Differential Pipeline

def compareNbacc : IO Unit := do
  let a := nbacc.model
  let some (t,b) := reference nbacc_ray97 "two" | throw (IO.userError "no recorded translation")
  let init := a.evA (fun _ => none) a.init
  unless plain nbacc_ray97 "two" && decide (nbacc.source.plan.state.core = t) &&
      samePolicy a b && a.assumes.length == 1 && init.1.length == 16 &&
      decide (init = b.evA (fun _ => none) b.init) do
    throw (IO.userError "different declaration, assumption, policy or initialization")
  let mut count := 0
  for v in nbaccTree.toList do
    unless stepAt a b v do
      throw (IO.userError s!"different successors, faults or predicates at entry {count}")
    count := count + 1
  unless count == 3016 && checkTree b nbaccTree do
    throw (IO.userError "production model failed on the shared cover")
  IO.println s!"NBACC matched at {count} entries, including closed assumptions and generated checks"

#eval compareNbacc
end F0029.Cohort
