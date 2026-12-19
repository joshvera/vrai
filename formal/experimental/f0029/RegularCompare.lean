import RegularSafety
import ModelDifferential

namespace F0029.Cohort.Regular
open Pipeline LostUpdate.Differential

-- Enumerate all five phases in each of the eight positions. The product
-- includes unreachable states. No comparison supplies proof evidence.
def decode (n : Nat) : Phase :=
  match n % 5 with
  | 0 => .a1
  | 1 => .a2
  | 2 => .read
  | 3 => .done0
  | _ => .done1

def compareRegular : IO Unit := do
  let some (t,b) := reference simple_regular "eight" | throw (IO.userError "translation")
  let a := regular.model
  unless plain simple_regular "eight" && decide (t = regular.source.plan.state.core) &&
      samePolicy a b && decide (a.evA (fun _ => none) a.init = b.evA (fun _ => none) b.init) do
    throw (IO.userError "different type, assumptions, policy or initialization")
  let mut count := 0
  for n in [:5^8] do
    let v := enc (fun i => decode (n / 5^i))
    unless stepAt a b v do
      throw (IO.userError s!"different successors, faults or predicates at configuration {n}")
    count := count + 1
  unless count == 390625 do throw (IO.userError "incomplete product")
  IO.println s!"Simple Regular matched at {count} configurations"

#eval compareRegular
end F0029.Cohort.Regular
